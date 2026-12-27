import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s35304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035922481624170540) (lf 57349) (lf 57349)) (node (lf 14966841503) (lf 9150620983040286703660) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 134703328296968) (lf 12819325103) (lf 12819325103)) (node (lf 57181383442468) (lf 7010510422517748121612) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1400971) (lf 1026926277485690944) (lf 1400971) (lf 1400971)) (node (lf 10846928735012479320070) (lf 1008908577555300406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118761216065732) (lf 1103486373048336416) (lf 118761216065732) (lf 118761216065732)) (node (lf 7584153648) (lf 828752501724708890) (lf 7584153648) (lf 7584153648))) (node (node (lf 5570207763) (lf 1035951068926492768) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488437388) (lf 8486529196882861523002) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132506252353681) (lf 134703462809670) (lf 132506252353681) (lf 132506252353681)) (node (lf 3318163) (lf 7453277332776530870314) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 8486511165991677591580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9002857885867424759956) (lf 9150593983432754987092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832853205) (lf 891809487940616200) (lf 14832853205) (lf 14832853205)) (lf 3211591))) (node (node (node (lf 1597573) (lf 1026919680147488820) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 9150422829054728552500) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305052832) (lf 1103486371706159116) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577781927) (lf 7674701295563557027852) (lf 16577781927) (lf 16577781927))) (node (node (lf 774704907479523466) (lf 131950724382796) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1400875) (lf 14227767350) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1103503965503078436) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007251) (lf 909811794104107034) (lf 2007251) (lf 2007251))) (node (node (lf 46732801122323) (lf 1117019160754192486) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433767) (lf 123158187999296) (lf 1433767) (lf 1433767)) (node (lf 48384216547396) (lf 101164465094664) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260687) (lf 7453340386469849055280) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539944263818) (lf 8264952087519248678956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515701) (lf 126458870415456) (lf 1515701) (lf 1515701)) (node (lf 15101321423) (lf 972888576092618760) (lf 15101321423) (lf 15101321423)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 1105974) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 8412670159695316156468) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1103490770289606676) (lf 15235342531) (lf 15235342531)) (node (lf 58830449360938) (lf 828753600833699860) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695889) (lf 1053958870366240852) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 1035947767908483126) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 1103492970789290026) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 828755800930730020) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 8633886960198017777692) (lf 14295408773) (lf 14295408773)) (node (lf 12953460909) (lf 1026937269984591948) (lf 12953460909) (lf 12953460909)) (node (lf 189124053770324) (lf 101165404733448) (lf 189124053770324) (lf 189124053770324)) (node (lf 3178785) (lf 7453376422963449479230) (lf 3178785) (lf 3178785))) (node (node (lf 121506572230805) (lf 1116987273641377836) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 8855464095949909688410) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 8191020978444014092300) (lf 123710025113761) (lf 123710025113761)) (lf 85771235541020))) (node (node (node (lf 581639) (lf 12483387450) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 8486511179185817124916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295801989) (lf 1103503964563554326) (lf 14295801989) (lf 14295801989)) (node (lf 16175161519) (lf 7453250300183650320406) (lf 16175161519) (lf 16175161519))) (node (node (lf 2214731785) (lf 15704612970) (lf 2214731785) (lf 2214731785)) (node (lf 24741830492172) (lf 1117021358502264886) (lf 24741830492172) (lf 24741830492172)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (node (lf 1941725) (lf 7453277330577507614758) (lf 1941725) (lf 1941725))) (node (node (lf 14563942551) (lf 1053928081825824796) (lf 14563942551) (lf 14563942551)) (node (lf 12550840499) (lf 1080990361923141708) (lf 12550840499) (lf 12550840499)) (node (lf 51683154018330) (lf 999889283538255880) (lf 51683154018330) (lf 51683154018330)) (lf 3309867)) (node (node (lf 6375612447) (lf 9150539918246993887276) (lf 6375612447) (lf 6375612447)) (node (lf 7084401006900703232156) (lf 9150621013826612281444) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7181459491) (lf 7969687071156861091852) (lf 7181459491) (lf 7181459491)) (lf 94567328563244)))) (node (node (node (node (lf 548869) (lf 1080958477897957420) (lf 548869) (lf 548869)) (node (lf 53330676293661) (lf 864790088797044788) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 134704670638088) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 7453250294686092181516) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 42333143932933) (lf 1080969473014235200) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503515811) (lf 954868679756480566) (lf 15503515811) (lf 15503515811)) (node (lf 14497218756) (lf 1103500666699710496) (lf 14497218756) (lf 14497218756)) (node (lf 16175177905) (lf 7453232287984164061210) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 1117015860944044039) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 9150620990736868098106) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 1103500669920936016) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 936849888971980842) (lf 3227913) (lf 3227913))) (node (node (lf 87421711769747) (lf 8634103132980131954716) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307680295) (lf 9150611997831264501844) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 108863999754248) (lf 14832803997) (lf 14832803997)) (lf 3342663))) (node (node (node (lf 1597575) (lf 1080962875676033076) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 8412580087702768582708) (lf 123708011454621) (lf 123708011454621)) (node (lf 4765294659) (lf 1103496267310956556) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7453160227091591118868) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385041) (lf 14228185172) (lf 385041) (lf 385041)) (node (lf 58826892337187) (lf 1035944469373550646) (lf 58826892337187) (lf 58826892337187)) (node (lf 1053962173398212746) (lf 134702523793446) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023603) (lf 7453232291282698944544) (lf 2023603) (lf 2023603))) (node (node (lf 46732801122309) (lf 1117024658043895920) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530437) (lf 999876089398525960) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 8191264192615101841456) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 8855247897879028072492) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 5903624713299868942348) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 123154631229494) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 9150539922645040398388) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 134700107366420) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 909828289731313684) (lf 15772246187) (lf 15772246187))) (node (node (lf 1302663) (lf 1080980468130512980) (lf 1302663) (lf 1302663)) (node (lf 6862972516324592599178) (lf 1035951066443415606) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1103486374122078256) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929))) (node (node (lf 117110136348821) (lf 85767007682588) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607917) (lf 15033172044) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 747685501624123400) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 103914386137229) (lf 105564659515436) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 9150639022727563657306) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1013431976714764448) (lf 6493929530858903093260) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 10470088732))) (node (node (node (lf 1188959098322862084) (lf 1035930178205564986) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565667) (lf 8486529193584326639668) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468216364241534982) (lf 1103478676064174106) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1974479) (lf 855785094336987158) (lf 1974479) (lf 1974479))) (node (node (lf 5436088337) (lf 16644104312) (lf 5436088337) (lf 5436088337)) (node (lf 130303739125925) (lf 116560715481146) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 1103489673596534846) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023647) (lf 909828290939273254) (lf 2023647) (lf 2023647))) (node (node (lf 14564139157) (lf 8412670146501176623132) (lf 14564139157) (lf 14564139157)) (node (lf 12550824083) (lf 119860995244116) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 855775192826560520) (lf 121510733439179) (lf 121510733439179)) (lf 3260721)) (node (node (lf 4228112407) (lf 126455380754476) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244511) (lf 9150666053121420951658) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 828750301761896460) (lf 15369789603) (lf 15369789603)) (lf 94563100622859)))) (node (node (node (node (lf 286739) (lf 98965375254580) (lf 286739) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1026919677798301748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362469408) (lf 1103464381473275916) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820014244) (lf 792710507210866700) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81000833945388945089052676) (lf 1138764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 1116998268757737526) (lf 12416508069) (lf 12416508069)) (node (lf 58829040083011) (lf 1103475378200330276) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 7453277323980437848090) (lf 974931) (lf 974931))) (node (node (lf 12013723795) (lf 1053967664244621323) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 1053947873035124800) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 134705073422430) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 7453376411968333201450) (lf 3178765) (lf 3178765))) (node (node (lf 120407060603027) (lf 8855473069064303984668) (lf 120407060603027) (lf 120407060603027)) (node (lf 65425170161703) (lf 8855491114249139077204) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690034719) (lf 891817184522125320) (lf 53332690034719) (lf 53332690034719)) (lf 3342667))) (node (node (node (lf 1335443) (lf 102263909990454) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 1008905279020564532) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570617411) (lf 1103469879568367636) (lf 5570617411) (lf 5570617411)) (node (lf 1621357445551800420) (lf 7674539170375017906196) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 385055) (lf 1008922871206674443) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 14630469686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1103492970520854566) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 7453277327278972731424) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12147925139) (lf 8633850931400998748188) (lf 12147925139) (lf 12147925139)) (node (lf 91882494649641645491191824) (lf 8855464081656258527296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 792716001010696200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277079) (lf 936853188446388286) (lf 3277079) (lf 3277079))) (node (node (lf 17594132414484) (lf 94563100704812) (lf 17594132414484) (lf 17594132414484)) (node (lf 32439015923739) (lf 131956831289446) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 6493920523659648335884) (lf 53332689952801) (lf 53332689952801)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 131950724382774) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 126455917625396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1103475377260806166) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906726061) (lf 909808495569223700) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695903) (lf 14630871130) (lf 1695903) (lf 1695903)) (node (lf 8633913991695749628042) (lf 1035953265466703926) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 1103496269726875696) (lf 14966989007) (lf 14966989007)) (node (lf 8121139288) (lf 7453340379872779288612) (lf 8121139288) (lf 8121139288))) (node (node (lf 1252017190627065862) (lf 1035913683047727132) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16174686353) (lf 16643981388) (lf 16174686353) (lf 16174686353)) (node (lf 1843417) (lf 882793492458504200) (lf 1843417) (lf 1843417)) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 11543347244) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 8855464099248444571744) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 1026906486276390940))) (node (node (node (lf 145136608681990) (lf 1116994971498381370) (lf 145136608681990) (lf 145136608681990)) (node (lf 12148056197) (lf 8634112153373526245428) (lf 12148056197) (lf 12148056197)) (node (lf 15503777987) (lf 1103490770692259866) (lf 15503777987) (lf 15503777987)) (node (lf 1925327) (lf 7674755344256643710998) (lf 1925327) (lf 1925327))) (node (node (lf 14026940557) (lf 1026940571136852058) (lf 14026940557) (lf 14026940557)) (node (lf 130304007577741) (lf 125356808634426) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771728) (lf 1103503967247908926) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16510599358) (lf 101166210678822) (lf 16510599358) (lf 16510599358))) (node (node (lf 118759605059732) (lf 123155772080156) (lf 118759605059732) (lf 118759605059732)) (node (lf 3557179428) (lf 128657088397396) (lf 3557179428) (lf 3557179428)) (node (lf 122610245001371) (lf 101166478606344) (lf 122610245001371) (lf 122610245001371)) (lf 3211583)) (node (node (lf 10805829783) (lf 9150566939844758159404) (lf 10805829783) (lf 10805829783)) (node (lf 96111964126363120197550110) (lf 134700509380616) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772442819) (lf 7674566187574735667212) (lf 15772442819) (lf 15772442819)) (lf 954857688331354156)))) (node (node (node (node (lf 1106053) (lf 12080021515) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 1116991671687888948) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 1103473177566429196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007367) (lf 936849886958714892) (lf 15504007367) (lf 15504007367))) (node (node (lf 95118293049477) (lf 125353654517836) (lf 95118293049477) (lf 95118293049477)) (node (lf 11812520100) (lf 126450682921014) (lf 11812520100) (lf 11812520100)) (node (lf 99739700883462732043010058) (lf 1103490771363348516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 679987) (lf 7453340374375221149722) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 1117018061242564708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8412670166292385923136) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 738667307118723080) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326221) (lf 909828291610361904) (lf 3326221) (lf 3326221))) (node (node (lf 120409073901723) (lf 9150666010240467468316) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581576726) (lf 125358956118106) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1576312102422429726) (lf 909834881834975240) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3342673))) (node (node (node (lf 1089541) (lf 9328754742) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 1080962874132234292) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1103478675661520916) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 7453205263087864905748) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 1035944471588290644) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 15704342582) (lf 102816082665643) (lf 102816082665643)) (node (lf 43985633099788) (lf 134701315325990) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007221) (lf 7674755349754201849888) (lf 2007221) (lf 2007221))) (node (node (lf 10537312389) (lf 98966515908636) (lf 10537312389) (lf 10537312389)) (node (lf 132503030849709) (lf 9150639008433912496192) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834291348) (lf 738675003700232200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244315) (lf 936856486981271620) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 1026915279751790636) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559979) (lf 136355548954736) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332622835744) (lf 7305577262904345001996) (lf 53332622835744) (lf 53332622835744)) (lf 9328574471))) (node (node (node (lf 13221798021) (lf 102263910137914) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 8265123228703135580212) (lf 29140078338053) (lf 29140078338053)) (node (lf 14295802051) (lf 1103489670912180246) (lf 14295802051) (lf 14295802051)) (node (lf 1080994218402152620) (lf 7453205264187376533526) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 1053968763756265526) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 134702926594110) (lf 1695947) (lf 1695947)) (node (lf 1121531563521802424) (lf 828755801064947750) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805764245) (lf 8855274910680699322396) (lf 10805764245) (lf 10805764245)) (node (lf 3691421747) (lf 1117015860944044108) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 792723697592205320) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 1302559) (lf 8412670155297269645356) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 9150621011627589025888) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 7010456379322219577356) (lf 7181492323) (lf 7181492323)) (lf 1116978477548142599))) (node (node (node (lf 352267) (lf 12886040640) (lf 352267) (lf 352267)) (node (lf 125905692565637) (lf 9150666023434607001652) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253893) (lf 1103473178908606496) (lf 14564253893) (lf 14564253893)) (node (lf 1080992568866095278) (lf 7231844337501482516506) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 936845490254913676) (lf 1080983766665396314) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8707709976289488486564) (lf 8412724206189379584058) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 134703328591940) (lf 132506252353743) (lf 132506252353743)) (node (lf 3227907) (lf 8191264187117543702566) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 131951865233436) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996995749) (lf 8412724220483030745172) (lf 103915996995749) (lf 103915996995749)) (node (lf 999920078253801626) (lf 999892582073188360) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195205)) (node (node (lf 12819095707) (lf 9150593961442522431532) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 134701583253512) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731139264581) (lf 7453223273088327909388) (lf 57731139264581) (lf 57731139264581)) (lf 1008900880973791243))))) (node (node (node (node (node (lf 90117) (lf 1053936877918584843) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 9150638997438796218412) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 134703462531080) (lf 12819325087) (lf 12819325087)) (node (lf 55531914428452) (lf 7453232280287582666764) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1663115) (lf 1035933476740448320) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 1026922976333217846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13960265924) (lf 1103489671583268896) (lf 13960265924) (lf 13960265924)) (node (lf 7583957040) (lf 7453223280784909303834) (lf 7583957040) (lf 7583957040))) (node (node (lf 1812127763) (lf 1053965465221333003) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 8855464078357723643962) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 1103496271471706186) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326211) (lf 792726999885283370) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 8634085118581622439964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 8486529211176512684116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853149) (lf 909823886718533640) (lf 14832853149) (lf 14832853149)) (lf 3227975))) (node (node (node (lf 1138823) (lf 1026919680415924276) (lf 1138823) (lf 1138823)) (node (lf 15100813469) (lf 864790089602433076) (lf 15100813469) (lf 15100813469)) (node (lf 869299194036617376) (lf 1103489670241091596) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15503777959) (lf 7453367388276404027404) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 136347495530503) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 32438747504683) (lf 981901273039798326) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314768067) (lf 134701181108260) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007219) (lf 7453223284083444187168) (lf 2007219) (lf 2007219))) (node (node (lf 29139004465157) (lf 1080992560946429963) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564847) (lf 125357211287616) (lf 1564847) (lf 1564847)) (node (lf 48384216547348) (lf 855760899175186440) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293455) (lf 7453367408067613327408) (lf 3293455) (lf 3293455))) (node (node (lf 8043618171440365453450) (lf 8412526040109193527340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 128657893703776) (lf 16711622837) (lf 16711622837)) (node (lf 15101321375) (lf 999910174259494920) (lf 15101321375) (lf 15101321375)) (lf 3244383))) (node (node (node (lf 1409392645) (lf 442379) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 8486457135990288580660) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1103492969312894996) (lf 14161633475) (lf 14161633475)) (node (lf 15906726059) (lf 7453232284685629177876) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302667) (lf 1080980466318344199) (lf 1302667) (lf 1302667)) (node (lf 102816082649251) (lf 1080983764853276726) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 1103496269324222506) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 7453250307880231714852) (lf 2040055) (lf 2040055))) (node (node (lf 14295670933) (lf 8855247889082935050268) (lf 14295670933) (lf 14295670933)) (node (lf 11879686289) (lf 1035944469373550668) (lf 11879686289) (lf 11879686289)) (node (lf 1549304248956297300) (lf 855768595756695560) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3211553) (lf 7674755366246876266558) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 102266124582956) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221098) (lf 9150612001129799385178) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709890896033) (lf 666609717644263436) (lf 123709890896033) (lf 123709890896033)) (lf 864776899690758172))) (node (node (node (lf 1237127) (lf 981886982677020730) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 8634085131775761973300) (lf 11611185315) (lf 11611185315)) (node (lf 15369543813) (lf 134700241584150) (lf 15369543813) (lf 15369543813)) (node (lf 1974503) (lf 7010555464011580047382) (lf 1974503) (lf 1974503))) (node (node (lf 3288473609) (lf 16107233392) (lf 3288473609) (lf 3288473609)) (node (lf 26391299260428) (lf 1117024657037197366) (lf 26391299260428) (lf 26391299260428)) (node (lf 53331750412365) (lf 134704671424600) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941693) (lf 855785095410728998) (lf 1941693) (lf 1941693))) (node (node (lf 14564139159) (lf 1116978477548535836) (lf 14564139159) (lf 14564139159)) (node (lf 12148170915) (lf 1117019159478976588) (lf 12148170915) (lf 12148170915)) (node (lf 50033282596890) (lf 765703198936973320) (lf 50033282596890) (lf 50033282596890)) (lf 3178801)) (node (node (lf 2080595991) (lf 119858310889516) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 9150639028225121796196) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 6125039685380314759180) (lf 15504023779) (lf 15504023779)) (lf 837764098019508268)))) (node (node (node (node (lf 155659) (lf 1116987274916986924) (lf 155659) (lf 155659)) (node (lf 53330676293649) (lf 98961147215924) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362584112) (lf 134705073340424) (lf 4362584112) (lf 4362584112)) (node (lf 1099008066820260004) (lf 765688909446594572) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 42334217674757) (lf 1116998269764829248) (lf 42334217674757) (lf 42334217674757)) (node (lf 15503581351) (lf 12885426230) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1103503965234642976) (lf 1663051) (lf 1663051)) (node (lf 16174948529) (lf 7453250302382673575962) (lf 16174948529) (lf 16174948529))) (node (node (lf 12013707411) (lf 1117015860944044043) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 9150639005135377612858) (lf 3154468903) (lf 3154468903)) (node (lf 6107586579) (lf 134704133898320) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 101166479114282) (lf 3260681) (lf 3260681))) (node (node (lf 102815008792731) (lf 8855464061865049227292) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680279) (lf 8634112170965712289876) (lf 34638307680279) (lf 34638307680279)) (node (lf 1008927827197329564) (lf 111063023042568) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162443))) (node (node (node (lf 1204363) (lf 1080962875944468532) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 8633941016587685855284) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 1103500665357533196) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 6272586620770541846548) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 14228217940) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 1053958868151468086) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053962173196812426) (lf 1103486373450989606) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859795) (lf 7674593220167616217120) (lf 1859795) (lf 1859795))) (node (node (lf 10182836931262867980292) (lf 1117024658312331376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446929) (lf 9150593972437638709312) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 909808493555515400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277077) (lf 909823888732012592) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 9150395803058917769260) (lf 18143888236557) (lf 18143888236557)) (node (lf 2039993) (lf 128658162139236) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 6051198665889813790732) (lf 1843297) (lf 1843297)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 125353654517814) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (node (lf 46734412128323) (lf 1103469879702585366) (lf 46734412128323) (lf 46734412128323)) (node (lf 1062978719843958954) (lf 7453340371076686266388) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 1117009263874179079) (lf 1433735) (lf 1433735)) (node (lf 8633859947400709554314) (lf 1053965465221333046) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989319) (lf 1103489672657010736) (lf 6375989319) (lf 6375989319)) (node (lf 66528440295513) (lf 909828290805055524) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7822230220957683957892) (lf 954848888547098652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833297) (lf 15301640268) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777877) (lf 765699900402040840) (lf 1777877) (lf 1777877)) (lf 3227941)) (node (node (lf 121506572181645) (lf 8412580083304722071596) (lf 121506572181645) (lf 121506572181645)) (node (lf 855786745484361882) (lf 9150666044325327929434) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013431976714698912) (lf 7231799293808627335180) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 10470121500))) (node (node (node (lf 1188959098322862084) (lf 1053944576715079738) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 8634103146174271488052) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106338197510) (lf 134702523695130) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974447) (lf 909828289865531414) (lf 1974447) (lf 1974447))) (node (node (lf 5436219409) (lf 16643981323) (lf 5436219409) (lf 5436219409)) (node (lf 130303739125901) (lf 8265096210403906191418) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418129) (lf 1103490773108179006) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023615) (lf 936849888703545382) (lf 2023615) (lf 2023615))) (node (node (lf 14564139169) (lf 8486457122796149047324) (lf 14564139169) (lf 14564139169)) (node (lf 837768498751226002) (lf 123159530176596) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 121510733373595) (lf 909818389160312840) (lf 121510733373595) (lf 121510733373595)) (lf 3309873)) (node (node (lf 6375596055) (lf 128654404042796) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 134699569741832) (lf 35738356211759) (lf 35738356211759)) (node (lf 15772475619) (lf 7010483400919983849484) (lf 15772475619) (lf 15772475619)) (lf 954857684640038919)))) (node (node (node (node (lf 548883) (lf 954862086109429812) (lf 548883) (lf 548883)) (node (lf 10625756967207516225552) (lf 1035926877187260468) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421857) (lf 1103466580496564236) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892455) (lf 855785093665898508) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 119856096297036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589991) (lf 116553870311478) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1103478676735262756) (lf 58829979623499) (lf 58829979623499)) (node (lf 974899) (lf 909828290133966874) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1053967666459263076) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 1116998268757835840) (lf 11879702695) (lf 11879702695)) (node (lf 14698569923) (lf 666609712007053320) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 7674755355251759988778) (lf 3195149) (lf 3195149))) (node (node (lf 120409073885339) (lf 9150620974244193681436) (lf 120409073885339) (lf 120409073885339)) (node (lf 65425170161687) (lf 9150639019429028773972) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913153249393756454942) (lf 909831583300042760) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178833))) (node (node (node (lf 1597587) (lf 105562444922934) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624773776) (lf 1026919677798481972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 3615931174303144902723) (lf 1103472078591655956) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 1621361843598311524) (lf 7969687075554907602964) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 647199) (lf 1008922874092453972) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 15033172022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 1103496269055787046) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 909828290536620064) (lf 2040053) (lf 2040053))) (node (node (lf 14295408787) (lf 8855211860285916020764) (lf 14295408787) (lf 14295408787)) (node (lf 11216124835161333678096) (lf 9150611986836148224064) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406036) (lf 855766396733407240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293463) (lf 999903583229689918) (lf 3293463) (lf 3293463))) (node (node (lf 17594132414476) (lf 954857684640120876) (lf 17594132414476) (lf 17594132414476)) (node (lf 34088820293674) (lf 136354877866086) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332287299617) (lf 828743704692031500) (lf 53332287299617) (lf 53332287299617)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 136348502523958) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (node (lf 11953868503918561476612) (lf 1103478675795738646) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175177957) (lf 828747003898052630) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 1053967664244621366) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 1103500667773452336) (lf 1712335) (lf 1712335)) (node (lf 8121024600) (lf 7453367401470543560740) (lf 8121024600) (lf 8121024600))) (node (node (lf 1252030385236402182) (lf 1053928081825644572) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 132504104607889) (lf 1117012562409111628) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950553) (lf 909815090625380360) (lf 16711950553) (lf 16711950553)) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 1116987273641558060) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9150612004428334268512) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 1035913685531148316))) (node (node (node (lf 1138699) (lf 105562445021248) (lf 1138699) (lf 1138699)) (node (lf 15369412773) (lf 8855473082258443518004) (lf 15369412773) (lf 15369412773)) (node (lf 15503843527) (lf 1103500666297057306) (lf 15503843527) (lf 15503843527)) (node (lf 1925295) (lf 6272613645666841002010) (lf 1925295) (lf 1925295))) (node (node (lf 11879587985) (lf 1035947770391609434) (lf 11879587985) (lf 11879587985)) (node (lf 103915460010125) (lf 131953878499386) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396716473473078755344) (lf 134702925938750) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3162371) (lf 7231979452087373643814) (lf 3162371) (lf 3162371))) (node (node (lf 118759605141654) (lf 125354795368476) (lf 118759605141654) (lf 118759605141654)) (node (lf 3557179412) (lf 131955623329876) (lf 3557179412) (lf 3557179412)) (node (lf 120410684874907) (lf 855777391849848840) (lf 120410684874907) (lf 120410684874907)) (lf 3277119)) (node (node (lf 12819112095) (lf 8412724198492798189612) (lf 12819112095) (lf 12819112095)) (node (lf 11732417495893935505438) (lf 134700912082952) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772442787) (lf 7969714092754625363980) (lf 15772442787) (lf 15772442787)) (lf 11543863340)))) (node (node (node (node (lf 1138821) (lf 12080734260) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 102266661453876) (lf 12953329823) (lf 12953329823)) (node (lf 106115288670369) (lf 1103475376589717516) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007335) (lf 101164465848332) (lf 15504007335) (lf 15504007335))) (node (node (lf 6346382602072256233604) (lf 126453166161996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12349391012) (lf 128649974612022) (lf 12349391012) (lf 12349391012)) (node (lf 99740291179273090748661770) (lf 1103492970386636836) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 64877763379250) (lf 7674755346455666966554) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1220629) (lf 1053968765970890854) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8486457142587358347328) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 747674506507681800) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162383) (lf 101166881767472) (lf 3162383) (lf 3162383))) (node (node (lf 120409073868947) (lf 810742494550982700) (lf 120409073868947) (lf 120409073868947)) (node (lf 531454995955236886) (lf 131956025983066) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 123710025195727) (lf 909835981346619400) (lf 123710025195727) (lf 123710025195727)) (lf 3211609))) (node (node (node (lf 872488965) (lf 116553870131207) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 1116991671688069172) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 134702523645972) (lf 15235326147) (lf 15235326147)) (node (lf 7181451338) (lf 7674566191972782178324) (lf 7181451338) (lf 7181451338))) (node (node (lf 1187975) (lf 1035944471856726100) (lf 1187975) (lf 1187975)) (node (lf 129204361732267) (lf 16107044918) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336164282380) (lf 1103478677137915946) (lf 42336164282380) (lf 42336164282380)) (node (lf 2023543) (lf 8191264183819008819232) (lf 2023543) (lf 2023543))) (node (node (lf 12147990677) (lf 8264952078723155656732) (lf 12147990677) (lf 12147990677)) (node (lf 12953460911) (lf 9150666030031676768320) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 747682203089190920) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 936859785516154954) (lf 3277083) (lf 3277083))) (node (node (lf 88521223397517) (lf 1035922479140749356) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 8412724223781565628506) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332220182560) (lf 7453151215494289850380) (lf 53332220182560) (lf 53332220182560)) (lf 136348770959367))) (node (node (node (lf 73735) (lf 954865384644313146) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 8855419039062914973748) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 1103490770423824406) (lf 15369543875) (lf 15369543875)) (node (lf 16175161575) (lf 7453223278585886048278) (lf 16175161575) (lf 16175161575))) (node (node (lf 2214731789) (lf 15436144742) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 1080990361923141686) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 7453250308979743342630) (lf 2007277) (lf 2007277))) (node (node (lf 12416376981) (lf 9150422815860589019164) (lf 12416376981) (lf 12416376981)) (node (lf 3959857203) (lf 1035953265466703948) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 855774093314916360) (lf 50033349713947) (lf 50033349713947)) (lf 3195179)) (node (node (lf 2214846491) (lf 8486457131592242069548) (lf 2214846491) (lf 2214846491)) (node (lf 12685058221) (lf 9150639026026098540640) (lf 12685058221) (lf 12685058221)) (node (lf 6913024067) (lf 7231817308207136849932) (lf 6913024067) (lf 6913024067)) (lf 1116978478555529244))) (node (node (node (lf 614411) (lf 981890281211904064) (lf 614411) (lf 614411)) (node (lf 8412526040113556504708) (lf 954865381221548086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564335815) (lf 1103475377931894816) (lf 14564335815) (lf 14564335815)) (node (lf 1974385) (lf 7453205266386399789082) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1117012563684425818) (lf 1204243) (lf 1204243)) (node (lf 8707655931444491223180) (lf 8486511182484352008250) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079633) (lf 1103496271203270726) (lf 16175079633) (lf 16175079633)) (node (lf 3252619) (lf 909818391173873702) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 136349911810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 99517816152213) (lf 8486511196778003169364) (lf 99517816152213) (lf 99517816152213)) (node (lf 990912328639266970) (lf 101166881308680) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227973)) (node (node (lf 14966579355) (lf 8486529189186280128556) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 134701985955848) (lf 12953575611) (lf 12953575611)) (node (lf 57731139264549) (lf 738667311682322444) (lf 57731139264549) (lf 57731139264549)) (lf 1008900883859898412))))) (node (node (node (node (node (lf 155653) (lf 1053936880133685292) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 9150666019036560490540) (lf 1318945) (lf 1318945)) (node (lf 864796144299262110) (lf 134703730999304) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57181383196708) (lf 828755799320117260) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1155085) (lf 1053947873035026443) (lf 1155085) (lf 1155085)) (node (lf 10847144912193109417990) (lf 1080966172666970166) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14497136836) (lf 1103490771094913056) (lf 14497136836) (lf 14497136836)) (node (lf 62129386946608) (lf 828753601236353050) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 5570256915) (lf 1053965467436007520) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 9150611983537613340730) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1103500669518282826) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 855785095679164458) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 9150593952646429409308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9002857884217955877012) (lf 8634103163766457532500) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 999895880608120840) (lf 15101305045) (lf 15101305045)) (lf 3260743))) (node (node (node (lf 1204359) (lf 1035926879670681652) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 7822284277342989189172) (lf 106113677893777) (lf 106113677893777)) (node (lf 869298094524989600) (lf 1103490769752735756) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 135805189808295) (lf 7453376395475658784780) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 139275) (lf 136348502523980) (lf 139275) (lf 139275)) (node (lf 58827026571307) (lf 1008922871206674486) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 1103475378334548006) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 46731190509573) (lf 1080992562758418538) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450033) (lf 126456722931776) (lf 1450033) (lf 1450033)) (node (lf 46734747664404) (lf 891789696731021320) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 7453376415266868084784) (lf 3326223) (lf 3326223))) (node (node (lf 8043618172539877081226) (lf 8486313016404165951532) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 131956428636256) (lf 16711622837) (lf 16711622837)) (node (lf 14967070927) (lf 5534689831825006821388) (lf 14967070927) (lf 14967070927)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 1138742) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 8634031088580233429044) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1103496267847827476) (lf 15235375299) (lf 15235375299)) (node (lf 15772442827) (lf 7453250299084138692628) (lf 15772442827) (lf 15772442827))) (node (node (lf 1433739) (lf 1080980467862077524) (lf 1433739) (lf 1433739)) (node (lf 129205167055019) (lf 1117012562409111606) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 134701583761450) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 765702103586127908) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686381) (lf 1080980466318344268) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 891797393312530440) (lf 15101272277) (lf 15101272277)) (node (lf 3244321) (lf 972888577166475338) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 8264979109117012951084) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844221082) (lf 8855473103149164445786) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709622460577) (lf 5682272791614206427148) (lf 123709622460577) (lf 123709622460577)) (lf 85771235721244))) (node (node (node (lf 1368199) (lf 1008908580441292858) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 8855446060660679245876) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276495052932) (lf 1103469879971020826) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175128783) (lf 7231916392896497319958) (lf 16175128783) (lf 16175128783))) (node (node (lf 5435957257) (lf 16107266160) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 9150449853951027707962) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434573) (lf 134705074077790) (lf 62127843434573) (lf 62127843434573)) (node (lf 1810621) (lf 882806693175001126) (lf 1810621) (lf 1810621))) (node (node (lf 12416458901) (lf 116558702215196) (lf 12416458901) (lf 12416458901)) (node (lf 12148170899) (lf 1117021358502264908) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350219) (lf 792724797103849480) (lf 122610379350219) (lf 122610379350219)) (lf 3211569)) (node (node (lf 4228112411) (lf 123156845821996) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 9150666049822886068324) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772459235) (lf 6272613637970259607564) (lf 15772459235) (lf 15772459235)) (lf 864785690750451723)))) (node (node (node (node (lf 286731) (lf 837768496066019380) (lf 286731) (lf 286731)) (node (lf 10625612834976808796176) (lf 12080037940) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4362584096) (lf 16442523656) (lf 4362584096) (lf 4362584096)) (node (lf 1099004218327990436) (lf 7010555458514021908492) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 42334217805837) (lf 1116998270033264704) (lf 42334217805837) (lf 42334217805837)) (node (lf 1035923583015338118) (lf 1026926274868150326) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033081294923) (lf 134700912672800) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506990543024) (lf 828759098794573850) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 14161191059) (lf 14161191059)) (node (lf 4228243499) (lf 9150666026733141884986) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1103503968992739416) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 7453340383171314171946) (lf 3293449) (lf 3293449))) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 8855473099850629562452) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 122058139484168) (lf 1826911) (lf 1826911)) (lf 3195211))) (node (node (node (lf 1335435) (lf 1116991672695062580) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 9150449850652492824628) (lf 15100813457) (lf 15100813457)) (node (lf 5570601027) (lf 134699570495500) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642343) (lf 7010456383720266088468) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385035) (lf 981901276328181844) (lf 385035) (lf 385035)) (node (lf 58827831894059) (lf 1080980466318344246) (lf 58827831894059) (lf 58827831894059)) (node (lf 8634058124478159274122) (lf 1103489671985922086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 828755800662294560) (lf 1859763) (lf 1859763))) (node (node (lf 10182981046450943836164) (lf 8412490002516081475612) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11215908654132681342992) (lf 8486529200181396406336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 720658405899026440) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162391) (lf 891817192172601406) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 837764092583657516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 6124985642184786214924) (lf 53332690018385) (lf 53332690018385)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 126453166161974) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 123157382692916) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150531) (lf 1103472078725873686) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177963) (lf 7674755343157132083220) (lf 16175177963) (lf 16175177963))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 8633913991695816810634) (lf 1080987063388209206) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 1103490772168654896) (lf 14027448523) (lf 14027448523)) (node (lf 66528373178456) (lf 101166076461092) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1237015) (lf 10469425180) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 15435874380) (lf 12953460881) (lf 12953460881)) (node (lf 16711885013) (lf 792721498568917000) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 6936696433977169445004) (lf 8633941012189639344172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559227) (lf 8486529217773582450784) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976446263456) (lf 7453160222693544607756) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 981870490002604060))) (node (node (node (lf 1188959098322862084) (lf 1080966174479351866) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185285) (lf 8855464075059188760628) (lf 11611185285) (lf 11611185285)) (node (lf 1468229558850871302) (lf 1103486372645683226) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1925351) (lf 936849887629803542) (lf 1925351) (lf 1925351))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 9150539925943575281722) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502292496) (lf 1103492972131467326) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577716415) (lf 972878685722574886) (lf 16577716415) (lf 16577716415))) (node (node (lf 101165808402580) (lf 8855392004271011168284) (lf 101165808402580) (lf 101165808402580)) (node (lf 1482805) (lf 125358553464916) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 999890383049900040) (lf 122610245066955) (lf 122610245066955)) (lf 3326257)) (node (node (lf 6375858207) (lf 131952938975276) (lf 6375858207) (lf 6375858207)) (node (lf 35738356211743) (lf 134700106678280) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 7231844329804901122060) (lf 15504007363) (lf 15504007363)) (lf 954857688062918700)))) (node (node (node (node (lf 548899) (lf 954862086377865268) (lf 548899) (lf 548899)) (node (lf 10805829789) (lf 1053941275965177908) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 1103469879031496716) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273482279) (lf 882806691430170636) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 81000834017453136398098442) (lf 123154631229516) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416589989) (lf 622646) (lf 12416589989) (lf 12416589989)) (node (lf 58829174300739) (lf 1103486373316771876) (lf 58829174300739) (lf 58829174300739)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 1080989262411497483) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (node (lf 14698569875) (lf 693631310173929480) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 8191264189316566958122) (lf 3244301) (lf 3244301))) (node (node (lf 102815008776339) (lf 8855491083462813499420) (lf 102815008776339) (lf 102815008776339)) (node (lf 65424633159703) (lf 9150666041026793046100) (lf 65424633159703) (lf 65424633159703)) (node (lf 12913153249393756454942) (lf 999903577189629960) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211601))) (node (node (node (lf 1597603) (lf 5100716039) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 1035926877187440692) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1103473178103300116) (lf 13356277955) (lf 13356277955)) (node (lf 1621361844068098150) (lf 6272613642368306118676) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 647215) (lf 1026937272333533268) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 15301640246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1103500667102363686) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 7231979448788838760480) (lf 2007269) (lf 2007269))) (node (node (lf 99516339626131) (lf 9150359765465805717532) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702701) (lf 8855473088855513284672) (lf 11879702701) (lf 11879702701)) (node (lf 9002984002601856041108) (lf 909809593067159560) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 104465953521726) (lf 3162395) (lf 3162395))) (node (node (lf 15944663597068) (lf 11543167020) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293658) (lf 131957099724906) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332622901328) (lf 7010429357724455305228) (lf 53332622901328) (lf 53332622901328)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 136348770959414) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 131953475846196) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953940561512599404548) (lf 134702523662358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177901) (lf 7453178242589612261398) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842271574581133446) (lf 15033524320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055131685) (lf 1080989262411497526) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1103503966308384816) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 7453376408669798318116) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671546515) (lf 1080949679992520732) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 1026943867054456908) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2040025) (lf 747687700647411720) (lf 2040025) (lf 2040025)) (lf 3260711)) (node (node (lf 8117414155484147122316) (lf 116559775957036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 8634112177562782056544) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 6493947545257412608012) (lf 7181475939) (lf 7181475939)) (lf 1053928084040663068))) (node (node (node (lf 106507) (lf 954868683447631936) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 9150620987438333214772) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 134700510019610) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892559) (lf 828750302701420570) (lf 1892559) (lf 1892559))) (node (node (lf 14027071633) (lf 1053962166686400523) (lf 14027071633) (lf 14027071633)) (node (lf 130303739076749) (lf 136351925076026) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206735) (lf 1103490773510832196) (lf 15101206735) (lf 15101206735)) (node (lf 3187075) (lf 7453340380972290916390) (lf 3187075) (lf 3187075))) (node (node (lf 118759605141652) (lf 126454307012636) (lf 118759605141652) (lf 118759605141652)) (node (lf 29140413874196) (lf 136353669906516) (lf 29140413874196) (lf 29140413874196)) (node (lf 999920078253867210) (lf 891806189405683720) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 14966595743) (lf 8634085127377715462188) (lf 14966595743) (lf 14966595743)) (node (lf 11732412989545260630046) (lf 134701180551176) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8634112179769926238370) (lf 828752500785184780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 981879282806915083)))) (node (node (node (node (lf 1204357) (lf 981883684142137396) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 8264979113515059462196) (lf 15100813471) (lf 15100813471)) (node (lf 869299194305118384) (lf 1103478675124649996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 127008828350631) (lf 7231979437793722482700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 702640716170477700) (lf 128649974611979) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12349472934) (lf 131948912148534) (lf 12349472934) (lf 12349472934)) (node (lf 99740291233317385788735498) (lf 1103496268921569316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 7969903251635556663322) (lf 2023669) (lf 2023669))) (node (node (lf 29139004465171) (lf 1080990363735162982) (lf 29139004465171) (lf 29139004465171)) (node (lf 1433771) (lf 8855392024062220468288) (lf 1433771) (lf 1433771)) (node (lf 46734814781461) (lf 765688905285599240) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 7231979457584931782704) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 7084360466799689891884) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 136354072559706) (lf 12953526453) (lf 12953526453)) (node (lf 15101321435) (lf 999907975236206600) (lf 15101321435) (lf 15101321435)) (lf 3227993))) (node (node (node (lf 1409359877) (lf 116553870131211) (lf 1409359877) (lf 1409359877)) (node (lf 3422871587) (lf 116560312827956) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 1103486372243030036) (lf 13624729795) (lf 13624729795)) (node (lf 7181451306) (lf 7969714097152671875092) (lf 7181451306) (lf 7181451306))) (node (node (lf 1302673) (lf 1053958870097805396) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 16643981366) (lf 102815948431523) (lf 102815948431523)) (node (lf 43985633050636) (lf 134702523826218) (lf 43985633050636) (lf 43985633050636)) (node (lf 8121147495) (lf 828753601907441700) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 8412526031313100505116) (lf 14295474325) (lf 14295474325)) (node (lf 16174686383) (lf 14227767372) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769429) (lf 765696601867108360) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293467) (lf 111063023288394) (lf 3293467) (lf 3293467))) (node (node (lf 121506840682651) (lf 1053936877918666796) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015911276699) (lf 9150593986731289870426) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212113) (lf 7674512144379207122956) (lf 123710025212113) (lf 123710025212113)) (lf 774704907143184412))) (node (node (node (lf 188423) (lf 954865384912748602) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 9150566944242804670516) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 1103496267982045206) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974507) (lf 828753600967917590) (lf 1974507) (lf 1974507))) (node (node (lf 3288473613) (lf 15435874315) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309604) (lf 1117019159478976566) (lf 26391299309604) (lf 26391299309604)) (node (lf 1695943) (lf 134703463465030) (lf 1695943) (lf 1695943)) (node (lf 2007261) (lf 828759099599880230) (lf 2007261) (lf 2007261))) (node (node (lf 14563860629) (lf 9150449837458353291292) (lf 14563860629) (lf 14563860629)) (node (lf 3557187603) (lf 1080989262411497548) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083914) (lf 891802890870751240) (lf 51683154083914) (lf 51683154083914)) (lf 3244331)) (node (node (lf 2214846487) (lf 8634031084182186917932) (lf 2214846487) (lf 2214846487)) (node (lf 12685058205) (lf 9150666047623862812768) (lf 12685058205) (lf 12685058205)) (node (lf 6913024035) (lf 7453178237092054122508) (lf 6913024035) (lf 6913024035)) (lf 1116978478823964700))) (node (node (node (lf 1155211) (lf 1008911876090232843) (lf 1155211) (lf 1155211)) (node (lf 1368103) (lf 12482723894) (lf 1368103) (lf 1368103)) (node (lf 14564335813) (lf 1103478676466827296) (lf 14564335813) (lf 14564335813)) (node (lf 62129454063665) (lf 7674566195271317061658) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 1026943867054456843) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 8855446063959214129210) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 1103500669249847366) (lf 15101206673) (lf 15101206673)) (node (lf 3260675) (lf 828759099868315690) (lf 3260675) (lf 3260675))) (node (node (lf 50031738740763) (lf 9150566931048665137180) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 8634085149367948017748) (lf 101716973625493) (lf 101716973625493)) (node (lf 999919527894007962) (lf 855780690384781320) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342661)) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 12953575599) (lf 16443179016) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 6494001588452941152268) (lf 57731139018789) (lf 57731139018789)) (lf 1026915279751708683))))) (node (node (node (node (node (lf 286725) (lf 1080958476085461003) (lf 286725) (lf 286725)) (node (lf 53330676293663) (lf 837768490630168628) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 134704133701640) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 7231889365801174908940) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217707533) (lf 1053947875249963072) (lf 42334217707533) (lf 42334217707533)) (node (lf 88859811120685952352403462) (lf 1116994970222805046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14497218758) (lf 1103492970118201376) (lf 14497218758) (lf 14497218758)) (node (lf 16175177937) (lf 7010510430214329516058) (lf 16175177937) (lf 16175177937))) (node (node (lf 10134659219) (lf 1080987065200279648) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 8855473085556978401338) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 134703731245130) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 909828291207708714) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424645268) (lf 8855464092651374805076) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101304989) (lf 104465953177608) (lf 15101304989) (lf 15101304989)) (lf 3293511))) (node (node (node (lf 1335431) (lf 1053941278180196404) (lf 1335431) (lf 1335431)) (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 1103492968776024076) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7969930265536739541004) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253969) (lf 136348770959436) (lf 253969) (lf 253969)) (node (lf 32438613270563) (lf 1026937269984591926) (lf 32438613270563) (lf 32438613270563)) (node (lf 1053955576127045770) (lf 1103478676869480486) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 7010510433512864399392) (lf 2023635) (lf 2023635))) (node (node (lf 46732801187861) (lf 1117021359777448042) (lf 46732801187861) (lf 46732801187861)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (node (lf 48384216432660) (lf 909804095508938760) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195157) (lf 7674755358550294872112) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 8633886968994110799916) (lf 1286173) (lf 1286173)) (node (lf 1581241) (lf 136354475212896) (lf 1581241) (lf 1581241)) (node (lf 14967070879) (lf 5682263784414951669772) (lf 14967070879) (lf 14967070879)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 119856096297014) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 8855392017465150701620) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1103503964429336596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442795) (lf 7453277320681902964756) (lf 15772442795) (lf 15772442795))) (node (node (lf 1695883) (lf 1080980466318344203) (lf 1695883) (lf 1695883)) (node (lf 129205167022243) (lf 1026943867054456886) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 134702523875376) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7453277329477995986980) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670533) (lf 837755296490635292) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766673) (lf 1117009263874179148) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 909811792090447880) (lf 15101272277) (lf 15101272277)) (lf 3277089)) (node (node (lf 121506840682637) (lf 9150422824656682041388) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844155546) (lf 9150621008329054142554) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1013431976714764496) (lf 5903633720499123699724) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 954848892238331932))) (node (node (node (lf 1630343) (lf 1026922978950807610) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 9150593965840568942644) (lf 15369281699) (lf 15369281699)) (node (lf 56630151012419) (lf 1103473178505953306) (lf 56630151012419) (lf 56630151012419)) (node (lf 16175128751) (lf 7453277321781414592534) (lf 16175128751) (lf 16175128751))) (node (node (lf 3288604689) (lf 16643981319) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 1116994970222952506) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 16443179112) (lf 62128917192783) (lf 62128917192783)) (node (lf 134156258083004) (lf 891813892429758502) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 14563942549) (lf 8265096193911231774748) (lf 14563942549) (lf 14563942549)) (node (lf 12550824099) (lf 1117024657037197388) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 101166210138120) (lf 122610379350171) (lf 122610379350171)) (lf 3244337)) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244527) (lf 9150639029324633423974) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 6493974566855176880140) (lf 15369789635) (lf 15369789635)) (lf 864785695783780396)))) (node (node (node (node (lf 548875) (lf 864790093830291508) (lf 548875) (lf 548875)) (node (lf 10625756950164884652048) (lf 1008905279020384308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738289045536) (lf 1103463281961631756) (lf 35738289045536) (lf 35738289045536)) (node (lf 9003074083391570215076) (lf 7453277316283856453644) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 116557561364556) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 1080969471201902646) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 1103473179177041956) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 7010555466210603302938) (lf 974947) (lf 974947))) (node (node (lf 10403111059) (lf 1035953267949748324) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1026926274868248640) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 134704670769240) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 7453367404769078444074) (lf 3326217) (lf 3326217))) (node (node (lf 102814874558611) (lf 8634112140179386712092) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 9150621005030519259220) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034767) (lf 882809985133166600) (lf 53332690034767) (lf 53332690034767)) (lf 3244363))) (node (node (node (lf 1597579) (lf 1116991672963498036) (lf 1597579) (lf 1597579)) (node (lf 15101075617) (lf 12080218164) (lf 15101075617) (lf 15101075617)) (node (lf 5033746499) (lf 1103464382010146836) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 7453178241490100633620) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 385031) (lf 1008922871206674439) (lf 385031) (lf 385031)) (node (lf 58827831861283) (lf 1117009263874179126) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535388921925) (lf 1103490771497566246) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 10537312403) (lf 8486276978811053899804) (lf 10537312403) (lf 10537312403)) (node (lf 11216124826914795126800) (lf 8634103152771341254720) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 747680004065902600) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227927) (lf 909831590682116158) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 864785690750533676) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 136354743648356) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 6272559594774731063308) (lf 53332690018337) (lf 53332690018337)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 128652189450294) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 125356405981236) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 1103473178237517846) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906726117) (lf 8191264177221939052564) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433759) (lf 1117009265149542484) (lf 1433759) (lf 1433759)) (node (lf 8633913990596238000266) (lf 1117015860944044086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 1103492971191943216) (lf 14027448519) (lf 14027448519)) (node (lf 8121139304) (lf 7305766427282834440228) (lf 8121139304) (lf 8121139304))) (node (node (lf 10256632915856606773254) (lf 1026906483658768412) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174817457) (lf 16107044940) (lf 16174817457) (lf 16174817457)) (node (lf 16711950553) (lf 855771894291628040) (lf 16711950553) (lf 16711950553)) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 9150449846254446313516) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 8634103170363527299168) (lf 12685107381) (lf 12685107381)) (node (lf 1013430876934635680) (lf 5903651734897633214476) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 1008892087766876188))) (node (node (node (lf 145136138895364) (lf 1116994971229945914) (lf 145136138895364) (lf 145136138895364)) (node (lf 15369347237) (lf 9150611980239078457396) (lf 15369347237) (lf 15369347237)) (node (lf 12027736546106338197510) (lf 1103489671180615706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772475567) (lf 7453340372176197894166) (lf 15772475567) (lf 15772475567))) (node (node (lf 11879456909) (lf 1008926172627337306) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511117) (lf 123157785346106) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396716465226540220432) (lf 1103500668712976446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1827007) (lf 999900283486847014) (lf 1827007) (lf 1827007))) (node (node (lf 118757994446996) (lf 9150539909450900865052) (lf 118757994446996) (lf 118757994446996)) (node (lf 29140480991253) (lf 126458065109076) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 792726996127137800) (lf 122610245066907) (lf 122610245066907)) (lf 3162431)) (node (node (lf 10805829787) (lf 136350985551916) (lf 10805829787) (lf 10805829787)) (node (lf 34638576148511) (lf 134700240912392) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007331) (lf 7453205258689818394636) (lf 15504007331) (lf 15504007331)) (lf 954857684640038923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080701492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1080962874132054068) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 1103472078054785036) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273252903) (lf 909828289194442764) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 125351037075467) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275492) (lf 125351037075510) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829979639883) (lf 1103489671851704356) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 101165405372442) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 1080989264223535204) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 8265096213702441074752) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 720652908340805640) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 909820590197129258) (lf 3293453) (lf 3293453))) (node (node (lf 120407194820755) (lf 9150638988642703196188) (lf 120407194820755) (lf 120407194820755)) (node (lf 531458844581576742) (lf 123159932829786) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1576312652513787934) (lf 891820483057057800) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 5100716043) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1053941275965358132) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1103475377126588436) (lf 13624713411) (lf 13624713411)) (node (lf 1621361844068098148) (lf 7010483405318030360596) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 81605370723245044590002182) (lf 1026937272601968724) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 15435874358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633099844) (lf 1103503965637296166) (lf 43985633099844) (lf 43985633099844)) (node (lf 2007253) (lf 7453340377673756033056) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670547) (lf 810733698457960476) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751783085) (lf 9150620994035402981440) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 720660604922314760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 909834889216999492) (lf 3195163) (lf 3195163))) (node (node (lf 17594132365324) (lf 1008900880973873196) (lf 17594132365324) (lf 17594132365324)) (node (lf 32438948806682) (lf 136355146301546) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332622901280) (lf 7231790286609372577804) (lf 53332622901280) (lf 53332622901280)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 864793392365174842) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 136351522422836) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565910645915652) (lf 1103486372377247766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676909) (lf 6493974572352735019030) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 15301927012) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 1117018059967332406) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 134701986414640) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 8191264186018032074788) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 86871553228934) (lf 1116978477548355612) (lf 86871553228934) (lf 86871553228934)) (node (lf 1466419) (lf 1053965465221333068) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 765702099425329160) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 8265096202707324796972) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559213) (lf 8855473106447699329120) (lf 12953559213) (lf 12953559213)) (node (lf 6778806339) (lf 828747003226963980) (lf 6778806339) (lf 6778806339)) (lf 1080949681804935196))) (node (node (node (lf 221195) (lf 12886007872) (lf 221195) (lf 221195)) (node (lf 125906229502117) (lf 9150639001836842729524) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382981) (lf 1103472079396962336) (lf 14027382981) (lf 14027382981)) (node (lf 1892527) (lf 7010483408616565243930) (lf 1892527) (lf 1892527))) (node (node (lf 14027202705) (lf 1053962168901124186) (lf 14027202705) (lf 14027202705)) (node (lf 6936768500368374268044) (lf 9150566947541339553850) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16174948559) (lf 1103503967650562116) (lf 16174948559) (lf 16174948559)) (node (lf 3195139) (lf 7674755353052736733222) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 128653330300956) (lf 1269787) (lf 1269787)) (node (lf 3557064724) (lf 9150566961834990714964) (lf 3557064724) (lf 3557064724)) (node (lf 999920078253867162) (lf 909820588183601160) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178821)) (node (node (lf 10671579287) (lf 8855446056262632734764) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 134701314785288) (lf 106115691405487) (lf 106115691405487)) (node (lf 1876069) (lf 7010501415318493364236) (lf 1876069) (lf 1876069)) (lf 981879286095626284)))) (node (node (node (node (lf 1335429) (lf 1008905281906409524) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 8412553066105004310580) (lf 10805813393) (lf 10805813393)) (node (lf 869299194305118368) (lf 134702523580428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781959) (lf 7453340366678639755276) (lf 16577781959) (lf 16577781959))) (node (node (lf 774698310208405636) (lf 128652189450316) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12349472932) (lf 136347495530550) (lf 12349472932) (lf 12349472932)) (node (lf 120410416439491) (lf 1103500666968145956) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007267) (lf 8191264180520473935898) (lf 2007267) (lf 2007267))) (node (node (lf 46731190509587) (lf 1117019159478976519) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 9150539929242110165056) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 792710503452475400) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7305766433879904206896) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 98967589650476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 125359358771296) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195679) (lf 936859778536783880) (lf 123710025195679) (lf 123710025195679)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 116557561364534) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 8265096207105371308084) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1103489670777962516) (lf 14161600707) (lf 14161600707)) (node (lf 7181254698) (lf 7453223277486374420500) (lf 7181254698) (lf 7181254698))) (node (node (lf 1433745) (lf 1053958868151468043) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 1026940568519524406) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 1103486373719425066) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 12147925125) (lf 8486313007608072929308) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607919) (lf 1008922871206674508) (lf 132504104607919) (lf 132504104607919)) (node (lf 189122443157588) (lf 792718200033984520) (lf 189122443157588) (lf 189122443157588)) (node (lf 3326235) (lf 7453367415764194721854) (lf 3326235) (lf 3326235))) (node (node (lf 86322065875085) (lf 1080958476085542956) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 8486529214475047567450) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 7969660049559096819724) (lf 123710025179345) (lf 123710025179345)) (lf 810733704162213916))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 8412724202890844700724) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369674949) (lf 1103500666028621846) (lf 15369674949) (lf 15369674949)) (node (lf 16175161551) (lf 7453232285785140805654) (lf 16175161551) (lf 16175161551))) (node (node (lf 5435957261) (lf 15436177510) (lf 5435957261) (lf 5435957261)) (node (lf 26391299309580) (lf 1080992560946430006) (lf 26391299309580) (lf 26391299309580)) (node (lf 1827023) (lf 134703731900490) (lf 1827023) (lf 1827023)) (node (lf 2007229) (lf 7231916401692590342182) (lf 2007229) (lf 2007229))) (node (node (lf 12416458903) (lf 1035913683047907356) (lf 12416458903) (lf 12416458903)) (node (lf 3959873587) (lf 1117018059967332428) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083866) (lf 909817289648668680) (lf 51683154083866) (lf 51683154083866)) (lf 3260715)) (node (node (lf 4228128799) (lf 8855392013067104190508) (lf 4228128799) (lf 4228128799)) (node (lf 12684992669) (lf 8634112179761805312100) (lf 12684992669) (lf 12684992669)) (node (lf 7181459523) (lf 7674539165976971395084) (lf 7181459523) (lf 7181459523)) (lf 810742500255236140))) (node (node (node (lf 1269899) (lf 1026926274868150283) (lf 1269899) (lf 1269899)) (node (lf 56628540203047) (lf 981886979388424246) (lf 56628540203047) (lf 56628540203047)) (node (lf 118761216065732) (lf 134702523744288) (lf 118761216065732) (lf 118761216065732)) (node (lf 7584153680) (lf 7969714100451206758426) (lf 7584153680) (lf 7584153680))) (node (node (lf 1812111379) (lf 1026943869671735392) (lf 1812111379) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 9150593969139103825978) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174948497) (lf 1103503967784779846) (lf 16174948497) (lf 16174948497)) (node (lf 3293443) (lf 7010555475006696325162) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707987) (lf 8412724189696705167388) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857885867424759972) (lf 8855446078252865290324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305051) (lf 882802288551657480) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 14966579351) (lf 8855473077860397006892) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 134702925594632) (lf 12953575583) (lf 12953575583)) (node (lf 57181383442500) (lf 828753600296828940) (lf 57181383442500) (lf 57181383442500)) (lf 1026915282369413164))))))
set_option maxRecDepth 524288 in
private def p35304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c14380b7217b109c2338613097e42ee792847580ce11d285bc30f00be01dc85b90b9875e08ec15b875d0f661d4c7de50b7861e0794833d0671cc140be77a8f211d323c346c98e1f00be0c1c03b823b01c600ec16b902f056540267448e911bba3a2c02f830f00ea0b5c80450b5830e42ce81e82b6a0cf419c6bb503da07a1cea826c07700be0c3c1c78e671a6a39846e680e3075e08ec01d82b7205f40bc3ae4757a09a1d5a858c6e5083939ae774838f1cd51e463ba8790a15f1ed439a50ad80ea037416d8045011d0a0e3d987b70e961d4c3b28261050618a419750ab81fa053a854c03308c9429e0848036a14b07c406a50a3806a119280fd01f056d0b3604082cca143156c34d509f80be0a0a390c721016d414e02f9052a13b15442e7509b81ee133c06a509981ee425e26880d49fcf3f9c049509586760352849c33d01a91cae3d8872aa1231024106508f81aa03bc07981d6a11b1dfc382508b9fae1e02844c05b00d1421e38290609fd73fac05b508586163ef2841c0f70f051e363c087b70f191e0e040831101a912a604184a880db016c05b871b0f6a1c1403680071f7d0d2e1a580d480d7016c035471f816e1c6c38f87b50f661c143c1806b80d611a2256c08309594206032831301a941fe0389017042541f60038068a0f70e3c7e65079856e00440c050778076024a83ad0150eb941ce07184c7072541c6260805b1ff511ae02d846aa0df038c2658617072501ae004806a8e4b1c9405b506d80b60542835c3e504193db62d88f6c8df740543cb439380b61bea1c5c39307161a6a834c71b016d3efe7df82829ff30e3c7fc506781c63f3282fc05b20bd419680a8766a0c70384830c05b00e1417e01f8068a0bb03841838fcca0b7016c7f0502b80b640aa82cc4090665415e2d884f09ff30c3c7e6c05b1ff21e943ab82810022001c7e64ff980b61c343998ff89fd73fac1425055834e083a3b9c7b10ee5414e08181e300f20ebc1c78181208241467f687389fab005c05b8fd50ded413e3d287608ef71ecc3bd47898eea1e22826c7a50e793f9e7f380b6a0971c7405b4f6d816e13c47b6871aa09300f402d80e1035201ac393812aa08f405c106504580b60364047806b2087405438a50418206053a5adcbbf09262d6a158c079056140fe29d816ea07b1ec43af47198f321dd438c503b811e40e63b087a50e2d40de03e80ef05da403281acfed0eb91c8e39180b6a0670d6c1b9503181e21a327c5c7591f160cb2804c23b20123ef2817c7b30e1201a2816c3a7083940ae020806ca05318ac3674fe581da3f92393c7270f6e1c1a813c35b0769409626980d4a0470c9414e4fb7817a030c7db502186b60dc280fc0b71faa1d6a80ec7b50eb1406e2038332a0331ecc3a950178e8a40563d98708a027017c8084fe980ba3fa27f9c75b1fe60cba808c03d00d11c4e3db8712a01f03c4806c0510135402e03c805f04763ff4804c2b30ea2401e3db875a9fd73fac3a9500580be3ff2801c1db035602dc0488fe78e361ed43884701925e24fc12d89868deb1d3c3ab86f50e021c143c38fe6a0031c7c05b46fb816e1c6c38f86f50df61c143c18fe79fce01b27ffc7b30f053ff611d82829ff710bc2374ff980d200140a74ff7811e0cb47fac7131fe71edc3b24ff181063fbe26680d49fd33fa405b4fed8f661cba7f5c7b30e3d3fa63908f83029d1dae380876a9fcf00242354fe580fa070c7db4fe38f6a1cb27e9c05d1fa53f860348fb9816e3ee43824fdf8f621cea7eec77f0e813f267e4874e9fb7078c0a74fd98f6a1d3a7ebc7b70e6d1dfe3da877e9fab1edc38e41a180fe06827e9c1031fa302dc38f8fcf8df61cbc0a847318e621ec43aa4fcd829e01a47e5c72d1f931ed43824fc78e863f163db87269efb020c7be4fc38e021d5a7e0c5d50c753efe3ab80b70e021c8a7dec23b05013eee19680b70ec63ee63da871a9f6f013c04d41a580fe06927dac24904961ac27d9c6c30daf1acc1d486d69f6305ec0d84faf864a102a7d6c6b30dad3eae12280369f53087c09e81d09f4f08242064fa58d6e0d840a183809f4703d421246d58d661b527d0c2290b9d3e7e1e283c706ce0b2a19fc353067e03527cec031006617d27cdc24f063a0b2a7ccc3d90dcd3e5e18d82c89f2b0c641654f938d6a182437085309f23090c12083c89f1f0f141e4808104820c6c1654f8d87f60f127b5c43d1ed52d8635c839d07aa0dfa5aecb5d16c218a43178b6296c32d9c3158b6096bb2d7c5ae862d16b500060038001060e0a0c197874f1f171ed43b14f8987a20f227c3c0bd018216a2198c30906620fcc3b1876f8f6a1dba7c2c009000a0004261846902a21e147c1c7b10e613e061e7836106fd3dfe06380cd006d091612182450d613df626b84ac9ef71a3418b8f7989be03527bbc4d11eeb07d42d447a18f6a1e827b9c0bb019208ca36cc6b30d861b627b8c0cf04653dbe07983549edb1ed43c94f6b810613542524f698b861b9a2dec5bd0dcd3d9e35c82730c213d960418437099a12927b1c4930ab90b3618e82cc9ec3091c1644f5f892618fa7aec4930ac53d6e3118f4889eb13d427e80d49eb3045c0cf4f57974a14f45b94f558d7e1b427a9c50f0a2200da7a8c6d11e9f1a4c1b84f4d86521a127a5c35f07ca0eca7a4c24706320a327a3c32905b9) (ReplayFast.packedGroup 6 0x10343a74439887610e4358505d80a20bd404f5059a1123f2c7cb47539dd235ac071904d0ea63afc02880ed02be397c82c81a70139416601e80ff03c6422438287071fc63f140a7812b20af0d641b8504d81c60c1401f82d504724126159875d208f40548445045835a41027fbc0dd008a0b6c7fb4fb99f7240ea820c0ff1f9d40be0b28ee8a027079c7e9475b80b61d6a3a7c3050e9d3fde03a8ff69fcf01d47f34fbf80be3efa7f5c05f1fd5400e06d9002a02301ec839500d860e41ba37ac0610de93f3e1868fcea01703942764ffd898a415a7fdc30920b13f6e2648ffa9f7b03fc8244fa980ea41127d2c1dd21551ede033909a8f6b077483647b383ba4172235c4c308d51ec603a90768f5f0c2c805406f80b601ba0c0c07703010a0602f8280812701d404942b380f20aca0c1c0770305061e03b8186811f01d4047449b80f6126a234c06108d111be030846e88db0184236418580ee0612142c05f0509054602e815082a701740a9414f80ba053a24cc07b0931024603a8090812b01d404a47ad89d212da15bc079056d127603d849c856b01e415a46f98f661be23cec7b30f391d2e3d9874a8e531ecc39447a78f6a41a2379c7b50de51e2e3da878a8eeb1dd43d747a58eea1e9a3ccc7750f311df63ba877c8f3f1e943d6474d8f4a1d323bcc7b10f3d1d1e3d887468def1edc37b47498f6e1de2381c7b70e91005e38180168dff1bfc00b46fd8dfa005a37cc6f9002d1bde37b80168de71bcc00b406981c2016c03443f1875e079418683f09f37017c8424f97820601747ed4f958b123ea238dc1db0e353e2e1e78fa49f0302047cd4f7781023e527b0c0811f2d129604184a4814701f4051409f80fa027a305c6b50c150e0e35c8382870b1ae41c24f5b80ca3d6a253c083094d12ae04184aa851b019414642d181020b42164c08105910b2e04082ca9eb302047b042cf81020b3a299c6b70a65055e0318156813b01f404e409b80fa026a050c07d0141182635a86088c231ad4308460d8d6a1832307c6b50c1d14e635b85388a6b1adc29a45318d6e14c229bc6b70a6d0e0635c8380870f1ae41c3437f8d720dfa7a4c07f1eb1067e03f819e833b01fc0ce41a380fe068a3b8c6b91f011d860328f48816f0c8c812407180e202dc77a8f210ee23adc74c8f0d1b261cd4725815b1e5d1d3e7c582b28e6b039c0ed823b00ee0c1c02f80ff035200f480987050f6a1bcc39a874f002e1d8438d477182be3cba3b0c1831ffa3ef42ed850907621d66360869a816f01c405b876106121dc43ac8e891bba3a2c73d807505ae08ec806475983ca3ddc02f87591aee382475780e3007610240d58069a08e01a27bbc07706123b6c6b58ea91c060ebc07181ab00760b5c7bb4771839e056418480790ee238bc7448d471bba08ec16b82b30e131d743d9870920751dc603c8159061207941d7877104760adc3ae87b302be4102807cd2b035a349a3b8c0791c06390c16b80ff035a0ad481e8180816f01c405b87619d223b84780807703ca0ebc187823b056e1d843d2873d1e32057c758871b02b6391a38dc07701fe06a40c040b780e202dc7458edb1aee07940e78eaf08121c6c722815b1e0d1d6e2d9907e8e37038c0d490472025073e0af8f06816f01c40e7871b0eb2351c73d80b71c5e056c7494759847601e418481e5075e404415b875b0f6e1dc43ac815b205e3aca3acc3af03ca0c248178e388e370c246b58e891d52038c0f283af08124134721815b1dd102de20481df01c608ec02f8079061201f480987050e121ed43d9871b0eb21d143b380b70566084c106905905a60b5427381a71d06403c74d5011861201e411d83af056e1d743d9870900be03fc7e781a91aa6038c808504d83521cdc10641cf80f20c2403881cf0476057c0ac90410f661d7415b83af1d2541063848d8b1c9240ee0719012839f01c40af8ee8839b073c37281cc8507017c3ae82830eb54036159875b0f6e1d94804c30901ce10241964fcf80f207941d790b303011d0e2d88ef88e6f01e43a387430f621edc3af873720f13dde81d82b48e5f01dc1d7830f04760adc3ae87b30e5e3bee0f2805f071e4102143c5c11eed01c61438ef51e423a646c98e6f01c6017c038872d8206078c38287b50e5a41b239dc07d05a6027a38ec07721690a1e143871d1dc23b6c6b58e891cbe0c2403c83af03ca040c39d8181034e3f3c75484091df61d6c3db877107e53bee071805b00f20c2415b9009000e03c477b80691df61c2433e87b30ece41627e7c1a700b60c240768fcf201301e403e82b7056a08e4169900d1d7d3f3e7e7875c8e77038c02d83af00f20c2439c873b0f661ec4384875f20fa0ada38ec30f0e3a39ac1c78e551cce34d4730807703ca0ebc11d82b70eba1d6c3d987b70e121dc48048e59205f10241f9500981c605948098e288e3b0c3c38e8d471d22395407181e91f991c76187805f00ee42e40f2830f20ce3c02143d02f050e39ac38e8ee11db635ac7448e03061201e41d780e300760b5c15a87610f4a1c5c04781ab035a3aa43a9c1651c851c761c7904d1ca90a1e8179009205e01dc0f282871dc23b6c6b58e5f1c060c241d7805b05ae0ad43ae87b30e5e4102143c1e500ee017c18790b71b063c047338e0f075e08ec08180d900760adc3ae875b0f661edc37c87530e3a)) (q (ReplayFast.packedGroup 6 0x113c73381fd02b6391c01e80e103b601dc185907f2112101c38282f3017e437a227c10300ee113c0208f23210e0c2c02f8fd90f4e401425f84c30c261c24792444f861608ec02f90890e0a3f643d386f3200a12fc2618427089d0bd678081651c8e00f417a4cc19f061bf217ac41705ea3caa227c61321750bd607681f3061601f403787051fb2437c80280cb21350bce072830b00be422438290df0f4e032c227409b80e2026c76d8e8b1aee017c18380e305ea39140ad8e6103c6040c6d08f131d723b0c027828320ee33041794eb9a1ae417a6d0c15b1cc23a2c0f180771b423a863d3908685eb3a2c1f180ff007a0bd475781a920761c1438390af1f8a3a7638d812b1ca30d6c1d942f585ea3c4c0788e8b01c601dc183805f00fa07cc0af8e6103c640ec38287a7097e0c8c06a80670dde3c442658f1485eb038c7458077060e017c17a8eaf03b640ec38287a71b4313143778f1485eb038c7458077060e017c03e80ed05ea057c73081e31f710bd66d084c300ce3c42179c2f505e61b9a141c0f10396027204dc09b01e23ca403883e321860a0c6a390c91c5e1cee02790da8507026c07890c31e520a0c39d804f01e2436a39dd0b700a203c439d8eb88137026c79480711ca2351c74d872d1d41394604d80ed1d3a035c794830500e20a0c0ed8e5102b605a4868872d01ae02f405f8f4520ea1d6a868d07d1ce141e683c87049ca339448685075880e415683090df0e093946728872d81ae02f405f83050cfa4184382872d0e193a7617d8e7a81373ca411d807107c6430c07390e91a8e3a6c8648e2f009e056c0b48e551d3a07742d9907520c20b4c385809b0e8e4152874d0c31e520a0c86d804f00a242da86dc73b01ce436a868c7351c99430e794823b060a0bec6a38e7b209a05940af8e831c5e395475c8051007a40ec07e82d30e0a1c1c04d901d1f8a069c86150c984760c1481d87051fb2407414082b7218b0d7c1da50b7a09a43140d48e3e9ca31cd47284f298ea63a22227c4c5089e0804794509b8c2e42dc7924da1898a113c1008f14889f12fc84d428385f6039c0ed87530476017c182807900e20a0c86480bf017a03c46cf81691b4216cc22787230f4e413c3a082b720de084a864c0710ea60bec14181db02b634d4081804f0e7608ec18282b30eba406e7f681508507076c11d8305050603c46958d9f035203fc868901a8507039c11d805f060a01e469581a901fe0a0c6af805121ca4322873c58f02a241440c150e583b61d7c8038fdf0e8e412c0c1820f097e155c2c785ab1b4608042d44e4f897e39342628e4f0402426a80dc0bd017e039c0ed805f060a01e42028407041a1d0422787a68e5b1dac80d90de8e571cac37e47178c9617942f9827a8e1310d423a42fb8ea608ec03c807107c60bec07187090e5a1c5a871c1651c2d4386844803b1c2d437e11d901d21bb0adc824c3ad08091cb638482fb01c61d4c11d83050e5a059470b82d70076412286dc23b20eb0c1486a472d8e120bec3a9872d02be3ae416b8dbb1b9a03fc81d81e321ad3ae611d830505661d7480a8ed28e5b08ec1828e171c920b5c81d907505651c2638482fb1d723acc071815b0e5a396286cd06121af1c147f18150a1ab0acc869d0850eb943461d6903d830240f415b50cf875a060275cc70905f64134751805101c61d4c11d805f060a01e40388e3901fe40ec01e87050e0e40747e282b3056e0b4c3a581a702f2026c3d380f11d72131475dc6ef1d751c2617d87530e1201c2866c24504f5431e7e48f9a8e131c2402890c72197070c076809ca18f431c3848051209a03b411d83051c9203fc81d803d0e0a1c1c80e8fc505660adc169809b034e1d2a863c417218d432639d82b2a18f07cc11d83051da61c1480e82b7075a3b5619184049da7038c8304709a09a3b2c82680ed01c608ec02f830500f205940af90c50e1238fc72d81a705a603fc81d803d03c6026c38286f30f4e00840298fd9097e3b4c80284290c2611d476a50c584760c1438482d51c7e03fc81d803d0e0a1c1c80e8fc521870adc3a5d02102551c26071823b060a41cc15987091c7d0bee17d80dd0e96349a860c4cf08e91d3e66f86e685f71d4c11d807900e20f8c3a582fb0e2f37bc16b874e85f708ec1828d2705ae0acc3ae904f1fda1c5c17d81591a6a42fe0f1810302a10bee693900f05f634aa85cc4fb0d1942de19190b589ba035217dc043011d0bde17d86e305ed1d2e3a58d5302ca362a3a5c74b1aa53fce1828ff305650a0e11d830505aa1ebc14182b28e971d4c6c58d2b01da1d2c16982d51abe014404f444f898a113a3a5c0ff04760c14159875d1fda057c69a872983c60542227c6ef1b450a0e11d83050eba1d2c394904f00be01e40248283089d42ce076809ea1573e6c3988f96a1370c8c06a444f80921bfc130812d0bb6113c2ff506f875a101c20247538ea63aa46b5906f1dd1421680a9060a0ff076c0d4803d00d141be073906f1c86056c83e8e5e8e5b1cb4830507da10e040c83ccfe30f6941de078809ea0e708e401f9048a0df016c07381db060a01e40d480ff007a422438287070e1642bc3d38fc50e8e060c096820f0a0e41b62c7855ca0d3194417e5067808a08e481cc08f20720aca3a9c7531c06037416b902f1c8606b4021808f0e2a40548448d6a8e9f) (q (ReplayFast.packedGroup 6 0x1bcc3a38183041e142481c4467861608ec1d790d3056d10ce07f81ad0de6060c048812d0bb6119c284844b08651d0e8228e4889c70c2c11d87431cde0ebc7dc82b7034e1d7480a905f2112396c01d84e28e870c2c3a18fcd071e3cbc0818eb91d370a5476844e3a06e3732082c1cb00e204142718d4689e713143458e9a89c70c2c11d84e3017a03bc0798d271aa606ac0ed84f31a6a362c0ad87111a560eb407f903c89e7076c18a830b0476040c81e83ad09e5397e18a84f389e6362a271c30b0476138c6d1cd351b161d7e0ad87111a560eb415b875f1fbe1c6c0af8d5289c7362c18584e31a4e368c6a981ab1e4a0a546af4da387e2059480744e3882a040c0f18315061608ec03c805f09c6354c72f903d075a439415982d306aa10141008da3202613143458d9e9cbf10542718d53034e06a479e8d2a89c7078c18a81f307e2069c27181f300fa0c5425f80d50032027239bc5e50c111c460fe831509e7105420244e3861608ec03c805f0e46413c86e43f183e6106418a830b0476078c08182b5a09240f2082c1cb061608ec03c805f00e2041407780f301ee351c6c98d531a4e0fc46cf83af03561cdc81e82b71e4e083c00290070e22412c2718090820b351c0e5830b047601e402f82b509e60fc472f8d931aa60ebc7e78737056e0414107875f200e3f7c825906d0309397e0d58d5289e708ec2798d93208a414c72f44f3810a0c2c11d8d93201e0ebc15b875d1fda3bec0ac8d34856b072c185823b00f2017c03884f3056a0fc46c98d271aa60ebc829807d0e6e0adc69a820f0ebe401c0318fdf2096061425f858f1b4607fc18b80d49d1316ac2d44e5f9a6a056469544f383960c2c11d84f3056b0ad40e5830b047601e402f8d931a4e0ebc0f2807d056e1d748038fed20963bec25f8d351c87018c852474383ca078c73744f39b26354c1d781a9056e34ac3ae8fed1df634d40ad8d8a87e307940ed8eb6856b0c5c03841cb80e23a2476d8d6b0396380c01d80d9056a0c541f887431d52076c72184f31d6203dc77b90891f521c1438582a3215e1d1c0c08185041e041472f4eb183b6036401d90890e0a1c1c38590af0e261d1c047820f05a60a8c1aa8181030a1a2c0828ef71cbf16c42ae4e43882a3ba23a1c0711d123b6c6b581cb1c060fc406c803b0e8613cc05890890e0a1c1c8578713011e0a8c0c0810302b2397a279c0711db6072c2798e028e873a246b583f101b200ec72180ff09e602c43a1908889e73a242798d6a9963174c30147438e0a1c1c857871303020a8c04744f387e203647928ebf052a3ba21f8c1ab035a3aa48178e42856b35ac0e58e0301b23b6c7448ef51f723a2476d8d6b0396380c06c803b00e20ad484442fb8aae061a15ac1ab1d5203cc0d68e43034e3bd40f283af061a036402d80770e0a1c3c80e876f0f4e1e6415a82d3011a0c5c17d83550cf60fc43458ef68837170411943f1898a13cc77c85ab03ea08ca17dc40708360fc40ac8e6a839701c4077807d1ad63a2476d8cb11d623aa40708f791f723bd417d803f007a3afc721903720ba072c0e4c1c90dcd0bee07081db21121c143858fe30e8e083c17d8e5f02061ed217dc06303fa02dc17d87431ded40e602d906d0f4d3ee67938705211200140038fce9e4f0ebc18690af203a3c9c00882b69ef303bc0d381a91c863cf6027809c9d633ac47744f2381de0144176809e9d633c8c6b580711d62070c721803d1e7a3d16382806e9e7b3a2407f841b1db642bc7938ef5062a07cc0af8e5f080a078c8674f27875e07940c04f23834e3ba4758c0711d1235ac81b8ebf007e057c72f81e302063a7686b806e9d231d7480a806e9c8f0f7c32a82fe87f30fe406a4753862a080484c474b84020bea39dc5eb0c95026e214846880e3026c0388f188e6b041c0ab40b783fa018c05b4071813601c4783444f807606ac03442fb86463de2179c5e50c9501c604d8e9305e608ec183807105ae026c17d81ab1d3a362a038c09b1d26026c70b82fb05e6026c038844f1b151cb62d99061202e083a227c44f01e23cec3968f3c889f1cec39a8e488137026c3a98ee11d223c0470780771e463ac40ed80db1b0600ec3a58e4702b6113c7334f2585b2419a791cf011d22383c6c1874b02ca391a74ec03b01b240e23a5c1ad01fe00ec06c823b061642243828707203a3f1415982b705b21d2a3a9c09b00e20bcc183875301ce3a747458ddd04760b5c7914e9d9e4e3c94704803b0356076c07383e300d242243828707215e3f1474e8e4502b6398408187b31e96060274ec0ff1d393c96183823b1e8a00ec7924f458e6a36ec0ad80e720fa3732795d07921113c9e7938d769e5312d40484f279e523c9c6938d350086056c6954f2984760c1c02f810300ee039c69382d7035643941594f2784760c1c6938f2581ce06ac16b90388ea70bcc183809b0ea63a2c6ee823b05ae0374791c2b30eba40546a38da1807642223a9c09b05f638247578d7701ba1d4c0af8e608ea700ec84482f58e0a3f8c85f42f39d121d4c76d409b80e2026c7708e911e02360c17a8eb105e63c9c07081db061608ec1f18da121121c147ec901d1f36401415b835f0d820e6403b844f8206113a6d0c0f1061608ec01c809f05a64352227c30b0476017c84487051fb21e9c37990bd20090bce07081db00fa) (ReplayFast.packedGroup 6 0x106e07a841a9a8f10bc3944d3583ea03d484b4d2b8082349e071908899db0374259804701251d7e2c381d68e9f0104394c46f0e3b4234844471b862e1a2c26986788e2301fc2d0859d01aa00940cf461f8ade3d2230cc5510b99170e08a8361033913ce20481df00d1138e0f4838f029d119e08481ef03720672220c0df008e12d404942f38c9e0bca21fc5570b510fc623a82ef8c32187c35841cf8b121b9a0e5c441087e1ac2082c3dd06fd029603c830d075e407a038c0710396041406b80a9014a35dc07080e501b23abc7898e0905de3a2c0e78ec3052a3c1a0e7ce45007a01f411b81cf062a07cc3db8f111e2e0fbe30b806f07633f2484f41cf846e3c340e381cf1cc1071e1c78efb0e620a02052c105014e02a406b81cb00e20ec407080d9014a39ec6ee81c71c5e0bbe02781c30139071e01e82ef062a10640f981c685df3a640e28e5502be3a4a0e2c38f01fa3e6c398814e814b04141d880d901c202a40e58071014a37bc8718dbb038a387c0f98419062a00f40e3d0df1e89071611d83af056e1d747f68efb08ce057c27140a5820a0ec407080a70152072c03880a5038e0ad4759815b052a39647518103007e071215ac04f2195071e0528105076203840e5823b0152071c75b83af056e1d747f68efb1cb2056c75941c784763f9416982b30eba40647cd815902ca04ae7358f2e814b04141d881cb00e2029407080a7015204ac71c8eb3007a03fc0e2c315082a01bc74e87051cb207f486f412b81ca02a40958e491e760c540f980a9083203fc11d80a7038a069c15a41c583e6106406b82330b860bbc050412b88320c540f990df0e0a0a54095803d00dd04ae71f803f00dd029608283b101c2072c11d80a9014a3adc71c83af007a13ca052c105076202a40e58071014a392401e87111e5d02960af80a901ca0fbc09580ff007a1c4411d80a50152017c0e2802100a63cfc03787051fb21bcc80284290c2643047a041c599da035c1f8871b038e0714373471b81ae0272388c23b075e13ce74882b68257392c0958e2887df08ec7a183af056e1d747f68efb1ce2057c79d43b19a8e04140e5807107620fbc6c5815b1a6a05946a980e91b3e040c18a84150476029c27943f185e2027a1f7c23b01520fbc8078d2701b6354c1f88da287df34ac6c580a9014e02941f78d5301d2367c07f823b062a10543af8d3509e7406c05480d70eba0acc169844f8d160d521f7cd8b1e46357c02481f301fe057c69a823b00be42ac72f8395071a0eb415b871d0eba406437c90050bb6142434d42ef85e20bbc3a743b18762072c08280a91b16056c1f743b1839608ec1d88d93208234aa1f7c23b1b2634d41d78efb206a0ada1d8cd8b076234ac0d48d528763057c6c98d3502570e3c855410580e204141d883ef02563c1a219c5070ab904ae745812b1c8a056c730810303c60a5475c8ec2825700f484487071f8a1c148578e8b01fe0a54761843302560dbc2278e6102be1c4475783ad0e35113e01e90890e0a42bc07f83e303c60ecc0c04433807a42243828fe301fe13cc3948e6087df0414783810503960ec40388e8b1e1a0fbc704803b21121c1c7e2871303ca017c03b830f0e0a1e9c7ec907b1cc20a547618237213e10cc22743ef9e1a0fbc74544f382be3abc0d4844f82b639121f7c0ef00fa0c3c0f2907b1cc2018c03b805f052a3b0c78b8237007e417c38287071fb21e9c381909f097e185c788831701aa07c40ff8eaf1e2a1314789868b08ee3c3c2fe826105a60d54203806920fe069c7db8e44876335dc082c1cb00e204141d883ef1d620fbc74980ef062a0c2c20a82951d06417c227870503b2437a227c315061601e402f907320be0b4c38283550f4e437c27982011d3d0fbe22781e703b63aec1f78e4f089e076418a830b083237321f7ce4f089e0fbc0ed81d9062a0c2c82f870521be10647594e4f889e076418a830b082a4152227ce4f1cb6113a3a1c4c50f4d113e3a183e3064a385c759840b089d396e7278743062a0c2c20c81f31b9b437c38290e08e8708ec18590d3056e0eb418a84150e2239bc14a823b0616434c1598dcd00f2017c75f87050e161e9c86f874704023a8c3a18e5b1db63b5a6e6c03f05b237346f781031e553afe82f9089007637e2737c415062a07cc2024e4f9d7e0c2c83087050476407415982d31c9e3acc7928e6f1c913c960778ef69df3018c0fe80d49c9f4184382830b0476407415982d3056e0eb402f80790f4e3f8c077807d062a10543888355080a032477b8e4f01fe39bc0a88e589def013c04f4edb841e040c8734e4f8d16393a75fc315061610640f9905487df3c8c76543b1820a0ec403881cb07de3ac66ee830b0476434c15982d91d060a5474943ef9d323ac40ef8e7b07de1c1482f90891d0600f481b81c31c5d0fbe185823b1fb240747cd83ef056d3ac674c8eb11cf63a4c185823b1d7e3b6c382870b1fb240743a38f9b20d60ada76dd05f052a3a0a75fc0ef0616069c81b8e8320e60b4c0504eb19d263a64185907b02be3952754c03b096a3a6e844904301211d0e6fc81ab1d45138e3a18e1688cf37348228e28886742bc21943b180e2072c08284e308ce3cbc233814d1d360c2c11d905f0e0a3f6480e8f9b200a0adc36083b1073139be185823b00f2017c07f803d03524224382870b215e)))) (q (q (ReplayFast.packedGroup 6 0x1f404083b711aa38140d5822f1d5901c63f98dd1074e44043e58071112a22cc0418081120a0bcc47f807d005e006c046914480e31fcc6e883a72202156c3e5807d00fe01c4447808d1bae05ec71a88ac80e31fcc6e883a72202156c3e5807d00fe01c444f808d1bae38d488d40718fe637441d391010ab61f2c35f808301020bcc038864d02f22284788889882f300bc00d808301020bcc23283a700fa01fc0468dd702f638d40bc4dcb845e107a0bcc08d01060204179910500fa01cc03f88f911e211447038dcb097a388c6ed82a30206130427581791fa101c6041808100fe192c355857b0cba01c22adc3a70fe637448808083010244342bf855b05563a4c3e6913f0f893a4e1af82ab21f20edc1f190b12261156e3f98dd1074e4404886857f0dc20d7c35f855b00e2197444f911b1d25156e04180810f8e1f343ea850721f901c61af807d00fe01c444f911b228101c635f80c5010601f4040802d00fe0bcc32585d10bd60a340389149011a1a6c6eb855b115a23e4478862f229711442ff5149911e1a6c2838892a1fb43f4325510d874e1f3c44a808d1166020c03e802f0036020403f8e051bae0aac88682f311fe451623284511c2944068968849228a44028a3c2ab227f124c783512788a21482885c6530dcd374603e807f1ba2442c89383d9227d449e6e887caa217442c89385ab2201449e88591030f8d44061af807d00fe0f6411081d3039a160c08d813b06e64402885c5ab00fa01fc3e083d9228a442c41f822103a607342c1811b224d45161ec807d00fe44fe2c4822103a53746422913f11560d7c8928dd1228a0ed26e8d1251ba245160bd88d09ba30f8c89291050fe616ac06380c5018601f4016807f0b521bc4363828d1ba2023444851438baa18f2858d0b1011a0c9416f5141811a375a89fc53d1eaa211248ec65d0cda247274ac57f1c693a4e041807d00fe375c74984b109f63a5289ec5450a6144ee35f86cea27309bc17b513787ae01f40408349223944d61ac8372a25b0f6403e807f2259376612d9020891b12342478fd49ba337146e8838f1bb14436427911b0d7e16042bf910d0da144ce16c82d51c1944c63e2817b112544be2ea86009c6b020c03f859d0af138ae0408e2b225e06ac0d68e34a25f38ac03e80811b5e06a46f2511ba2361f52896c5870452074a895c53d1d75440640f881522022072894c4930c75449e2918507108d4496041807f0b02447a891c11b06e544862ea82ab0926190288fc50d0af538de1ed8e36a1ff0f5c03e808121fd447632a82fc9ce70aac1db4e2b80fa020403f8dd31ce606bc7154d47898e351a88cc35f2231446e0bd88f6a1ff0d0417e4e3784d60bfa716ce371c5939de35f83989c6f43fc71b81ad1bd538b67168e76a23305ec1da51178076422482187b0a22b14f4291511386be0dca888c8950a7a223a887c8ad0a7a23ba886c8c10a7a2412885c83f0a7a2122884c07d00fe161c11181d2a20f0f9420651058056030c0ab51038a7a3d526efc1af0352377a880c53d0a0e148a716ce2d035e376287fc1a9035636d26f9c1ad1be543f62e8869aa1f7014c04f50f985560eca127c24d049e1ac287bc6b1049e0f22391c079060a1c8a87ad07707be0272879c0f70a0543c603d84c90f4d43be18781ed200143b606e80e71a2d43ae09f83868b2f16b42cb50e981e6439e0f980d4a1cb03cc871c1f501a9438612082c8a1bf07cc18a841908094376283855ea1b718bc30250d78baa180a86ac7610531434e84d80d500fe0f22868c3290815432e38e8468a19303d40768dbca187130c38e846ca17b0b5415850bb807612c404850b78c460a3237dc6fb09dd42ae2838f62a14b410c047509b81020c6c06a50978b060752393c51f0e4e422283fc0fd0206369a393c727025941f604f86550a0541e637b87069fa301747e8505183c606048288150a0eb0c1411c82d505653fd67fa832ea0e707dc0878156a0db07e41df831b080941ae1df8f60a0cf023425e505581de027a3a9c7530849414e25785b48aa7154c36c47538ea6173a824c5d30d3541162e98600a0830ea436c503d82760e0281dc26b06fd40e60a1839f070140de2c286e6a06b1614298502f8212067280fc6ab0c11406e2868530a0271934373500f81e2140a7f2c07500f23f3e12d82e09f9b1a5c3014fb98ca61a327dbc5810a1a14ca7bcc36107913d1628685369e8701d403c8e6e9e83064c0ea4f3f84e60e0a795c53d0da13c9e139829e9e4b117c29c4f1781e6171c0fa8f7a9e2b13ec2e74f1385823e22788c62f0d9d3c3e114841e9e1b160c76d4efb889214c276dc1930aed3b5e1ab83729d7f0d3c2124ebb8a461a443684eb98d1e17fa759c5e90bce00da758c50d0ae93a8e353857486970ce41a54e9f87a21b9a74ec66b0cd2035411385010b953a6633580d4844f089c10c80d49d23151c2e34e8b8a761b421c2c14907093a0e29d8e71827a14ca737c32905bd39ae09381b49cc301ec03c863e9cbf05a40e84e5b85820f0a72cc35b076d15262a486d49cab09041654e4f80f601d471c4e4b80f601e46f74e49873a0e1a722c6bb0da138fe1a0841c9c7313a425c4e2f8dda0f12714c209036537be2ea86409bbb141c2b14dcd80be1e1c7ff8fc32002003484f4da380fa03b406a4d5f80a602721fac3af07e9) (ReplayFast.packedGroup 6 0x1fa425484a711fa008405147e9910a393c04f47e58fd219343f2864f122a2064328880704b63d0a7f2c05104f53d0e03a807905c2201a76dc4a9094e143421b85369cc312a4253803508863b6c1674e4f803e008416580d3094d248e26c84a692230b2c12082988ac71a542b148fd8dc61b8447ac193117f15dc35783c8910b02fc06082cb006a129a3f4c7e5103201d403c8e6112461fa43298fcf1221200e12087f48ffb0c7406a47f98bb219023fac31d05951fa6491865510051f9637088190fd222143f2807500f6398472787f909721384117909c8fcb39842c687e900ee01ec03a87e50ca223f472784bb0ac21fe4224845111ea154481a88be8fcb1f94730858d0fd201dc03d80751e861ff472784bb0ac21fe422484510fea478c3f747e59cc21f92442cfe510311f9644286510c9e1f927f2ce610fd21b8403d80751c9e12e43fc84e110ff15442e347e580ea01e43f28fcf10fd3b0635483c2920708bc2e447fd91fa1ff4327880291fb195c32889108ff301d403c89030ca2193c3fc8fcf11f9392e08d8376913b08a47604897832646fa3f4c07b00f21fa4327863f11391fa644b8fe50fd21944725889ca3c7151481a51598d8a456236bc6c50dad40d62869034a3c30f3c1e1471f8e3e000c00790caa3bf0f141e583d11f0147762f2864f0c15476e07186f4a3b33f2c84451d786c20f3c1e251d58e6a05d28e9c0f10141474616a9008a39f136418e86490cf11bd639486f4a39b01540a54b018c5e18b458051cb8c5e18b45ef4e7f88a2435a6f9c45120cd37866f08df31cfd47262c28532a38f0f241728f8ea38b2e3c2288b629f5300ec7d45145822e45128e1c73102a5470611b830f050146fe2868576a37b07ec81751bb8bde00da8dcc42b095e12627bbc2471eed46de1d28faca36b08fc14651b385820be28d8c22107b2107a8d7c0770206078c7ea51ad8d7a1b3a8d5c8a9235314f446951a786b21a6a8d2c751213d468e2b8819e8e470ac48278722a343032c05d83a706a937860d781a91bc1467e1d588e8a33b07ac0a8519b865210428ccc2950c15465e0f48ff8a32706bc8c9519580f208ec37b519381b602428c8c043035a04b28c7c38f0f65463616d8092a3170aac7a55189841216ea8c3c23b1f7d461612d8376a00b0c2c802518380ca0a628c0c06522c145fe1eb8300a2fb1a4c1b9517b8bc6182a445c7db0412222a801c077200545e601d8fe0a2ef003c2375153846e454a8b8c0cd005245c28bac42f09313f4e0f18fd2a2e7141c2904d37a2e6345c0d68d36a2e706bc0d48d14a2e319342535079a0f24222394c015000e1ca28b7c3590f7145b63298608a2d70104844916988aa1d2438351678cae1b9a3a7c4290e9d4596832832ea2c71a2c14e5161864a0a628afc3fb079a10828aec4930971456e361915987563eb28abc06700ca45562f1862680d71c2c3c2806aa2a70c1c7df46f58dea427a8a8c6ab0d5e09428a7c3d1078945362769149a08e1e5a3bdc77b0f1d451e21b84a4a28b15bc0d251418ab2061a89fc4450d6144c62b88f6a8a5b015c232852d090d446e0898156a21b07a40a75101a1821ac287ec3df03a61d7c08481a4a18313643228445094d42c635f8abaa153089c7604f1b811a06da784c6c30da93bf61e686e69def121486084889d9717542ff4ec18b0e172a756c62f1d27180434786ce9d1b07cc84d4e818d2a14743014e538dc61b840e98ef703a138d62f186089c47174c2ff4e058bb218ea6fac45b08c600da6e8c3a102e1371600e90a8923b014c051473b8106020439d48ef8a0a1a6a447c7d100e1212603e80810cae09dc17f47d180fa02041a0826b05ed154e1358386891f01f403f8221039901c60388860891b18b436743b188be12120bec3b12111022e1d3829c810f3c2c70d82d71e3501c61d380870aa6021c8968071074e202c3ee807d00fe229c0468e950fa223ea043c071074e020c0408fb31016123c89288fb114e021c8a38926810f01c47d983a7091e229c89288fb10161eec041807d00e6006c040802d00fe0bcc48c88490fba0f642c481d5029220bc13d825b1d0237d47658ec102fa05fc045808705460a9c2464849914e01f403f808d0fa305ec6eb47b98d82176434d455b905e049c3ee448f80e23ecc4058845091e031c05c85030cba249c453835f0ab60aac1d3868b05c202343ee83d9083a0f8c1d9455b80e2156c32e89268ab701c440583a7055601f4040868b0ab60b6c702455b81023bf2247c3a700e221147d9880b121a0d7c247892b069e0e9c34686e30c9a10741db8926891f229c4678083005e006c04084e9091e249c179891908ca114479c448f85563c221dbc3e321f10ed6041807f0b0615e2092c6c31f59047e27485b480e30e9c88287f31ba2440403887c110920ed408f8e95108d047e41f87b900fa01cc040807f02f6377441c808d091e374c6e281b503660a9c092811f19823e921dad125108e05ec03e807f1bae023441c40718fe6374488283a7220201c42ad835f00fa01fc3e8817b076e375c72982d705b20ed47468e81071e0a3c74247d19ba201c489288ef045e0e9c882854702e5156e89287cd0d7e0e9c04180810f8a1b3c2ad87d105e6451c3ea455b8c5e4484315891d0fa905e6117842480e31fcc6e883a722021f2c03882ab06be)) (q (ReplayFast.packedGroup 6 0x20c73586630caa122c6f791df054223d44974e6b8ca6195437186e1125a29c60c981d51cd6046c9268eba935f1b8436d87e50cc6194c32a848b14e226ba735c6e1255e3a72538ca7114764a145374a7194e24a149484a71927a23f41508a70935f4a3c4d54885a2e2195437180831d821364335888501a91f9636191f30cd2129c86084430aee0ef435841b7834e0ce432988070fca195437186e1091639ac09389af036e461494b49af824e4a646f782a1117e3b040bb83fb036226bc10291fb226a26dc27d8618a2a70fec7604e6b8cc6194c94941b7811a049c932848b1cd605dc25c81b70aee22fc0ed80e908860a847bb8e4f094e1fe416f82e1029612fc8a98daca5671a641ba52b188a24792957c199080615dc35386f0935f049c89a89aea55b0d4434652ab8a7a2982953c411254e0b8a954c3e31f5d4a9e0d78376a54b0d3c20e52a384121042950c3170d194a7e8cc8faca53b094c30545738ae61ac2944cacf250e27e2931cf55126d48de12d9206a12748dc1ba4b4186ee0dcc34c86930a4a17f43674a45840a10424eecf55142525861a8909286730ce49468961148a2d044ee8aab250e2e125a0c48b1f822d02916c25b06e12d06331848b1c0a2e0a4ecc6631f822d044ec8b83154e02343609288948b4a344b0848b148a3f045204a9b8d8240a24b0c339245a198c54d9263253a2584498898f13121144658c25b19614a76245922d0cc63f047028986a52b261c4a785d90d820d648d386d124ff146c1b95263a45a122c4a08fc1127948b62c188f50cd2398254dc339252a49fc093848b245a2a6c89a9031137948ee093923b1d7615fc29d9262a4ff0ce494a848b24fd4a6e89a8a9e8a9f1b0c2a786d4a53344d44dc5297a26a2a5a93fc127226a49fc8c28ab4a52b122c4d3848b0cc64a4e7e08e0514d14a4651a91df14654a3e4d191df13494a3691a8922a51701440515289897612e427084490da214ec23f528784b6415a942c4511bde12ec16c8e7e91eb160c1e988f4a50705dc0468e6aa27f110c89f528184a645ea93fcfc1137149f60bb8e2894d7096c73f4a37811a0b824d3c9a714d628dc818c4511eff023425d41b3934e28dc04681b28ad3014404e433987a2020c7bf8569067249f433484a700520d2c06a903105f949f605e80d1094e008404e9254a4f70d649335279868a0be293bc32505f148ee91d8ebaa4eb1af43685273a26a2b3a19cc0bf01a60ce425382fd00420272938d0310139495e1a29256a4df1144936c12723c949a61a282f905fa1a3413680f1013915a62b482bd09b2129c014803324d149ae1f1840aa4d3020c6fa86090c22111413c8036a4cf094c1b852658a2a066c2bb525b891637ba54dd135153548b689a8ad2a43f1aa47c65101899a129a2b4c2a11efe0f4424585690cc6440490f8def245a490e5c991df171548b66f7922d132e4854570522d8cc6496c6f78ebb23be48b290fc66322022eac90f87f91705487e3fc8987242a2b42880d24314e349946f791df14e115a635986c323e6487c1dd85692201499653587f914d147968f28524a4b714ec92d857f24c713ec2e3526188a2149a92fc1271d75497621e84d5094d496e29e8ba31bde2e7a7bfc3d10b06064c2bb88bf0a2a110c15e84a71efe496604c813903a9495e13782f8a40b10dc9024ec19d821bc292ac34505f9429e04185310a6610dc8534bd5a3be2f52929c6b71d3d494608d9032a487490c53b524f80620692926c53d173d492e1ac8374a49308142065247864a1042922c3450601490e6f78a6ea483085406a523f82f6396291ec1272065158e2b18640a46b111491a523b8a7a2e8a91ccf5512a948de34c8522a46b10dc30451f787f647da919c62f0da548c68be86cea45f174c8d3522d824e263a915c209036d48a62e986290bfd489e2838524a44b0d048fe52238ba61d661ac8758a44308242db521f8d661b9a90ec69d0dcd486e29e8526a3ab47540b95219824e44aa90bcf55129d48560939134a427049c29152118d2e0dca907c999024e2e52906c1ef01a9482e1298376a413049c1b95207824e0dda902c26f0c1d480e1378610a40309bc30551ff8d2a19028fec26f060147ee10481b0a3f3091c18c82d0a3ef1bc436391cea3eb0d041eb902ca3e71b0c37851f18212052a8f7c209167547b60938526a3d707bc11951e9868a1a328f3cbf7071e2fba8f2c69906e5478e29e8a56a35346a436851e18d3a1bc28a6c0e5229943f62c390fc8e5b039439640a583ca02923adc0e50eb5477e31591ac80d7039403550ef80be43ba8dcc0e1041d165e2628596a187039486143f5861a0fd2388c1fb0e2107160f481c4838f0c3c0e351b38d5a477a8cac6512365464607f9190a31b01148c6514180be465283ec1e722813ca6078907c81bf037c79450e9862a43a2828c10320a13aa606f8ea89ffb03a47fe4ffb81ce3fea7edc0611fb544f62c2913c912f160444b5193898246e28a2c1fb234540f61ee903ca1eb010c8c950ed81c643b281cc3d5207141163149044a16f0c8485b503581e243d220dc1f508353e9602e8fa48f6303643d84f8d879a3e327c0c36123c13d660fd914490930f6c424461f83f6187a141c04f05053d0e3238f8090330c647ac48078caa19343f488070182028404f88fd004212aa403c6550c9a) (q (ReplayFast.packedGroup 6 0x38d437086f103a2075433a86770806368a3f7c91f25b11bf637e8b628fd70d5c1ac85e11df62a7a3bbc4490a0e4a5c0d383ad16b2242c48489f9177a112c7b1817703ce17840c0835706e24b5c39c472b8bbe141c8b9844915c20d6482b8b110ba2178c34d86c117cd177e94b8b748a1314245cb85df0a7a3d5455846fd8bc63ab2379c24123ed177e94b8b688a1314242ef853d0a0e0f4c7aa91730892148c08d812102521bcc37e8177259617841ab8eac8dfb14f42838f5d0da23d444a989828de7112429e83d30bee26c4379817725962c447a846f3906a20dc29e8ddd085611543bb86f304aa3d422f0c3d32591177e5d18b4922fa27942838f5d00ee069c1d6905115660d6434d837106e60e6c2f0825900be177a320c58d0de1142e329917a8a134a5c0d386fd25be2dc424983ad25ca1fbc3f589b306b21afc82b837300924b9c34a85090a16190409682390e554b9e82b804906b2469c2f085dea5cb124c9728aa106b20dc412991ff089218342e8863aa5cb3d5455052e38ca61842970c3a702e94b7e94b8b3c8dfb4a5c0d385f7075a22c445789d716fa2cfc2498aa506b21afc1b9837104b209542ef86950a12142c32086f305b21ddc22b84ba8bbf3d8c34d8f5d03ce177c07f86fca5bb3d5450552db874e46c296cc6f904aa415a96bc2550df147fe24984b7097616b416c91ff0ab91bf60c08fdf0df94b269658f8f1d3a183c00f86e121652ef65ac92c9177a3d745ed50b383a242cc0ea45638926158a96ac6d10d221482969c493096d4b4613a8610a59f1afc35e8aa8a59b0d6435f8396a5971ab42f48e9ca5932ef42838b80a58f4a4c1e152c58a7a4afa961cf5510814b0604284bc9f2b162409e8f9521f6075295fd2bb0da14af62ec863ca5771afc50652b9883e0a5421052b783e6074295ac3c5078e02049495299a5320dca953c07f01020f1a94cc35915794a5e22f9040a52b124c3d6529386ce0da401b529180fe01f40ea528f843e05ba946c6970c79494e3688a8b8d7e2a2a8d6c3c7010246b2921d21f22e148ee1fd841ea42304f42c483d303aa3a747ca801f013d47de18882caa35b0fec7cf831d078d45f635f8ab29e870f0c7a186b09f8f04b47e3820ea2e30fec378510b8d6a442a8a9c437094d06ce2c481b2a083162409e854b0a713f3611284209d23141434c8e909df705dc7ae4eada4ce1832748d1230a6d2f5619492a696af0dcc208811b040a0742597c32925452c46129860c959718b48d64a2b89d2273604684b893130ca434149838d7a1afc56c495384a625262f1860c928313a48c44931879a47dc8a941b38a7606ca47ac25b1d59221612d90da8e0306e40cf41b7a50e2b2a0ccc199129106ce09e8538833306dc2c081990a1a3a442bb4199836e06640d9854d208106ce0db86b70b0206644b5850d0aee05dc44b87010916272c4428a2b1282298c10481b2910b1604286857702ee260c44289891262096c82b8952910b23d42c0850d165e22144e6825b06ea1a5c301854d1df523d68fd8885823615347db4199836e23d42c0850d0aee066444248f5836e225c38085810d6e272c47a896b8caa3a7a47ac5810a1a15dc0bb88f516ca265c59c8b5717b523d6331896b162223d44c44b118b0214342bb81771622046c3348eda96af24dc5014b11a3f606d4588808d1399260e5ab89831f9a27d24b5cbd5179d1f96501928715c11c064b58701036e1adc2c087e4a14f096c86b4e6184b63982818cac5250e27c274ec3c9078a0c6c16547018e022522735c6ad078539861ba8e9d0c051c060db850d0b0215dc0cc8701110b1adc77e83fb11091c064e58700961f17a4133860a944745f436849cb8ca64a32134c5e904d2182a380c70109163f024cec4490a9614c2380c1b7112e398428685810aee1c044fe8b33131a05dc7488b5f17a624de0468e288e0306dc44b8e61126e26744b987010a76288a380d1df1ea2198c380499d9cc2122c0db850d0b0215dc0bb8e91133a3f045878fcd139526760db848b1f822672511d25d0b0214342988437094e1334243499d8a1a16042bb8177091626745aa8fcd13e5267628685810aee05dc8fd811b09b23b6a49bc1b7112e267449e89370cc624fa49bca9b126d267673081b70a1a16042bb817709163a44818899d1c523f04735499d94463f344ce4e919d22129c01a80290042151c8534e91899a3a42818c9a114623f3604684bb036a3a76224811b0a6d39ae519808d1345398632a81b70b02494a5c2c54b0a6529c689a8f55023614ec29949d980b2015429b49af8ca648d24d3c6a90c4d263e2838b9c92d719a425441b7836e25224b4cfcd06e1257e26684a892931364254492f84b63d4247ec1ad0975201e29e8ac68ff3484431d43398a76121a0dbc48b06721b6c37086550ca649740db86630fca23f440387f912d225ac4a58a9b12dd201e9218b848ff327647e08b88836f0ce432986550dc21b6c24586630fca23f40db87f9100e26244cb88f5a3be263a403d23b16ca2f8c8188a028ff3269c4a041b78672195447e86e10db61f940db89af0ff2194c2458807131a4a144b148078cc6201c8b88083091623d4942892e91fb1b8447e84d91cc124be4af8a9b129123d633186530dc61b8453892948ff3198c32a848b11ea24d450088fd05421fe247ac80722e2) (ReplayFast.packedGroup 6 0x14ca98fcecd1c360b64785531d87a64bc298dc1fb03993b1e03f808107913b0e6fc8ec705ae3b0a98cc6530c15493e92782c8a617020c98548bf84020f120c8c191117d4c5e02c860881bf011c06f531584820b3a989c36107014c4615582dca61f07e40d2530d85563962985c437006d4c2607e815094ef29dc4d5444388861292983d02115ed0b8615582e0a60b26f45ce418d831a15da09bd2f3026e0f4c0c7811902c20742981c03d21114bf632992fd059d4c061ad90f894ef28841558a76a5ff182c356837ea5fb192c33082c8826b04d401b52fb86c60d9401b52f980a641da97bc1ff02e548162c69204a5eb05241c34189831204bc10a81cca5e716247a98037026e14ca978c5870dcd07560eb81d5042a0692977c13b070d4bb61b586b08e3f018438f524182160434358421f843e4902902c5830ae948062f286512401029611d80a4a1fb089c06a809721f922fe28a857687f30f7c16083f90326160c45f86ef078d0fe616085e50ca2192c26c920509490fde1fb83f8a5d7144c25352e9803200a4033846509094b9e26d8486a5cb41cc0b752df8c5618bc5395289832615ea942c2230b9d14062e385cf0b42089a27cc4f90a02434a908c4fb090d47de2838b9aa35b0e7475f512fa25e1b3285ad2cb06fd3b6e07090889d0742c43684e618aa23c525f3ca0504b629e2531c551091127de1e9840303160f124fac5d5234d27ae1509142937b141c5ba47e58c52447a0dbc401063a0f0a0d9c5890a6506060db81b303022eaa284c449090906de28487e5030206cc0db83610d5e16245278a71156914264de81b7030206cc28487e50b122e6455a92c506b214ec1b9811b0a66484496f8b4a937b06cc0c08be7149d14263f2850d1db506de0c09285036706cc4f583610a12298c0db89f48a1327ac35787e50b123a0c28487e50baa06cc4f583570d5e46b44f2450993d60d840d990b513ed06ce4f586af0fca162474189eb03661424730835706e2096c4de4e618a1206cc8ad8a030fca16244f586af25c914260d989eb06c2456c2848a7683671f942c4928913ee17544f583570d5e06cc9748e6123ee14ec97341b393d60d844cf87e5251227dc4f58361149606cc95f52d98a763d52944c9eb0fca1abc76dc1931e1a16942c1857b027a3b6a929c4931f8146b62c48e6093ef456c4f789f70fca16242ea89eb06ae1abc7304edb8b123b6a4fbc9eb06c24b624f5c9eb13ca46b4929836d13d645f436792870c5618bc564866313ed46ee2f691baa4a7456c4f59289235947fe12d8600a35b27ac4c18a4c97cf0f4c3f2814907420e024f5cbe723fe27ac9438ab897cf46b429d91ff17ce1f942c4925325cf16241e99041027a3e5429989d125bf05dc2828f5ca4a714ec12d837721ae046c96f49bd9eaa26f28d6d1ff24a646b28ffc983133e294c9738be713064bac0d9c5d50366112451791ff0c054bae9738983147b456c51e52e7a35a260c95f4a3da3c628f24eac53d13a92f9e97387e517ce4ba64f1928715614b9e3f2898317ce292a972c25b06ee0dc408d86971bba14da96fc4490a7146b68ad898325b246b496ed05715794b668ad8a5697cf064c1e983c50d6e143444b86ed17cd4b5e35f8ab0a59709941388036a53b0e9c75f47e58fca060494e8b9ea5931afc55a529da53a06043f28b6d0a7a4b167aa8ab4a2c30e5c205827d22c14a763f28181250b456c5d747198e3213b293fc53d1ea245cc2fe86d2a25f1a3c300511fa25e1a0416a91428e470c1439147e58fca447c4f292871565447e4d887e5149942d67aa8a0e8fcb42d43f2853d223e494e7a8825b23ef3d544da511f936242d496287e59362456c52b87e522b626c452b911f235b096c4f7511fa2b642d473f9057153d43de2288a3aa16b26c451e90b504b6275285ad057154127de4fb8acd250e2992828c25b20893bee0bb81d09d5b0da474e4e5f89264a12727c4e90b753776224860297cf43dc74e4bbd89be47ca5b4c15b02be07425b1c4d70b512d5e03390b4962316240c9911e94470e8c0924a15839611d20c0c18113630d844c1c3a12079247e26b84a8921709cc3064837a16620d602981d48fdf0a4431347eb892638123f4c3290d011dde231860c8303456c0c0472b82d6397a2efc35724cd164694e8f4683034a5c0c0872b0bbe164451d8a4914ce29e427491e30eed164694b81810e56177c3f58a3d0a7a16443f492dc8fd729342efc18103260f4c37e85de8fd313a43bb46fd87f646b22efc5df16520f4c0c081930e56177c2c18bb913de1bf455e47778326160c1e985bb0b6a08142c681d3117e1fa42bc472b8b060f4c88545e189ae129a2efc1810b064a5c1e9910b0e56178429e85df0a7a494a2f0c1930b060f4c2f08f5715422c5437e89d48e570f4c0c085832216064c94b917d0da23d5c5908ab313ca1bf61ac832916ad17862ef8f551511177e0c9858307a6288c08d90b303a2007c1028e9d081a1abc1f1857b1c9e0f1a0c0c18114ae06045269297258a28f22c8cf55142d14267aa8a14830314240c0444ba4fe1ee20c0cb9d0bbe141c0c08bb7174e2d442498f630b5a12dc28f92988303177c28391730a46046c09081290e561ddc4f7850708921fac1e981a7075a2af43dc86fd1eba112c7b1817700ee16342c885e103021aa439c87ef22ae))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec08d86b50d661adc35c866514ae2dd44768baf11d2049c4bd93d5042a308c5dc86291766376c10f8473269a121a6edc6b30d72295c1458317053249ec55e4c238d664f5447488ed110a19ac10f488589ee137424346658236501429e851f0a761b7435a86df0d6e1994a03816f20e607449f985c9280207fc0ab801d1b8a02746008c8318de376c6118fa91f7a25e44428972a80f1ad4a02853d0d72501c317924d149e088c0938972a80f2e9452a8223024e25e2332d4050a7a14eca0386dd0d6a1adc36d866509f6088c116821d273a171c24393431ef610d4333c01b08c9199635a8b9f11aa234c9f9862b042a2e843338664a80f14f429d811b0dba3c549f993d5a5ca4f52a02c6b50d6e2db4317862b16e6198c5b74f178dba1b6c27d90b91e2e3c52950c4ff0d19423e36e86df211d199e333934c8ccb1b6c9508665043d500e0788486a8031b749ffc4fd27fb08b42e753fb8d661adc9fa53f98dba1a8406393f7a67616a29facf5717714fce35b86b912e229340938b6aa6871adc35c88a90f92049c40b524383ea07bc9214bbd87f62ef48f983cd268648ea93bc3e51e96102c1509276a7e31adc1ef81cea7df0aac7a353ed87f610729f5c25b1d254fa615e8f88a7cf013c051517f84de195c8bf53e584de195c305534189be4d0245fc1fb117d08462d88210a7c7016c07183050e414f8620483091fed4f7e37086e303a54196832905ea7bb18bc4c353db8d6e160437353998a8e14e27e3c0fd03ba3f1a3bdc57f0b0e067a24dc58927311156215849b0ef611529e9c05120ed15ce2b983c8a6a7195c9a94e758ca20b041e383c30d5a04548a2864a9baf4f4c73a8dd6a7b3162429b53d781020c749a653d58dbe1b740e853d3835e375a9e8c30f050945a632482ca9cf3010421584b322d238f606c90889c6719e46f6c4df0de137a618e82d098cb4cfc3784c158c5e3b2a609cc1518ca06bc6094c15835a06a460a4ddb9bb606b40d48dec9bb7376c0d78e7890bb2174093880c9b7f36fc71981ab1c79375e6f481a91bad39d60d68e74a79f2464405825b105d1da610887470ed14f3601d808ea797040c0c153c987b2074a9e3c24f05914f1626b8571228d36362ac8d8c9b3b36742ac8d9aa787135c8a353c183ba01a2832d06506594efe30b86f4a77b10bc263846ea77713348a953b5840a16149da53b98ed63fea9dbc059006e11749d253b58a8e173a397cdb51b4a369c6d6872f1b5d4ece5e68b830a7a2f827dfc4d5087a11d26e6cdcd08de003c00a8fbea73710dc2f051a580ba017c1cd5141a282469271fc3d71c7d33061cd939b00ba33029d8cfed26114ebe2bf859d0aed1e0e1e683f71f021e0c20e53ad81c6459484453ab864246d29d4c059214609ea9d3c22107b24a72277c4c109dd4e9602c827a88770e8421d53a3a5f600dc09883809ecf3d4c7b353a184e6178c1bf939f8dc6182a897c62f225d4e7627d8a629ecf050c2a585348877194c1398b0f1ece182c1c1843b00ae04c401b44458d5615dc2bd84450bc14e6e1cb839b03d205429cccf530a614e5e1508e50a72b128c2ba5393879a0f1c21081ef269940b61a7902ca723188c242538f84b240829b2c5d526ca18029c6c05926154e2e15082d91d85476e18391daa7130b1415c81809fdf07bc03f80f51fdd12660f7819c812b10bc263806100f6078c392904b0f22401c3898499056205ec04a476d81d60cbc27787990ed94e1e01e80ff035203840c1933521114e160f59308a707130c04d538181020c6406a537f898e4df62178468a6f703fc0ed81829d3712cc74d53798b5e07848dc4727807a1c9a209c4130dcd4dde27485b8a37f16048df53758c8216da9b8c3e708153e960708fa5007a47627b9c7851e1b3e0c0a848a58d8622947868f7326e214ec031881702de4dce08d913510813c369b888e90d4e14ec73891aa9c5f1aa435381931e1a0f4c71753719c8a1b0c474536f84a60a629b6c3d3078939c62c48e70a6d7192425348a5914a3914363936b11b52e162c4813d17094dae033853b2356121422f91df11ad3cc62a58fb6914b456c4524e6d8a06121a452c3a726d6214c49488d3019a02ec0328063114a140c2748eeb1cda0e3c3758f30a6d701941a7829ca6d30e9c0b953618a964d829b3c35f07ca0e5a9b2d14304a60a8417c5363813a0c0272dc3d11cb54d8622f901aa6bf117c71a522587ae48921fac1e507e94bbe1ee92eea35b0f548d652898b064a229aec657240546561e89194a31b03748c641918b060642134c65704d14c4e1e79312a037160480d535b83ba4c22035c06b1f061ed4009800521954d6603b8fd2a6af4c740c0535588160b5c7094337868e0cdc06a533d8afe4cf29a9c26f22f540ee1ed903aa6a318245878df4a69f055c1b28380a69b03d4812534b863a06dc9a4c3c7022a067a9a3c54723914d16194840e9d3319a474c5343883a4d0618b90e4a67f0ffc1fe80d49207151c481533d8b3a172a91dc3cd24754cee03f80830af54ce61f2840aa66f179c22e8608a66b3f5c3835333839a41cc0b646218c421ac2998c3d904521d7a997c169053904de9498136a65b143428881a4a657162409e9290826f16247a98137006d4ca60f781a4a64f07cc0e653258bd24c62991c037031e4ad2990c13d0446151c2e481cd1eb2) (ReplayFast.packedGroup 6 0x25616b82d91ab1022603e808110aa20bc495880b065235bc68f82d920ad01ce0229403010601f4039808100fe36048ad87bb10aa249c4468d8d134e44144388d4507ca350c6b98d231b2635f469982ad05560abc06e84c7085e078c08180950e423f542498fdf0112060a4d3d40300fa020403f83c71ab6269c371880b22f60a446b88d2105ae35ea6c6c045111a21540628081005a01fc490828d1b1621c469c83cb078e20bc35686e324f6182a6c5cd4507ca185c6b44d85810201fc4328d3907963b5c40f4d45810201fc6ba94271a89360603e80810e7601c432b83d705f935e62f186c70c4d35b6356939e9ad7415c4174d6180fa020489c4781874e1e026a0c3fb068201c269dc0c5018601c420249a7810201fc1e591b3134d34be6d585fd1b6d01160228d811a5e185c8ad89209a5f00ac06180c5005a0a3469d81571a5d34ee062802d051a01fc69d81e30206020c6b58f7326fd34f60d5820e8f031cec71f80708e77020403f8d3e808b184c6c0808100fe19b439d86631a7a456c4938781008a38fc69f8070808b24641b680448f0319b4493891906da198c30983a7008b22346a08d5b10e20184041807d00e6020403f8855220a0f946918d931a8634cc6b984c7085e040c157846f0f021bdc023804521ad356e040807f07a20f1a6a0c88d1256031405c801b005a0d54405827b279e0ca46ac4d3f879a0f1a69ed15b00fe249c41791d7111e184c446807f23ae21c4030808300fa01cc0408855220a0f946918d931a8634cc6b984c7085e040c15582af08de202c3c0826b0dee01146ad473b8e76020c6c5807f1a82049437786631a7a363447d4d39810201fc1e78f788e770eac39d4d299fb6422c83e4d1590122494155886c8e7719b46c08919124e175431d866d124e1bbc3318d3d11f6184c03e84c7085e11bc3c087870e263f0c39d9005092634542ac8d291ada0a441498d61231a361268ac07d00fe34ec68a8291052634e48c68d3e9a7b020c03f8d910af11cee041808100fe34f46bc873b0ab250926abcd1d1aae0b6c6b7473b8cc624ac06380b901061b8439d89271b2223ec6cb8585121a140c45384e90926367a6cbc8cf1232020c017801b114e119422884931b31364606380b9005e006c2bf91250a0611942414d81810601fc6cd8d451b2e456c48c8d810dc21b9439d941f124e1bbc6ce88fb224a506c4674d8180fe35140408d751806031405c941d0dde198c6c8941f12560ebc37188711dfa3a7c446835510160ca46c05427875e3642a0ec07f1a8a020ca0e54258af223eaa0fc07f1a8a02046ba8023005e006c6c892b5075e21c2a0dc8a72842507a6cbd41b22b601f469280831b362464314892b0cba249ca108d97284712cc4535421805e006c45384650926449447d541f88a2365aa0ec5791b3a23eaa0dc921075636221b5c03500660daaa0cc26b25dd505e1e89417057a4b1aa0bc03703364ad2a01c08101060bca9fdc2c107a246549f9c2ff01de02729eac3db04d60be21aec35d023a0dca87bd0f714914d0e36d868ca35713642ba5191a5be29a43168a6ca05703940718cd09d971a5c1b84ddba11a4dfa60ac0eb06592dae11485c892ef08dc332c307213d0ce619c86648cdf42340374665823614ec0b78665191a19bc0d4907318e91c7e24294031abd19be3328c0d007a01bc38587470cca3234606811b0a7605bc35b93d520e6376c4b28c750a7a076c8dc466788ee33e22ebc6b50d661ae4537812713190cf6146829686730cf435983390cca1ad435c93fb0cce19bc28f853d23c6239c4758baf024204a430285ff04ae175c37b870700de3032337c6650d661adc5ba913b1541199e35a86b30d6e2dac5d38b9f0a3e30548ef8ba30cda2e8219cc53b0e3e170419c84888a7f039481543398cce088c2d586650672303401e806f0e161de429f844901a61c24337897686731c7c2e083389bb71acc35c8dda8e3f199c18182230a76500433286dd0b8e3b2c23b8d5f181a34046168d110996036438f81e703d631d48398c629d971994765851f19f13b2e2d586650a7e1de43858cf9181a012c03746678a76088c10e86672322170424446678a76088c10e8667232125de33286b5235625cc7658976a3571ad435c8127149e3b2c5295191a6861b7435b86b90b8e13d440d87cb024e22aa333d401043a199c2e084869e2b12c48a646678dba019c23b84350b8e136c33380d4867b14ec36e86db067a42e427d8f15273a171c243843500ce199c9a04ddb94ae1acc35b8b75024e25ea442c985024e2e0219ec6651bb614ec08d86dd0dbe2214606803d00de1c143838fe31f8a4fcc19e9417235601fc03e92910ab631d461681ad232214f43e751ab8d661adc06a91ab11d1505e0ec81f12612318a19ec33d063a0c841918cc519720a7467981c502be318a9f9c665181a00f4037870d0ed614ec4428ddb0cf6046c0b78c8d00c644149f980d5067a335c7fd832319e54fce3328c8d0a76046c0b781ff27aa34442d793f2a82b1ad435986b728272e245ca94118c522e3aa07c22125c150360a68170a817094c81054098c5a18bc9d954058d6a1adca0294078c5a18bc5c154058d6a1adc956cb870c562e326edc6db09fe4ab22adc11b0dba1b7c35986b70d724a442ad88ce8ccf1ad435b86669847264c31489988ccb)) (q (ReplayFast.packedGroup 6 0x415c94392cd07d64d9c12b82b09a33356402248e59a324a7242ec81b224a011442e9135107d21765a088d88f8b01143e287d591ca18bc46c47c591ca500c06380c50cf2449403e807f039a1f143e587d510ba347443a8127226a20ca68ec3a7018600ac47bc15702d92176406880f07f61f1a3eac07d00fe07342f187c50f96031405c840727ca0d543ea87df10220ca40468de71a3e37547de8db08fab1fcc022862d224a26248cd90d109c208241f187c710ba23dc43286e121391f1e041808100fe0f1c1e586e50d5e15ea3e2c5e32806449403e807f039a020c0408d8d0faa1efc3e3835b27ca1ef43e282ab21f239640f28373025204840c18739215e40543a0806f1a9635dc68e80db096226241064d8d8bc638ac6c6835b1c56500c89293e51b220aac90488c09b23449490487f09b1b500c41393e505561f7a6c5c45f129121ae4048d1510d622826c4c045119218bc45b4d759aea196c4434d81904a209c8908810904b0114a01865b104618ac41248579a72215c6c094031092221c15587e69b0334e442b8d7b1aea360432d82ab110d36068d687e69af701f404086551c6d35e6155886a9aeb0114440862b1105227e42c82ab113d21ae041807d010201fc0468e091ba6124c0bd886a9ae737846df4901808a2414a01865b11fe18ac48046998ca60dcc34c835906ee094c30884490a4a20fa6b8c45f203e44f26b7c6e108be031c05c802f0a0638d423a847e91ef0dcc1ad837710d24a0447b4d6b808a23e431788f091330114450862f1131358e2c285451e49358632b92249abb01f40408e469ab7006c0168d409ab3208c31586631049355e02288810c5e222247bc04510ce18bc43648ad915a23dc73f88929aab082473d4d41868a09ea022c04511d9223e355864a808b0114063802f22b211d23e8c1271b750a9e2c68f628547020c040807f1d5e0ebc73d428f80fa020403f8dcf075e3792022c28f02560114511888c825734e44474045851e0a8c51183a110aa0314061828f1a72101c2028045005a0a34882808305360a74095825304e609ac19289191016174c17194230c050a8e147804514462482022c28f1446011414788551a7221c4309836d018a030c041807d01020a8c16987d107b609ac424888d080a0bfc48c83e50ca2249c6a082a7055e450a6a0c919010601f470f8df7284217f470e42a781b200ec71e87070e06097c7678d471da10a8e882885510e2016c06280b9010601f4040807f00e2202c69d888d07ca198c495835506523a3c77f8f1f1c1a3c8473182a70546131c21780d9007646ba699c5d90f030aac31e42a984a60bda147d15b010201fc147888d055224ac3c08d410fba0f4c1e3910907c643444058faf00fa020417b82531a6535063c0915b051e2234154892b105e215403e80811a8235542058329101649ec17b4d55905e0d640628023010600bc00d808100fe0f8c95a8d5b07961b8c35486ad0c9638cc1b9812720ae233c9af93ce9a83223406280b9064a0d549358d5a8f03456c147888d055224ac42a80c5018621c420283e51a823ebc1f2882f00fe35543c08e8e9aab01f404083291aaa202a6a0c04522b60a3c446885510e20f9406280c3080a0aa4495882f018e02e403e87dd1a82355c194867d10163ea471083df2212140a6abc07d01023bfc82b8e0d22663ea26a0c88d07ca3eba154d15b105e0a3c4468d57055221c442a834510163d2c155892728064a1c48c4781905e05ec47d9125242a233a154c04522b6355c1a2880b051e2234041807d0102350437283d30fba356432e89270f023a5445388fb011a124c70b8e091c4a0a4c14a82a50552380c6fc803f07dd35661a2880b018a020c03e8081005a01fc1f183cb0d5e198c32e933b12420a3449388fb114e02342498e250c2e380a6abd15b105e2154062802d0cc60a343dd4d55a8160bda6a2c07d010244726a0d15b01020a3c03f83c70cba0f8c446878109f615442434781921a06047d387dc851f0314016807f0f020e9c68c828f08320a741468d41226e196c37e80709a830e9c3c0915b051e106414f8253045e346469983fb00e134ce06380b900fa02046b082fd0ca2246449388a70a0639fc4678d258a96121a147c28f1a330f5c1e68070851f269c212408990c60aac47b4073a42208ca022c04500e602242f193e51a32349406280b906aa142c1478d789a4b0fec39d4d198bc634649f280709a33178c9f280c50172198c1aa408980e60114a0180c500fa0204016828d011234946a08d3b1a660a546a28d191aae355416c87e10fc6362c3f34d559aba185c6aa4d579aea185c6b14d459a760204434884d1106246c40082ab07ca35ca6a0c0450172031404480731a4a0d54329808100fe35046c683cb0d521ab494f4d41a2b601cc6928d391a660a541f18855124220bc44686c106b24582699c0c5005a0a3409289211ace185c6c44d2580e6269e6a08780811301140399403018e03141a2867880e701140398089134e34e4062802d051a0a64129915b1ad6215268ccd250c2e346a4d3c0c5018601f4202917f1a751eee1ac82ada4ce0a62044c073008a02246bc8d611a760fec44687e7024a0a441564089808a01cc06280c3080e178c36386630c4e35842028d390112049414887f3055b01f40408d57012b025468c82d51a3d) (q (ReplayFast.packedGroup 6 0x11404482ad004618ac170880113a2196c929880485c3022415680230b7618ec37e8083003600b413d80c3017201f401582e1104a204441387bf011a124c25d85fd1bf10b862a5840704b60dc41bb86970236180c224939d05c11bf62dd801b00fe162409e90b307a61fcc4308089055a008c6ec8d808c7734e402282ad004618ac31d866310d118ee1d08d39008a101c2dd8023055a022406280c301061974202863b0baa1bf43f086bf06be0f9486290a11e5d1bf689082ab106118ee03e8805109e0f949aa8f4a8b7718ec2dd82ad0caa01f404086fd24a90a8e0a482a28dfb0ab489b86550112030c05c808300fe0f6c1ef83d1104a1efc4068827068a05ec85c8811103e08cc2498d548c770ab489b8023011235d492988728b77011415680230c5601f404083451a8a0bdc1e882530cc640844344023855a01f404085bb1046008c1a28d4505ee0f44129902110cd008e156865d003600b42dd827b104618ec4408045055a0224011802f010201fc489884b0d7e0d648b083e307ca198c433890f256a0f2c3dc86e50d5e141c53888b68c7716ec156801b005a44dc1d3834f04f60a7a2ddc12b1a72219c1568d7b0ffe0e8406280c300fa0204440884b080a0f949aa8f04855b011415687d4891f01140938b40881f17ec34d42e184662392156c089008a031405c808300fa0204a0182e1081e224415688c9124a202428384930b7621ac68a87d71c121bf4415863b05b63c041aa848f225a046c88a89068dfb04ec247881c8c77103c156940305c222440448925092616ec810886c8b772024464808300fa00ac00d8d390f8620ac0a587d7011a1f42156c8912806103c17080c501721f043e586fd06aa0224a018d390f8616ec02287c5092618b431d85e30f9a0ab231dc8bb109a48543e942ad892618ec34b82ac8b771f7c40783290b751f0e1e987c28f9b34e4041807d0f9a1f7c40783291c1e3c64148938a8f9b09f40228023005e006c03f87cd0dc64ad41f192cd106643443f047cd810645ec304829108923c6433e84b68f97103c44887c110c21f1415587f28f8b3d7c04447c3a21206023e0d40311c11bf603f8699879a1bf2207d403008a195c13793e522f6174434c840f114218b444d4699808a2494316891a881f44a404442e1881e0b84a0180890d3221cc3f388870926152c22f904109121f0c27089cc8d33031c06180b90a96117c2448503045e44f488d936885c30b84207c0c70172195c6b8854b08be1f12170c40f027a046c20382e12806022406280b9010601f404083550d3220ac450892510121f5c249808d1c1e382416a83768d330114044862d0d321f7c400837708be254a34cd403065216ec040807f06e60ddc81990d106ae094c1f183cb1b1621a22ddc08300fa209c40887bf09260234707440f8a96358c6b78f2485c3031405c883e85470f742c4929081131a6404481430a9644146e840898d321f046bd8088851f04ec94840898d3234e402280c30172206c2dd82e1064a02243f889d10fce1f8c3de87f704661fec29e82092312103c14784b10545022605c881b008a1a643e085bb05c20c9406180890f9621cc3e187cf011a08cc42b82de8f97197441c87cb011a1f3241ccd3910b2227c418cf4b10711f3632e83a11d2a0b7c69c80c3017208cc06280c300fa01fc20287cd081610446eb83e5041236123e6c84f055620c2044c0450d3234e43e085bb05c20c9444987cd011a197404482de8b770f7409d91091a32211c8878f5485c3206c17087cf0b761fde74a87f68f9f3a5443d45bb85c23a5434c8d3910c61f0432e80891e96211a170c69905c2094c1d0829e85c31f0440d865d008a0b8440287f113a21f9c3de87fb0a7a39fc10485bb0ffe13847dc42e18d321f0440d80c3017208cc32e8d39008a0b843e588750f9e13847dc868d0dc22144041807f0af2163445585b68f9f22ac2dd42e1912a240443287cf011a0b8243ac20910e6215c51b4851915a23c23e0c699018a02e43e0883f1ad5212609583548f83031405c87c1107f2124095835507423c9a40ec88910da2144492918b10111f066c4889902560114041807f1aae3a543e0853d103a160c41f858d0afa1414290845111b120fe91085b509d21f5a40ec08300fe15e42bd858d0a0a16d429084e908a2245a40dc12b0d311f0647f80448d3301f4015801b00fe1a6408d87c110ea052c40e858303a60f4c40d903310c1207634c811b103a482c40e869902360ddc00d802b0d3221d40a5807f0f8201f49ef883f11a123562c38e6091a301146b588f922f618b4479483f90ea207403f87c100fa006c015869902964f7c08d8d5d0fee096c47886b528064d5c41f48758d32046c8928875103920fe81988628d331a643e0c8d1008a449474a88d51156206c89287c124be3d5441f47c19eaa1f0246ace95224a081402283b50b1a22ac2db88d49a3301f403f9096915722ac29e88d491ff241c31788fe90eb44d4423485d84a63d423e2c50309111a6646887c510ba206c03e807f039a21d43e58045224a030c0158699117649d429d88e582ae05ba34cd125024e1a6243ac50b04a601f403f81cd224a1f2c34c812720ae20fa42ec07d00fe07343e5807d00fe44943e280451c56217468c8127024622dc31588e51a6e21d40378705203a3f64802883f0d7e) (ReplayFast.packedGroup 6 0x13746dc842f09be37041858daf060e36c41878db5015e02b418180fb006219c416582d105ca0eb41df8dab1b4e08dc83e87390df200fc68948518016134c42848f98dd6191c358486d83c221b246fc6130c4611ac6dc42fb862e40920e3c38f23864f42005c1c71b7a238400584c51b8223fc689400b9a26071c6de88e111be36b417d80770006002c6d381f703f236946da91d909c50bee47c8da9038e36f447082fb11be36b40ec88ff00da370418783070b62418438587470816084a47cc1c71b7a238417d88df1b5a07640f781f31a26369c6da8077061e01b2470c0e51a250bee68982fb11be36b4187827f1b6a244c47c42fb921e000c17d41c7838e344a142c38f2381071e6e188df1b5a0a140708da903e207bc0f98da51b4e36d41c788e1038e3e0c003870b00dd0a1614288df1b5a07644838db90c2e37341878db5120a244e7e59060921f237c6d688ff121e3702483c9071b7601ec46f8dad11fe3704142890fa0c21c1480a8fe321de24146da490791be36b414284771b6e010417d830b1b5e192492e42fb91be36b402f81d91fc201dc6d381f703f20bea480c24f05a10a1605588ff1b82132c6dc8285210d23fe46f8dad03b207fc1008da50f6b3fe46da42fb901e36d2142cfd9215e3f8c05a88df1b5a23fc3099005213e0a146d7823500220bec6d2838f1b6a07cc3da8da885f7076406880cf03ee07fc6d38dc1099236ec21e864905a212b41d682fa91ff02ac46f8dad03b224046da88ff1b8207fc7fc8da4920308046e088ff89923efc6dd48df91e2237c479c0e31a25237e48081d9019e36cc1488d131b56016c47f88f30e1a37043b589071b6a0c248788dbb11be36940f88da923a240246d782d3048e45a246fc90711e637044808fe311be36a40f7907f2339241e4808fe3120b07640fe81f91b4a41fc0a849018e0a344c47fced311e123860f881ef11c123e60fe81f911c323846d248f3840207d446f8da891e323046d848df9182237a470cf971b4d237e06788d19b6223266898db508120c2407088091b5600fc83282d305aa36bc1238f5b0ec20b2c6dc86130c92351c6dd48c1852636ca45dc0e520b522de31188ad89ba11d244dc0b501520c0c217889b0c2646d46d5803f219522863a58dc0913f07f40ab489b8152351c01f8868913313a410983eb081522560798e4291270c8426e867891230ebc0c348839a2608e412986231b72370c30980d7018200fc8448d470e0a1c1c6dd901d11061c0c6d882d520ea098431c91531a5d22263118db8910703dc6de803f0c26220c8618db8910703dc6de803f1062184c3828fd91106221e3118dac910708e4185909e91031bbc6da487b8dde370243ac30505aa419483782b0908f211c68948738efe3d6c3b08db90c2611b2436c4c51ed921ae06b881490d336cc1488daa90cf004c00a81510e62427a3c3c7850f0e3e0c7e181510022427a431c1df06121e9a42cc079061a4002397c0ab0166130c26084c51b7236ec6e080831f7e4d043978db090af3f241424851860e0c2c6d890831b5d213e05580b3219203cc26184c1098a36c46dc8dbb1b821cbc7df484d87a61d7a425c6171b85211e6d880eb007e4224382877f09b24dfc6dd483fa192344c41cc03f106120ce00882809063039484444f181d619f4278456b863a136432491cf094e12a401a856b05a225ac165482b85aa0cba413c079230d20966d7906d1b4d208e9dd8db6903b1d2c408c0231b8505f6001800d02f91cbe30980670c4636b46e18307004619dc69a8dbd1a2620443978dba902301ec260806c8e5f344c3118dad0c2607d460786ef1b6a20446d2872f071e36dc9e88fc91a55206e7ec9086902b4184689472f886a188c2f091310c721924377872e9023055c88d811105dd203e83d8da4900b20146d9480da112344a404c2911b652016402815f1b5120160ed90731b4d1da6804840903be1da2400c5331ce240ba3ffc655068a4f523fdd1b5053d1fde070820c8b770f442dd47f397f610245ff47f1963e25740938a2c831b160c0c647e78c460c8426e8475006a0a323f1c7e31c9a12cc6de47e3896a12bc6dd44ef81ca452427747e1806a092c98c84648fbf327c19c8c328faf47145f047d583861f3a3e9c05908c91f4606c91168f9f013c0a547cd80a61f1635a86b70f891f2e02b814a8f8b10dc23244ef895e13ba3e1c6b50d6e007c85147c19ab60bfa3dfc1e31e191ef611b81c68dfb33f419c8c408c7705a45fe411982aa04622e6c01308d116ee7c481f90785123e10e85cc855b08742e440c783f6159c0d04089822a0672022d2cb0705008e156802309f6198c063802f0aa211d42434023855a198c46f804500460224a01848f0b7624143f588948b7749d4a0191110a7a1fac460448f855a008c331802f08be152c77b42e1948a05ba011c2ad003600b42dd82e100461f9c1d3834f053e04ac13d4023891e008c12d82e10c76415c419463b803600b42dd848f06da09ec25d82ac891f0b842dd82ad003600b4247827b101e12ee1d3834f053d123e17082ad008a008c315812b0cc6220a170c045055a008c2dd80890c760b8425d87f10fbe123c93f87bd0ff61a5e2c382231cc112ee170863b008a022415680230976209441388151cbe204225dc92f04b60dc434b860308924e7445542e18b76)))) (q (q (ReplayFast.packedGroup 6 0x2946d28077000e36e400480250056002c18b8621029e035407b8dbd09863f4a0a7c0a51b4a078c03b80071b72017400484bf09b21c946dd878926f901b60528da503c601dc0038db900ba00246d888f3030e1c943c4806d09b24df46dd406d9b6223cc0528da503c6002403b805d030e1c943d2806d1b5a053c1c78db50dde37040528da503c600cc2cc85570ab212946dd4187814a36940368dad029e0e3c6da8007056e36e20a7cdb1030e01b46d680071b7202946d280250056002c0a784bf098603548648d130f6636a20a7cdb111e6053a0c3c8f300da36b40528da503c6001c6dc800901f600cc0698323063a36d46d7838f075e07940a78187098e155c6dd867309590c56189828c80db01b401882ef86420a32036c06d063e18840528da503c601dc0038db900ba002440a87050f4e0ade265887a829f02946d2807703c603ec0048fe880db001c6dc80250056002c190806d097e130c06a8dbd219203dc4688da880db0c843108613014a36940f18077000e36e400483931a25001e0a788871a26053c3098007014a36941c7806d1b6a36cc05381dd03c636a46d3841720da05f66d7881b200901b601580a51b4a001c1c78db50012053c30982b71a260bbc0058db302fa36c420a87b71b7a23844138daf20da369c03b806c82fb344c15b814f0c260024479817d00d90bbe18a831b1b6236bc4798826856f344c15b80ab20c10ade00380a51b4a0adc6de84c51b820ee46d6838f11010ade052847b056e213c0b742b78e0a3f6425f814f110e053c3098007014a3694012800b071e40146da909b1b5d053e019814f08e90a0600487611b5e01e482d414f814a369400480fb097e136c26a84cf1b8236ec6de81eb00f623847e84007800e136c6e080a51b4a12fc0f584cf1b7a238407d800909aa36ec03d8fe8800f001c1dc8dac800f344c0a78f830e161ccc7e180090502001c6d880ab056d001e004800721110a066938007800e0a020a7c0a51b4a00cc607814f03c6369c08a811707e1053e0528da501f6053a15bc317014a369400480fb004a00ac00580d501ae03cc6898da903ba053c7f48f8300061c2c844423b918236b20f2c739203208ec057c38f0501029601982ef11fe02941908dad063a36bc11d8009015e212c84f40af814a0c846d6805f021e369c1918db5063a36bc1d7823b062e36c447980af01a601dc00480fb00661d4480c90071fae400415b8187098e18e40f242ef814a0c846d6831d1b5e08ec18b8db111e60c8c6da80d3021e369c08981110012303c30982ef1b720e443ab909e83cb155c2568dba815f029405f810f1b4e009401581e703ca37043a58db4814b00ac012800b085e035406b80a51b6a02bc6d6805f021e369c03b81130222002407d80330062303c37586ef0d6237040f3849d1b76132487885590e421c943b18fdf0f2241f41d685eb05a236bc41386130cf2101433d8407067e0ccc6d845eb8c7217ac487449d8c8a129a217c621100a043c6d380af1b5a12fc03b83f58012017c8009015102902960578dad00be043c6d380770222002407d803107c6079431088b71fbe029425f84dd09be13643928db91b8236ec3c8855920fa10bc1d7861d0939029645b8fdf0c42043c6d383e3015e36b408981110062303c052861305de36e41c883891b5d0e460f2800901f600cc11d83af104e40140c384c70ea2155c6dd9007095a18e415b43898cda186a052c8b71fbe18840878da703ca0f8c0578dad0226044407d80330062220c48380a51b76241430d8f7d1b5e155c44840a58066241c310810f1b4e07940578dad0222044c44188b70ee63f7c1f180fb0062303c052861b1b5e1ba41d783f50d62061c1c883890ba24282052c05f181e18e437486b10c8e0292483c621021e369c03b800903ca02bc6d6805f0066044408988830e4a1e4445b8fdf07c603ec0188dc1120e36ec2ac907d075e36bc30d8639121f127421788fe920f369c253890580be18e432480a5814a36ba441c8831b82132c47fc8ad1b71220e60788ad1b72220c2638dba9107220c32e85e0916f1c2c0878da703ca01dc00480af1b5a017c31087210056009400584bf10d60352441c6790e7f1914312c6e90d611886012802b0016035c47080d509a636f230ec6391b5e186e168914f05950efe30e86250d6102be6078113022200c41a34009860602bc01880090cda0a321dcc033116d02be004830300620a3433a80090606009401580310016035405782d11b5e0c146d883b9110621a21dcc3510cf102be0158303004a0024019801d0062303c94980af068f0a3430d8620815f00cc0158025003a4a4c1d68009060603ec0188515022e12b46d38dbb051a184c3118db9015a34a443d40ada29e3ddc1e5400981520c0c07d8033003a00940158031001636b41878307061636d46d88daf015a344c05783ad25260efc1dc8da700120b2c8e3834b1b561bbc33c803f1b821bac1a38515095a36ec82f933520f90d1e30980a9181e1ac41778db91a8e43046dd40099b5a0c3c6da887b1b5a0c2c6d786491b7618e41878db5015e0efc6d383ad060e36c401580ad1a2600948748da9016a03ec2ac907d0e721cfc80a8791093a002476d40af9b5a0c1c6d8800b00560c0c056830f1b6a009406a830b1b5e00c47b08347080902b66d684d91b76) (ReplayFast.packedGroup 6 0x96c98682ab1f9e06b41ba42fb87ba0e1215bc35924ce47720e7c6510582192a0c3c1ef249e4c4c084870082fb0f4c35b81ce829f13140f687a6816b0c8c87340b3835e4f82052c3d9084101b60368f0305b23b22036c2db05ae3b12007c1f9264d003618b844e801703a43a1400980a64c2a003c00d1b5a23040068dad1a26002c00380b5014a035c6d880f9060a00246d78db90ec2226c3098dbb0e9e1924411400d9b66001c1858daf061e36d405280bb10a236f41838db1068e3694689800b1b5202d405880d7082a00346d5803f20be1c2c38787470f321bbc8368dc11b4e16c47fe905911324532006c007060e0a546d8400b800e02940798db1060a36bc1838dad016a002c4398704801702940798db1000e0c1c6d6883f10d1002600383051b5e0c1c7ad8dac800f029405d800700121cbc8644009800e003c05280f91b5200246dc814f10d2344c0078db1014a035c05f800b20be1c14386901d0ed601b46d791d1001a36d2036c00700123d6c6dc400f800e02cc1a38da5014a035c68980f71b7a13140078dc11b5a1bbc3da400f801236e468984c51b82188c17d4009868e369405284c3099636f486480091b81003611c8874800f001c1a38da5014a035c689805b001a101c03687050e16003c3a38da903ba1fdc3d380770369003e20b8db2801b001c1a38da5001e00340f5887a80db21ac052400d801a0292007c07900ee2092006c0d71a26016c7504007868e369405280d71a2636d40f4806d11e2029406b8d13068e36946da81e900da0d1c6d28db503d2344c02d80a501ae00343d38705001e36dc0be8039007e36ac11f80a5017e02ec05c8d13000e0a343098037261610d46dd90111b7105f61a38da51b6a07a4689805b014a035c0068fe0801f344c020817c801b36d41a38da5000600340078dab02fa1c147ec80af101236b20bec0a501ae2032007c32504a60a640528db502fa36a486480791b5e1d84689800f014a035c82f87050efe237a0becd1300ee369c00183471b4a07a405280d7000e002c20484f320be069c382819d0ede0eb41f940ab8a7a2c52052c17d1b7202941a38da503d236d40f18da700fe019c0f588a0814b0e446d78081015605f46dc8067014a0adc6d683071a2623cc02d800b030e400403d8dbb09aa1ff21c8c0ab014a0adc6d683071a2623cc02d80792002061e6898187014902ae1c88dc1014a0adc6d6830711e6344c1a380ab1b6a05f46dc806710390e4605282b71b5a0c1c4798d13068e02ac6da817d1b72019c00584c5099236f46dd83231fe10d1e003800b02ad05f6003800b068e02cc0ab817c868f344c05288f3056e36b4183834682fb029415b8dad060e344c4798da502fa184c37a84cb1b8222041c793d10eaa3f647c18705221a0014693417d9b4a0e446de80a5056e36b41838d1311e6002c6e1861711ba476c808900d1b763704004817d27ae192401485e08723029415b8dad060e344c47984c3068f212c37a433f8ace067a15bc321056e36f40328dc30016008c81242b780ca02940058dc30046035415b84dd1b720cfc14642b79112184c68980a511e613641a3423b860a20aa052cdb11b8608ec05280230016185c6dc831716ad02961c880a500ce344c6dc80631b4a1bbc6e084cb056e11b2052cd1300ca36b403180a51b6a0c3c05543918046344c0058117062e36f406a88e109ba13646dc83479b7641c43c4870f10290cfe192823f108e36aa17dc8c109b636c423a84351b6e010421e8dbb09de19f46e1418791e64212055cda503d2203a054c5e50c1d02966d2802311e636c44708dbd001602943db8db90156029c05481871b8242640328dad0c2e219c3c3846e830f369401188f31b6223846de800b014a1edc6dc80ab056e061c23680650c2e36b215bc7850f123e0c387919d000a01ba0c3c00b01ae23846de802311e60bec6d8414f9b86008c23b8db71a26016c033800b1b5a21440a78dbb022e36c414e8d2b0e0a3f640c38db5056e36a49eb8daf1f360e3c0af8da4856f23cc003800b03be055c40741878016370c0118067022e36c44798323269a36a443d81e121e1053e6d6843d00ce370c01184771b6e344c00581171b6234ac3828fd924ba19246d790050c2622b208bc0f705f500266898009110202ac059806500db3fe46d640099022002c0048317213100266d48d131b6201b46d686ef1a260024464406da31e2202004c321064636b48c78db4800f303c01980071b7201b46d38115022e002425f84cb098e37046dd85710e7e12b2052c8f3014900260c38dc1001223cc15b80a5862e36c2004c0a51b4a061c6e0800903d22202004c0091b6a0c8c0a7833f07ea36b2004c0071b7202946d2833f1b5a0e3c1a3814f1096002419f8feb1b590d1e1a38079063a36ba1a3c33f1b5a02946d2805d0012400480c831d1f3636ba19fc32100da369c08b81150062303c1a3433389ae15c425242b7804a00ac00580d711c203542688dbc8503184c1464187830e36b40528da503d6001c6dc8009118236c46d988f30522344c6d5803f21121c3c140905b0f12184c8bb4187830e36c40528da503d6002407d83170c423f440a7c06d1b4e00cc018807900f636bc0a78dba83cb19246f4418791e602946d281eb000e36e4004884b1b99053e26c864905a2066c256406d80da)) (q (ReplayFast.packedGroup 6 0x54c45480c90176018c2a58daf02e604f4119415382a60ba42a893731b5d0ba62a88daf0286205a0a9c8a90197049443b80631b86054c41680cb05d21544924817285d321dc09281531b8620b4065806305d204ec924816c85d30494469887702a6370c41680cb11161032065c6b907c6214c1f2886f26261dc41e791d71f02046c09d81770fb6032c8fd88d28197032c064802508da0ba43218e5482a736dc46985170aa236bc503813b0d72018c0b98877019200940a983e30c0e21041f2885f0de21cbc8eb8f810d4e1dec2f5856b0ae9181e1f18877019602ec42083e510be1c448eb415380ce019403186071cd23cb47718d870e3e121c709841b02a63cca303c6b9019603242028771079e019c0148019090e12147b4860708c9370e0318dc3023605c429d92c31b9936de6db8f2a9b9f15446d74dc386da145c0928dc31b9a44ac4698a0780c6281a6e6c12511d1281e50381729b8714ec75d88e89b8305241ee93d90d5e0e02503c223140d36fe22f8736906b015c41a4dbd8a1a3d226ddc6b107824f1a3b7c3cd07f64a9c3b74db98a96212a6dbc6bf108136d637089009b6716948df4db1a67e1cfa3a7c3a70e9d212e0a1839f1b5e04ac4254daf80c605c2425d0390d5e0e7c1ea8daf10952406325831d278d0c6e18d89009097212c9d184591ecd36be1b190389b5b0d7c1ad8a0e93cb162429c49d593aa27923d8c4b10f6136ae6d581ad035638ea6d5c007035237c26d4d1f905f1369e03f920c9b4b1b7c212456d811a001a26bc56d09ae110a6cfc3d10785367632a90b89b3715142c285389b33114425e4d97826614d26c8c6b11b1b14542898036961b2b8c59d83e51619362e2e781f50b8d362637885c9102a171a6c2d1cd0f96183a6c0c4d9039d35ee8448903007a001a6bbc3d1058241a22a9c3db0aa50ef626c936a811307e41de80889aeb0c1c0718001275935be07191651a5535ae1fd8d63879a0f0a6aec12f039928065008a050c5227f26add3410de13566265866e9aaf01e418290009aab1b84942466f81360104337478d92261e349bf427987f60292134c65704f209a46fa42fb8d5e143c28892cb05f5031e7ac91bd018e14ca40ec54b1039352e1ef897a9a8b0d6c8244d3d8a8a12223dac34504de47743da4d3782f62daa3dac3df0dc609bc9018fb904d21ed20d0c1fb034134be283817b21ba148c2d78fb0855302141544d2989b2129268ec26f068a4b8c13491dd1f721ed646887b49a3307cc393427984f2182268ac0330042052a503c019004a345213cceb304f218424a3ca07128e049c53d4d15829605c2689c26304da00da607c0db01252f86070919696d70f9486241c783d2071a5b1ca5f127a08245144b578412441a5a0c1f90e4d0c36187830d1db12c565ee91ef133121ee18381ab10f5240635486a30d5e2402398d0c5076642fc39890048e67044444f424f8d521abc1278de882831ccc2bd41338266050401b49cda54e3e7a444c1db111120762c0881c902b03d440a495383b64e1a497c0410e0102be18780ae924b0f4473a491b87b23f3248bc07927c5244e26391749097152c42548938c46224a006c0f70019243e1d09418920f5014a0a490581864fe2481c03b1c7923fe2a8940091e7133480748f183524dea470c0652701237e2c08eb08b3f06e42cf47378c9e1cda468c0f11abd23261e993229183161c99048b781c6351a450c5a7255d226e32b92568ffb192c26e87fc91331fec14e43938ae20e4a448c0551f55222606d8d3c910f086c21148339fda406441984e291070b5c9e6433f83f2426a0e0c1fb0212070419f4881863a192472a487b81ba3fd404748758a0e45cc829855c90e7152c792486b864e1a022b7c6af0d4e45c42b78f8c90d30f641a6822508491ece32992a086931ecc1a44867891221463848486909f14345c2484b8282118429a4847a2361cd429947538b0e0f643a98390907f1164298482b8a8e39c2413c5871f41209608d8efa9047161c5b5481da0364eec758481b8d6a459a40ac4d301691ebe9b387af1e952046200934a901f1614481480d8d6e40da404c7770ec20f0a0d8c127036109fe03a805b01b245e20a9c0d9007642243828fe30efe01d402d81eb099646747f0801302a609fc23748058ce203523fbc08d05c51ed618082f707a237a23d9c4d307ae4a9475f80f501691e469a0868c8f0f0d6c1ba4777863e0a323b9c5d322951cfe39f86f08edf0fec39f91708eaf13a4342474f84561d3a054c64f01511d561e693ec8ea33b2c300474f869a1092035c4c300d51d0e0ee820e8e7f107c9a0841c8e6706740d181fb0ae91cbe36386f08e4f3b5437844819ed6120438ec4cd09491c069bc90171db51bd607f87268c8b074c02781d08c431c749bf461d80b60c1c7f0461b8172030c1194045874216140a185330d5e143c28880448bd704240cf459f821207bc0cf45998c96159e26c914689df167c0c644d587424bba256c65105820f4417f449d89d219fa236c77b0dcd113e32a826d248910be9a88b0f1d6637d496843498caa0d24346441787aa392220ac5e30eed0fd6077829c87e70f7c0e843af9e6a3c2c1d78e9687e328144fc84e913a50ee604184d721c501b60368e111bf60b54705439383f62d8a1c8c3d91e1d0e162498560868f18a433f430b86b6) (q (ReplayFast.packedGroup 6 0x389632a83df24f138861a08753845202922a6c229225a1d4c41143a38a9a0e8a70fc5a90e4d1e46414879086930e9c1a44e1787c640b270ac5a30559374e1e98dd2808b151c0224e13a1621b3a708d3fd01a9383e2c683e30e5d382e10491890cfa1042701c5d11b2137ee19a834301a937e605f8f709bef3dbc44c4df583160cda6f8c4191ab537966f28df1096212bc70a4df19e6e12d470b4de59c323cec2598f389a7734ec46d4de1834a4f226ebc5a10b4637561fe88a89ba704f42c482230a8e075c2e792f913c9373e1449150842b05d40b8821502ad003e393800f0de137360fc92b6977b034433c48c18b122304415813d0a8e088c4f285cf0b92014c7ac807287530ea45de43b1874e1dba188c3fb0e760d841d8839f16c21d5491d82e504820c4410d822b100a0b2a632c34d18c9187e30f819f06d23d0a410c823104214026e5c3a7072120862d188208a03161c2804da781de028200cc0191b4d36c600c8db09b2300646c84d8d803236323b7c0190edd362600c8d889b2f00646cb48918032224217dc01905f5356e00c8d5a9a2700646894133803204ca134c01904d11ff600c87fc900b00644024bbd80322ef240ac01910290cfe00c833e8ea700643a9473f80321cfa3c8c0190f210d2600c834892c300644b04045803201121dcc0190771370e00c90a89b6f00648dd4daf80323fc2004c0190011368e00c938c822f006408b40b5803202d26c3c019282d34d600c908e98cb006484a4a4580323192503c019276d126e00c849a925300649eb48e980324b1a471c0191e2d0cde00c833691b7006499f48d780323fba21dc01908751e0e00c878291ab00649d148d380323a62466c019268110be00c842e919300649c948c58032232210fc019043d04de00c8136917b006498543f780320fda45cc01925e522d600c92fa89f3006427c48a9803243f2452c0192595222e00c929290ef006495a486f803237d242fc0191d19216e00c90e490a7006484d484b8032434a420c01921d10d2e00c834a905b00646d142278032089a414c0191a691d2e00c874a9043006484c481780323dea06ac01901a913d600c84f4806f006401b481380323d4a3f6c361074240ea280c0190a011f6e2ce93af25d615e23e4c0190d8e19d463247bb9d721b3a398c35f07ca1afc9b3873107311dee04281cc8e2319c422143a387461b62303c451245117c61608e6b039d0146051891d00a202a22aac6af25110ece00c8d8d272a00da1bac3d31e810b8600c859d1d2a36220a9c131026b006485a408b8032099496585f11b21019611991d480c716742e440298ca21b9a013c72f07c64a341d940258032051409a4019805200641d48125003300a40328063004a00641d3829b004e09cc170853b02a600a41d380650536009c139882d04a6022c08d837506b2214a045c08b00520e9c032829b004e09cc031816d1b9e081420c88d3114a4dd2013c1530c0e006401483a700ca0a6c0458341004e1dec13d4153805215540a987110ef7212c974471182a6022c01480650032009c1a083a704f60a6a0a9c55502a600a4031802500320e9c170d3691b5e0884170814a82a700a4032839f02a51a5e13b865725fd15ae1cf83d51b95155629d92c2811700a4032808a87630d846b543a58b161b9a174c6b50c9e1b9a066c6af2391032e0a493d8819316047a240bb84e64772039c1d1206a0732033c3df05f100a605d82530192210406583a1019a00a442080c901760ba406583ab0742094c033854b090a11240399057105901ce82b882921b62082014c01901960e8405d802710820324174827b052a094c0338029004a367432a88a50cc619742fa80cd0d6e152c9f8848500e614bc295896b25d90ba606583a104a60334170c0670761033682b88128177032442080cb00ca018c01280190176033417482e107420a648d086572406117c1d2814b207e3d521d8c54b07610b8617480cd0192210406583ab0aaa231445a88cd0c5e0b822aac0cb07420eac031854b02de046c2aa913b0e21155608d8067090a14bc2958555105229c44944555a26a20b43178820874b018c0128019119a15541d2814b02dd0ba6102887700ca491c14c42e1a2762332066c0bb0192210417480cd119a1afc065802500320e840a58e8b00e50336170854b00ce15ac8c140bb80ce02ec066854b23060b842b5c00d090d033605d80cd05c30d148c140cd81760ba406488cd10ee1a5c8c0884105c2198c45c80cd030247748ef88b4819b21dc42d865d1e960aac45e40bb8176460406480cb019a0eac46640cd80c6152c09e816f040a104443b40bb8192210406680bb00ce018c3bd856b0d7e2314367862f0c5a22d49a988b88ef7032c8d0918285c3018c3f6854b027a0b822b5c54b027a05bc1118e6c819321043bd86bf019215ac34b91a88ef7032c174877b064a210403283a10f7620b23bdc877148a032c1d0856b05d2032442088d511a61dec29d8f55019215ac46a80cb0742210417488d30c0e1dee033806302de121408d844924361c4689a882c8ad715ac8cf80ca8c0f1554474456b90821afc47186070ad6236a303c8410d7e12322b5c6c70d9e18bc8ab88d6819321043e480cb0742485440b40a7814e4222039c0c90176019c031807302dd0ba61d580ca82a709cc14d40cb8196) (ReplayFast.packedGroup 6 0x303c01d80d91ade465c72b4c0f861e354c6a88d2d1a9a33b41c78d1681b72d8c06d8d23181e1f448cb8e650966399a607c30f1b0635fc698804709660e3c6078d1790661c525b1cb631b8e379c68b90ed232d2d8e6918dc917c2347a198cd4316c60c24876832f06621d9c6a490151b412d8e7708d6516c63b7a198c4090661350e6f18dfd1a471024876833090f707643318761001e0d14169867b1a8621ec45f8d4f1a46036c6b4803b0fa235bc79084b31e3935be18393ac9ad3017c6c78d951b2635f402384c909660c1c7f34d239c3a383469183071add353e7798e011dea2d8c6b4487b8cc61d8400782d306ae0f0443d8e869a87353c6f58eb71d6a2d8e25987d090f7003c6ce8d1d068a0b4c33d887b0c560dcc5b1487b9d4e21ec6ba8fa903563a3a43dcd8f1a8635f4023887a9d4f38346ba8d229d0f3a9c7008e871ad206ac7d44fcb9e860a643b0832105ee0a3400f90348233152c409853508b2222c08c80369f9311847cfc54b091120fe40981338a9614cc2a5883f0265286e0078a1b121e3e7a7dec1ff03fa1bc27cfc00f14360f7c7cf83450caa4d4c1378f429f3f003c6ce86631f7a3e7c7d7ca430c56297c29e8a409f3f003c6ce8fbd0cc6195450d83df068a3d0c1298f9b0c56415c7cc4f678d7e1af45684f4385323c363b082f89d6714f45b8444f87be02642274da9890e122423884649437003c68e86630ffe36747e48da88fff0d1450d87fe9b53003c68e86631b3a3d9a50dc76104d60a6243bcda905311a5e00f826326c510ee201819485730f6c34b419587a200cc00e88e910ee0ae40ca80d4850f008c469400f8cd2198c00784ff04063a2c433400f943610ec33190411d6604f42a58b85109e3e4c87d81810d4e219c0078287263616a250dc43b0cc63ac47cf8f970876286c78680c11ef13c36331843b1f2e286c7868f789437198c21d86691e1a198c50d8a4f0c56294250dc43b0a96198c43384e11436008c7a18faf0dca0d64335837301aa046c20189cd20e600640b74f4384063ebc82b835914e21414287869b1dee17ec2248f4313cd286e3348a1a9e1b13fc2a58866964b29c452f4a1b8876152c33188671f2e198c1018a1b0e363c348108253053209f47d79367164618ac5924f0d95e2270c9438a7c9437294c5138a1b133e462c50647b38b4e237a21dc6631d623f2c3298669004610ec217866b003a1ecc06a809f031110ee7e586530cd2008c21d842f161e19ac1658f0d0a2b0da42018195079510ee7e586530cd23e5c011842f0cd600cc21d84a707c2442c2c58f0d032f14542d381970af93f2e7d086631f7a3f267cd862b1d5f3abc5d04fbd8cc63ec610186d09f3749345b64f678da21afc35e92cf1f36254490c8a1284071af47b34155832e05541014faf956e18ac55a4faba4ba3e8e9dd84849f43198c7584f9f8ca617a27cdcac90c562b1a4bfc97f16f22b1c90a8a5e94874aac5214f99959214f45544ead83363ab27cbc6631f270e9c7c0c34f053e4eac14e4f7d811207e46e0d02f070105160a483dd1b820e0423084591169041632986b51f310096082827104ca0092082c3dd020a0e1c0a288b4804b0f7401288b507013de61d08f789ef702ac3684f798286152c0ba817103e208ca7b9c361079e1dc472a83c29e63050c79843f7879a0fda7b8c54b20353db61d3829e923b474c48e4f698da23d9e35f8ab688770d9421d4d1d8caa34726cbcd9705f13d867aa8ada9eb73d545684ed1971a3b445eb4f598cd60a32127c3db049d3d4e07682fc9ea31b8c8bd4f458b3a0224378461f83f6187a26ac27309a9009e155858d004d382624982ab011a382208cc19502313d0e5a5906712e53cee7a882531e753d0609392b324253cee79b89489e73149c0938a0c9e6f112496a4f358556148434a863c849f1ae413587ed07421ffc127837e8693008c1a44f339eaa2b52797c22903013cb60b38169083d3c9e1ef881a91371af452847b58f6a226a78fc343053d3c66179867109493c5e10f81d69e1f38442d08d889e1b03543d9c3510f653c1622f85850a8a3c060118e371e0214c2781c2531c6d3c0628785111d9d3bfe22f854b1dee179c2878f929df7161c7cc4ed78dc610ba76aca3914a6124c52d4ed1a4322642767c27504ce00da765c1670b8d38de30686110d5638da764c0bf01a6140a762d0f31f46140a5a4c133268d2c8629e8b488bd3117c2a585e8815702ac5904ebf8bc206626cbc56905f917a699b80230c121aac2f48d969d77030406882329d7320540b74eb38b0a1adc09e82230a8e23044f285cf07a625ac97c81d6923b24742444eb189f61544243848917bf13743844b5b96b62f7a757c53d16dd39362a58fb71c9a406a750c345232922e622c88b89d33007404f46458c8a027c9e44e978a6611f429b4e8d828204242bd4e7b8d6e14343584e7588c21222736c4f709fe0352735c5750dba1ac22f7c5ef0d5617b409985329cd3016414c4d9d868a3672731c53b1ea1398610080d49cbf08b405a4e118aa2385427a8e1085c315fc1704e4d88b204ca280c5870a0217242d184f49c93161c2a885011c2a13d2723c13d0a96503a721c6770cea035271ed3f50da138ee4c58b87243229b271bc6e10a6138ae22484e920cd15361d3854c87ef0fdc4744179874e05e217dc2a305f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ac244477d8efa1f26559853d15411df64a68d2d26a6009c316877d1a3e2a923bec0270c5a486454984e90ef91c6e06d8f54804f005c0138a170973117c7cf4027801e009c52a44b797a218ac5eb443b868239341318f6c804f286c01387ff1eaa14ec89a811b1f6e003c5da8b4f24a62e6a013c00f1759005e01380171e0a12dc00b4119932218ac4c54027802e003c013843b25be12e4316811914d112e600780171a9a046622f81188877009c00b871b087614ec25c862d0f92117c80d8d6512a22b2454c89bb15b2283c56047c98c5a18bc00786c915a22f344c389fb226a2d7408d8a2b1f6e2d6a25cc43b0a76005c38d84e1001e12e422f901b1aca26fc4aa8a9d15be282456144b9801e009c5d8443b804e005c21d8eff0c5e18b47ad443b804e003c93a8f608233152c52385e8804f005c007843b004e29543178a4f0a7629ea013c0170046009c22f935f12921b8413a8267107d009e007871b002e10ec08c862f14a61b1c0118a8d1466297c4d187c9023e009c50f411989c228e44d48943023202342c6881d1daa12e221dc017087614ec5058a7b88be4d7c523c6e11e01282e38d80170876282c31789730a76291c22f935f12921b841298e4b0a71291e55a853b09c244d408d8fb713ce2eac5238b5514122eea523cb4b1732283e2498a2a9417003c00b8a0b08be359455d4a0b8e36003c3ff8bad13374a1c4f647ff801e2aea21dc0170ffe10ec317871b001e1b1c0118a8d0f923d5454b89b915a62b1c5418027023d10ee00792390d8e005c21d87ff88be21744a447c9879a354a21dc4e10e36003c3ff8f551e6626fc56f83a706161dbc54241198b6a299200bc99b1272266c00b81190c5a282c528853b00461c6c3e4843b141e094c5178a27133e28f619487f694174afc4cdc1190c5a282c4ba8023002e266c505894d0a761f2421d927b141d282e4cd853b023218bc316871b09c2282c55b9057242a094c4ed8b831686419c224860d0bce3bda505c99b0a76008c00b871b09c21f24363843b05c2283c129920720ae282a507c6c7004645ec3708d4e94172ae44d98a9315462826046915c9337266c4eecf551299266e08c862f0c5a4b140a6cf55170e2a8200bc017029a252e51e84579ac228fa0a6c01724c6005c08c862d13ba005c08c862f0e36003c7aa84e11422283c4cd8a0b2312419c50484491c6a134c1d386e31d89005e08c871b08ae252c4b284e10c5a2a841ac86cb0c5e44d482b811b0092047412991a5029a2dec46e89db17162d0c12a8a2b20ce124400b414d95421b2c29d800f0d8e350c4a4847722aa09f4269839b0a06053407a816e9297115c08c871b148e3d544a54a478c5a13847aa877d95262aac5548aa513661b1c8c4811f151216341d3876f0de229ec1f1930088af115c29e89710a7a049c89a8ab288af046492f84570c5a3d5479d895088af2e9408cc71b001e04642fb8a552162138455d835920ae44d48d2804912f248541ae8b4513be231c046906704aa12e42158017802e1df422b4a17801e2b345238a16959b003c5668d719eae3d526b4cad50c562b6a08cc71b001e138408c4d659eaa0d6429d8f0306e1358629e8a4c9a3f2e1c29e8ab2970f3ce47a0844904a6252455b4a47948e440c5324acd959a347c5564a6d845e4b8208cc119170e26a451c8a6d1ac2291a5c3c35920ae2e1c12d85fd126649b44ef411995aa26fc08c89551be62a726b0cdf31285354682b8aac970f2e1c904898a9a9b4b7c53647c989fa35343e4417987ae0d040bc471b8e3635449ae88d11ac1354638d8d650c5a18bc6a88ba89acb1c6c0078d511761354e76483fb22e220a426890f30841354636383d700460e9c3a784d31b61350e00780da9a5b003c06d8a1b174b18bc7aa8d2c9437003c06d8c0e8e371c6c5d284b70cae35c225bcd511a86138400786c916ba286c2248d230c5a18bc5ad84b69aa316142a280230d8e353e6c48d4d8b46352633b84f49a87167440e4ba58e362d8c5d2887b1a47003c5d8cbb10c562eb25d2cba50c5e25cc5cf84e11a462c8a5d2c00f174a138459389791a4708247d38e0f0b711ffe00786d10d7e2a3c566918912a91c6e21d935326ba09bc468871b0ffd10ee6a1843b10f718b443d443b9a8610ec10186d10a76003c8588d310b3a0b842bf8fab1d4510ee00786c90876348a6a1cd171a8618bc55a8b6d149e48544b94d438d8e003c85886d10a760b84698c00f175a2dcc8fb8a55157627d45da4d2d958e2a9c5089219129d348e6918a8d8c5e1b4435f8ac7151a382c4a74d23801e1b4435f8119142e2b3468fd21912a9345e00780db181e18bc9624c0f801e3a0a21dcfaf28123b44315843a96c7117c9ae4a1b8a8a3bdc287913c90f718bc5d447ffa1aa0bda227cdbd1f1110ee71d8bd0869305d4083817286630dcc819835915090a1e15e8dce82332ab43178aa681b73d5c3178f9a801f003c06d86630ffd036e0078655068a1a340078349001e0d143318a1b0caa008c06d83df089e3d0c13188131709036e00783450cc6286c32a80231f9609b413180db0dca20fa06dca1b001e195433183451f96008c13184ff0ad213dc6cb93db0ec237a44af828708760a7450d800f0046344c22c840303b20eb4331876104c609b41a282d30cf6046408d815b02ca21ec1988b6301b6) (ReplayFast.packedGroup 6 0x284316800f156e01cc0138017029a161c0974073802e0284316800f00e63e647b44073802e003c01381230f9201ca091c417004d005e01392970bd20efc00b40db8d8e1cfc2128675069a34ea039c6d125763cec5504027814218bc55a800f801e036c00b904108c2008c5c288130892009c4278073014218b4317843b179a0a24091443b97562d2c94a8b988247297c5e78b551776415c7af82530542454206dc6bf0da2003c0a180271b72152c03980a10c5e008c1d08dd1066205142a981f1046625cc07a8457173d01ce00780230a8a16140228017027a41041118072801f003c7aa802701b6048c00b8027014221ec01186771c91048e013800f02461c6a198c3a102e9048e091802706620282091c0a110f6009e013843b26be1b8422f848e804f048c21d9353082e009c0c08f5513aa12e45748b7106be462c87c80ab09d70f8c96d44b98a7a14ec0c089d51ac22e8c57791352316046ca0780aa8877048c20b80270876117c2c4848fa5b23c0221dc0a10c5a048c7578f54877f152c0a186e11e49048e20b80170b0e048c097d3530046154411184b9025e10bc6aa85c909fa394c0fd8d488247105c050862d002e008c25c811b226a2942050c00f1576028421d81230d7e003c1df8b850a0a29541ac8bad0d3617ec1b840a18876048c050800f00460e840a2871a8877048c94b83bf8142003c6b841238142005c35c843b0246152c0a18db907423de46e88175017a03cc07a911b02ae0a742438365077d10ee00b80a1074210ec2a581431b723de40ba80bf01e6226221dc43b001e028425b9103255904d646a8031026910ee0118415002d02860078abb0aa210ec00b82230b0e0284820813d00e711840b79073108e01cc0ff848e8143003c21d84eb216215440508d2289d7003c21d8017004629541ac91230973161c111855102de05d48398b690dc610bc2e7801d00e510ee2a8843b0276088c2c383dd03a241cc6e8443b882e008c022814d1a45105e011841584e60d241d0838306fe04c476b436f8cea19dc6e143498d5a0d8c1b2886f12150bb6176905484a32cc43158b34829b005c0a6825084ab05cc1a4889e84a3005c12882550663154414386130c5e0e8455a8b230e622bc41e783610fda1dc47c789e720e6466c152c20502e509561288551002e0a1c12a415387420f3c0a99312850f0e84117856b23aa07f49b44255801e2eb41d08613001e008c55d8bb5164e1cc457993130ee204c412988a521ae11c42844251802e345c0a6c5e300460e8420a890b2742116c45a4123801e3d5c607409584e204fc20b40178246005c0a6862d14a1005e00b802704a2048c529893926a6298c2248551133e28bc7bf8493012a292a128c12308760536091800f14a9046608c862d27b9048e128814d0c5e18b40918027002e161400786c91e0a34f48e5898715a2112489a8a7116ba14142868bbf16b623f47ae4251804e048c2a2814d0c5e3c1400b8e751a4a11cc55a80230b0a29c440990570512094c14c83171c2105360a680270246003c78282511ad1053609180271e0a003c2a280171cea34f422c8449004634940a6825186b2003c78290b10b0a29c428290570d3617ec5d6414d8a8a16142f790b10d6e2b7c56a85d521ae094c12d89bf029a0dcc198835704aa2d241df82bd04a109561438812829b046c1b788ef268d048e0918027002e053412a92cf0da214ec2438bdf14c509563168027002e298c4ba844924d9053600790b10246053412a9215132a26441ac844b0da109560078b72829b005c0138a630892003c556926d12a9048e0a6853b024612e49a984150146009c00b8255054a253212aca630892121c9a9861324da0954152c48708e6008c82b825322f61b842e78d8b045a096633b80d484ab003c41d883d15562a4c4d9808d1efe419c248867d09d60b8c16f835d04b20954152914120f2224c68d414d93ba12e4309814c824712e49a985f70c26009c00b800f0c621eac531844912f20d749368aad11862e444638b4513be44d482b8f7f0246095424886f6882b09d420a44b9897218bc4b984b90c5e2ad490a8b6c8973003c01390b10aa2028669880958d8e0b82013c017012a12e40508027087718bc52740a1812a005c25c80a1012a009c317862d002e003c3648bcd15a23d5489a8b5d0a76046c7cf8fb708922d6c3d640a18142025422f85e30c1a094c9af86e11cc63c02050c0270c5e25cc05080270c5e005c5cf843b08af14ec24489e71c562d2a21dc0a10a760254013862f002e2ad422b8023087612245d58b4b1732112494a4457812a009c3178017004634947e4848908e22eac5a58b2308923e9c1f287ad07c62bc42498d871731028604a80270c5e005c90b8a8d08ae0d041a680a11eaa2b1c4dc8a97011a13a42a58e2688af003c69283a711260a7204ac0270c5a025422b8a130d7e290c3684457812a345c95f8095004e005c3ff84568efb440c508411d87f61cba04ac0270c5a34b404a811d0d7e0d643688b6f0a7a48244c0411d955225447cc8b86812b34b4013862d002e4d4c3be83591eaa14ec48e87ff103a2df4457896711622cfc4eb808d20ae44d4129804904aa04744a484491efe419c248867d09d61bfc16f90791f860a946908095213e0a4c68d481da41225c23ffd3530a7a14ec4ea8965167a)) (q (ReplayFast.packedGroup 6 0x2ec2013c095074209dc33682e11ece1b3c013814909fa0f949b3840b04fa408a170c095015609dc336892d0a760ab41708119004e0524317862b1ad234dc5e242e1a2761b3c34786bd259e17fc2288a98855b16742bf82e1055a1a9c9d79073205e3742055c0ab012a12e63368276815702ac25c44fd95aa18b456844b984061b447cd8f111ead0946574853d15dd0526128862f0c5a2cb2055c09504ee1b2405583a11e62262c1ee8589029213f40658381097225d24c5c09504ee19b41d082030da214ec4c549fb8a96262e0a180951ef2262c05e86e510f5009e580802693cf014c4b349df8c5e009a496c6d10d7a1afc56886bd0d7e48cc56d439f8b3a15fc1cf83b2815719741b08983074224b404a83610ee2094c1e783e307860a847c580ab216238f2055c0ab13f63e6c7aa8f47137102ae055912f13bd24b61d089e71f161dc4129892d13f63d5c74149fba25e18bc4f9d13b0f9124b67cd8f33081a102c19489f3041224b24f3c3a10ee2094c04a8f8b151602ac4ef912f0d9a19b412849df95162cc4366862d0cda2cb24eece9d13b617aa4d4c3c9135217aa4edc0cf059626a24dfcb370c0e2c4a4ddcb9313c22bb4557918b163d0b7e04682de936703dc4a149a9878607e41e4499fa20a186c0b6499584e64c64356838293230f541c1498b8286152c0ba817103e2211a4c3c5510dca4ffa4c0c48321e60a7a4bcd2f723a925564aa8ae692cf259c0ea49518ebe0bb61768951013d0a1e4a1828706420a5a4bac37b04d625c61b281d52166259e04f80bd034925961a8889892ab2c4c54f89d323162d92349cb930d262bb247ec4831d9223f444c4951817e2262403d13b100d149e2938e810a41220e2438883053d250e18b8354923b1924167490b845a05ca47ec0f706a907ce0c381f304a923be0bd8e2891d340ec1b1826b06291cfe9f982f88b87435c5db4523a55a2e52066c54701990c4e14f8313053504d635786a906ca04d224fc98f0a49107e5b58b7702f625ba066c1430199105613890ea87ab0d8c18ac29f062a0a6a1d2c80b055621c209ac6b9074a020c2518134874b36d40a0439f8afe49921cecb8d13b63d1c58d433d819e02f4143431386260d52066c0cd07010c462518140850f0d5419e4095850e0252095c98f0a4502561cf88ef0256107c6dc831107aa1d3c20a8095026a23a41358035073a1ae41d28d8d0e7e1aa4363838111fa03442e1849e91fb1d3c76288db1e5a219a39fc3d50e7e36c47be849e91d30f541ce86b916c223a435786a906821cfc6d88f7d093e0e9632c83a4893f169424f441f82560f541ce874f11fa1bac3a7841f083a086c19d880491fb19c46d842878aa20a1a162d3f5172a2f949308b66830f0d841e183c5058a41cc0c38172915722ac47648ef873a198c7c048e9873a0a7a46acbdd17022d645e9860717b1231e5b388c717ca23262288b94918f2e548b98bca918718b44fd488389a643ca1cfc22102760e7a2acc559172d200645d905b01b238621cfc39f07aa200420f449f893e15f243dd34f02e120f612a841e8de71ae469c83611b210b9617286f290030e04399816c8fff00f401d80068427038410946c58afe1f6a349c2ab13c11a4607a8502877f1b148db42fb8b06206a153c48b240909de13b8417157109de153812f082e003c13b82fb0d9e2a2c85887e913690bee41e8801054d09de13b86570d9e45ec10142a7854e20f420b800f05f60efa1a4c6b50cae0f7c97842a7882e20f42a38585001e1b3c34886bb05c2211454a8ab1054e3622097c349001e04bc3674349801e105c1a48693077f0efc3674693801e0bec41e43bf8d26253495d920915410bee36787ff05f64aea1a4c83d0a8e16141df8143069214e21dfc417001e20f42a38585141a48c408d83be90c7094c749484b84061b3a424c449097904be0978202900f201c553483d882e003c41e86cf22fa42c424e8a94907b1b3c331820290771f2436943bf877e14e2031c57f00c511162c1819308892076040807d05fd170e2e18dc08f831954040807d0f820bf2408c3a11e7d0ae613983a1082a0a7c15c80b9018a0d52400c12f1d611ffe2c382230aa205bc83981d1039a17242e781ff206a00740ab42fb823648c20cac09701a9032e17d80ca808f0364023415386c2054a015c02b03291f861fd8d3a8e37036444145e9847e1c6a108c0e9042101ae070806a85471aa42f44145854605121bac58306e917c61e885f086370eec18d47bf8e76232230ec0e30c391eae08187be8f0734e43c14769819e2042023c0471d3513ce01f84f28e63039c431400b83c2002a38dc01f0fc11bde07387688d0b4cb4400456b8ca24fea108c1e10421093e95388e8829b25c429e8964825f05341279353074209ac007856b053e0a6c192812f0d0a11242708893090517be18082ff066a0b422f4c6af1e8a4eba285c05708c90d26224800f025d05360a683a1274209cc285829f069202e40628848829b198c0a6856ba162048a27ec3dd25e912e61388057070d123e20184011095115e20188bf0e5d10ee68c86f0826b0e8445a8134882f003c89d43bf889204ba0a6c00f0d9e1afc4da8ab9223e2ad2097c6cf0d1e1afc2ff8ab48247003c36740a18452161c9988109279101ce144829a804f2c1c3158b02802f04f42c483f2801f) (q (ReplayFast.packedGroup 6 0x46c1ed826b004e0a8c03284150e7e1b849a98563025604d4576412b8cea04ac24f853b08a238544538dfb053d01961d080450286154a022c095001a198c35c866d00ca01141ee92f109aa1962032c6750d8e0512022c027012a003433686c707422ca44388045030e2ebc5078955131e114489380650a76046c0ba8171043a10ec0ab841b003a36a20c3c027012a00341d0827322f625243718449070e046c03241458b3a15fc3ed8b410e5d04d6557841f163d02ee57a897b16ea02ec4c58b9c81772dd45ce8d2f02f62dac5674065893e26ea006c00d13620192045d2e710cd0196006890f1446022c138827304ca094c0138065012a00341d0903d02761abc3548b85067a0bbc17685c3053a4ccc3eb90df0ba612046ad408b87424bbc00640658cba003448780bb0116019400683dd0742009c04a903d25de04ec20a86a906ca094c5118b2915ea085409a853b030e160c3388a1b013e05120c3c36506c60f744b890b3076605dc2c68b6b0c0a2b748228ae2828b19cc10f9332811700342c383dd0d720e8444792f10ca204ec1ee8381070e09c44b84065801a0e840a2400d874204941438187074200341b0903b0ee209cc1329313079e34e401380950d72022c7c789db1012066c15681f305720b14200896500c90b160068d3907424c4c0c382870ee209941b083cf2076022c4ed88091f1e066c35c8095004e09cc15681f305723dcc05f806485734cbc334896083e74c4c1b083cf0afe167423f81f3080213e2156c1770cb211b4594811b11aa0ae48fd8a0a81171974006818707421dc413882651a720e7c143836126260f3c35c813101160b14150802707420034989836120761dc4129827302360ab2162c6eb07850ae64cc8b67137e28120f9c66b1ee5061e15c82870b1600341d0877104ca0d8481d9313079e27744d4855103e6061c39a91d50ce2242c42f42ad855a0b143eb9045175d0ae635c800d07421dc4132836120764c4c1e789dd1352190c37342ad86fe2d7c4c68a3713f90a1e1d08f8b001902ae22f8e36801b288c1d088e9055a02ac0a18287004e025415c833d001a094c1bc400d8156050c1d0809505360c5401a85e90cd211d4006848285730e84139932506290ab604a82ad004e0a1c055814302360ae459482c5067a2ecc4aa8607141d0ab614380ab0286009c04a82b9055a0e8a143c3a111d2288c32e828701560254013814305720ab408d8b29058a2ebc3938bb2850f197414380ab028602ec013809502362ca42b182c50c1e1c9e31489748c1f2c244c98bc71a6e2b72143c0ab028602ec013809502360e847588563050e094c1bf87d70ba6183c300469591922d9a307c7d716ba18a4464437f8c061a542e98525171d0a1e758809506fe1b944c386730ce20a1c0168e108ac72ccc582898d15ae2f0c88c8b0507ca2b5a240c0230c0105260bd85628283154478740ab874204940558149074205047988553012a009c4c88253067a0de62e1895508a226ea19ecb3306f22b5a0a0c27310220e1c35786ad06ca1b8c372860f028210dc4914149815602541d08553004e0cf45118995165205245078baf1322094c2e1845112a90cf605580950742154c0138149067a04941d1cb291772283c505895514260de42289229161234dc5e3437997c62c148c589fc867b0e8451c414981560e842a98027074621c402289fa826b233c49088a71232181c49540ab8742049405540cd9d762832055c1490742154c04a865d133e120419e80ab04e21ab41bc81348157025406680bb02920e8432e899f09020cf413882651b1a154c1c086e50156290c0b690730af63efc47e460596be2f9408f8bd2867b154c04a86b907060e1c35786a90d5a0d8c1b286e305de240419e82970942055c393831710b605b2240c027019a02ec0a483a10cba02542a9892d11de1814129848127ea41145d94481918e120482287d68c0b154c04a83830d520d8c1778a1b12860a5a240c6050a4e50442914149855a0e8406680bb0aa20cc46e8822d043a441443d81570dc61b940198dc5090205243528d890b4219cc70841498ffa19cc0a440cd874203344fd48ef96be2c144c68bd3178627f404688ee948f192c33990e0948737e46fb4871924e1f74438880b114e35e447d4a3984e60e0c6b68386943f3c6421b82f2943702f40608e1e815709c46e28465005e02aa496c92d1675285e4f08b47011a25ba509ca8715ae2704562912115c1283e5578b9313c2462c5764a0d9eea10ea505c935132e264c3f2898c94130f944e349bf962a3c6a202c4051c65262e6978b2a92eb19fc3f483f092a319cc164492d966626fc58f43d583f61bc2013c09504ee19b401383db04d60e841bfc3d506fd06362d3818c918715ac02784ac914b169c3788f7d0af9009e0138273012a172e8ee8276801b003414f447f9d96172a188c66b21c1009e013809505c3197413b414989ea11fa055c2651b1a0c444524027804e0d844c1809504ee009c1b08d3907421dc43368203079e09940558271073e4c4c4d482a104a61b243678b5d0232052451b88c31759009e055809504ee0e8433682e1004d223e2c3859d1d2a0644012803500420eca170c3dd02764bbc111841512a10ab62a882ac804f025413b80ab0742009c066c0cd008a050c37180810106223c9a341498c5e) (ReplayFast.packedGroup 6 0x344c17b459b8c9e3bea2ccce9d0dca15ea2b5c2cd0c8e247497e456393c2049c49a44258dc610920a3c589028e20d49ec4553828e11849ec454d84b64fba27cca790c5229d226aca6723c6292225dcf6b0e3a121a25ccb21167912de02a827a83ab020403e82fc828b1944820884f170a118435581451025026604c81d4893722e424d44ad8b0e088c84e43db84f6090438b42b9801a0ae21b2ceb317450ae61ee82b90aa2153215cc3dd06ca0f749d382b90c5e0f747238f5705720f7401183db01b70e9c11083d901b646c21edc5f707b5036e37780da86270c4c6bb44a598123ea461542b985720d941ee42b985720f7436993eb1c8e14ec2a689d484f30d0413c42b987ba0ae41b2c341058909e6114912d10461d4c03182791bad0ae636982b907ba14ec4a582291046209c03185a10b460e843a9827906ca0282162c3d9074e0b12161d033104a409a15cce4707b9069615c82c303490e6e1ab82530735127e1fd91f489031b3c35f883a88ff11243dd43dd801a0f7221dc033033d0f7621d83dd08fe18ac317800f0196094c336905715b511fe21d846d801e0f7433692de8877218c065441f8cba2f44316866d179909563398140819706ec12a80cb04ee19745d6841f0c5a19b45d4441f8376095420f441589160a84325419b833617ba1cdce5b04e34aa48ca425581960e6c12a800d04ee06ec20a862f087611b423f8481093e4a1c13889ed01923e9c1f2866d13bd09c635f862f12661944064895924ee1b94138449f819609dc0dd862f0876120435f86c9093e48543368522893f3cac4b644818c5e06ec33684b688ff18bc55d446d819618bc593443b8c5e295220ad13b019609dc8ef866d156d0e6e12a839b019612e21e7c27d072d0e6e00681bb0d92212c3178d692322046485892150a461614138c35914e21414207905684ab0b84065c3cf019614ec1cd86c704a9032e1cd81bb04e209cc33180cb0cda003a065c6cd0d7e032a1cdc3a7037609c40068f67082a14ec25d843b232213f414d827d073510ee0dd8271083f44ec55a4415837609c47b384bb0d9a3d5427e43dd8cba003a138c3cf04e21b1c1ee853b04ab0e9c3b78071074e1b1c14f8df104aa25e43974271879e00340dd8271001e18bc315865d1ad227fc9438a7284e309c49f5913b136909c60068271097628bc006849d14a909c613983dd097609c40068a6513422984518893b0fca023452986bd001a207c49d83a70a76105450e83cd24761d3c20dc21b019910566d687731c46412451f84490a0a3dc429a8a59023606d60bd81b487ef174c8ff427184e64fac13843dd83761b4c007865d0cda0f6e3178f551ad10e6e1ac91350736046ca0643cf874e0d0414f43bf874e08bc2a38979101d0ece95d86ce8747226c36743a1869a0cec4d380d486ff0e3c1bf40db823a036a1cfd2911e2d0e1e00690cc870703a44364381a25a20821bfc30f10650de61d3888686d708ac21142f181420bc477d436581e241dc15c801d261d0cf640386d282570b044928ec081930b042b582151186007401080c906621ab40958f128663073c6c084a486270b042f88d3f09b237d217dc36b227d0bb61ef82fa85a3374c46042cf8b36128446f419b809e066a162c221084907562c4801d028e0752161ce9901410ae6114858707b21912156d2411b090286114858701423782151d23b0ede06f490f428f88c6116c4624137858e04da143c5a711a509c689d89b6837706ec138828702ea27ca139c3a7045e154413942878b9606ec1d3853b045e09ce8ea883d0dca3852138c1bb0a7602aa135c21b045604c2132c3fb079a193c2f2923b2332108210ec6e5060108562b58053095907ce0fd80d4837705d4369419b8e7e3cf405f82d0830f0b0c1fb4175a3ba003a0a9c08d13c1051615f8598827f2b9c2498af6827725441674135805a00bc2fa4131a8060332095c5bb033d0336339880481972b54563849d152d02ee150848b05e5025627a85ce80e72af43608bb280cb27bc0468b50808b1cdc0074025970211445ac400d801a1b1c0128361079e34e41d087ed02a6260c20a9313006a17b433686f313b9009e0ea89e7106d009600683bf004e243c1d0802707ba01942c1828f004a00cc289818d02ae0034010813b02da19dc33a90b303763c5a013c00d0d8e019402283a1004e01cc13583db20761abc1b183650cc610544768037053e11c478f829b0cea42044c088bd114901ce0068663017601140138095001a1b1c03283a10196033408d8131027e23b46db80730d5e0d8c1bd88b502560cf44dd84711106255429d9260825745ec4a486e1117a3a32039c0650742003435c8d9104ca01ca066c0270176032c04a8045001a1b1c03283a114720cf44dd899f12aa009c04a800d08a203341b2812b04a639fc5db412b85360c4c14f828b017a3dbc47b40cd8d720e0c129826504e2380c30140bb9e62019601383a1001a025403280bb121e260c33684d502760d9419e89bb131e085429d912712a902ee0328095008a0e8401380cd0aa6046c05d40cd804e01940228095001a032c0c380bb023626ec4c785630d8e2554893853b019a0cc2065c66d001901961d081430aa601941ee89830196162420a836512ce3e52032c3a113f60116022890f001a0e84022903b06c602543368de90aa6)))) (q (q (ReplayFast.packedGroup 6 0x246b3407b83be0774771800b8e663972004c3331d4a03dc77580bd022239740ee80091dda16cc106870b0e1e1d1c3cc91b900163ba41fa8077835e1812005c0f71dd61304005400986663a940888e5d03ba016c00180f71dd6035c23c8ee7098606140778edd20c640546ab8ed9049a055c03d80771dd23a1408a800882af208c1998ea508f23b9c0c280ef1dba03dc77584c300b61cc4382820c8223000c05e811102ad0cce26b8ee50172030405f885b1dba02f44168dff1ace000c35486af01ee3bac65489030e0a40742f784b11dd210dc19985e11d0a18e43128fa9035a39040858057006e22441268ebd20ea3b62312c003017e02e416982db05ae3af476c824300b2222c16445ef92061c1c389803b00061aa435780d7017e02e465487d1231a024416982d7087a3af40d38ed91d0a090c02c8387059206b4445845d06c2345472044d78172030405f885b1dba02f44168dff1ace000c35486af01ee3bac06b8ca9096a135c7428ea90fa206b416982db1c823af4085805511220e1c21385f722d5135e05e80bf018220b46ff80f71dd612d405c885b1dba359c21e87d0894f155c253443d80061ab435486af017e32a416982d70879129e8c98ee8887b36ec76c420da0c6359a0a5c1a7001a052a001c3f5087a02e40608003017e0834752885b1dba359c07b8eeb0fa20b4c16d82d71d7a3b6472a8649094e1304774443d800603dc77584b11dd2135c65490c10c4908366b3803b087a3bb400180f71dd616cc76d87070e161c3c38987470f32222474285ef1dca1bec258820c8df703dc77580d7017a43d404884ed1c82130441945ef9ace10f4776803b1db61c3c3cc87070e2603dc77585b3000602f425a80df0bde43d441d4605904a39022f5c5eb1d0910f6001843d0172030405f86051dce0614752885b053906166ff8d67007603dc77584c301ae08143c980f90e2a1ce43a2878f0f2e0c9448187050df63b940c284ed111212c42b8ce85041b4f14774418580ea03dc77584c300c2035c2d58f870aae1e942588ee90ae23a140d581db041a06149b887a68f4b035c05e90f50122244c41d46fb92061c143bf9382887b03b46b38ea520c6000c0768ea501de3b74386876b087a3fec411443d81de3b7407b843d1dd5181630283f587ea37fa302cca90182000c23c86050dd22852302cee501ee3bac25a8ef1024a19b40078b50894f03dc77580d71de2240c33e86fa8007000c07b8eeb1dde16c475280f30539000e77780031dce0fd46ff87a51d4a043c4258ee8821f359c01d80f71dd613148a680f31dba359c07b8eeb098a030425a88211dca3b6421b84a70c72043c3c9875c821f0b5c1828061056641d411a8ebd1b461e4c30281e703d63a140878e5c8f4b1e946b34821896a0ef421b8ee48f4b078407b8eeb098a035c06087930f2e1e8c27684b1096a3ba477285950e4b155c8a344f1a02a208221ec67d1de1000e777800309e23ba421e87251bfe03bc3d247259dde000c3928d668f4b3b7418283bd1db11e4e80a89028e4b13c477480b101ee3bac26289030e0a1e8443144f181ee3bac262800b0f2e40542788edd01de20846ff44f19da6359a005c0f71dd6035c27684b11bfe03bc2788edc800703dc7758eef098a01746ff80ef01da3b742788d671d4a03dc77580d700b61e5c3c990150016000c844405d81ee3bac77784c501ae01d441e8e5d00ba07ac3d387250f261e9427684b11dd2218e7b585570b2520f607b8eeb1dde131406b80c1017e02e441e8ea5112a359c76e803b21121c3c3cc84f189e23bc2425cd67007603dc77584c51e2920f603a80f71dd63bbc41e800b00b6359a41ec0d70e0a36846b3483b9c8220ce7748825834e06ac7428109234503de07b829c90471bbc77148219206359a40fcc490dcd1b5e36b8b7a902709bc0dd481184a605d2407c5050af64c12404d20f14f1201e13b8b3915c20f945854805858610323fec3e30de216342dc87ed88121a0a033d02104a6102c72883250542019a161c205058517c62f8892512611f9619286828d0b047c29d868480c71544031459b8d6a166a275c4eb21f11f6e4ab8127155d1f5e2688e6080cf195403347bf89f229ba1d1c3a307561eee0068a5687470a4400683a3001e05d432e9190874700341d1476f8dde4b6a3a9c56313551c9e11492b88e3b094c38bcf4f0d9d08561fc821501511bce1d38f0a8d9b194c1fd834f1f722c3c335865d05961efa2e3d3c31eca171a0a6c14d12f517d626585f48cbf19744e5456981da15a22f3c65f22da179c2f291010905197e92e85e522d906ce32d856a804f16247db81b313ca1444013456b857209da188c3110d7a016401082410cbe13ec3fa865b0ad5197e32e86cc8ad722b424143118d6a194c2b5931d062115ae12080810d9a1cdc437856b27a60c449c481891cd915ae36687370482020432f828f0ad5197e36686530102090439b886f20d6197c3468f2310823572366c18126291af6120800d04f50c4e1e883fb062604aa322cf130d5a073a321c11b073d183e12d800d1431181606e8d568beb038c18393be8bdf1304257900a8b9b3f8c3bf84cb0b9a46722f6c041211214fc0708eaa8397072c4564535902614d22e7c031003a09ea1d2c3a5124d172e6d58e7d1b56377c71845c387ae10647a98d968b77) (ReplayFast.packedGroup 6 0x12cc3e8916b05a617dc2fe8ebd00aa056435e8ea51db206ac16b8e851dba07dc18b87b680173ba40048ee51de2004c776800b009e01546ff8d671d7a17f473c401380123b94002847b1ace3b9c263866e801714ec72e8ee900123b9400280770006359c2428041099e002c00987051fc642fc74291f102e607bc233878323d5004e0378d66801700247728041034e011c6ff81c3037e3a9474282f51db50026002807700ae11dc6b38ee7001239740058ee900ba4dfc6ff878511a23e0c0df80748017000c0054009800a015c03b80030012002e21b84cd0a06197c23240099dd2001423b8ee71ace0024468805d1bfd002600281591d4a11dc7738ee91ace11f477681a7001225e4777400980f64de2002c0430112121c77580b11dca00240448eed0b663a940028eef03ea000c26d8e430e110026775800902b2397400984c11dd2020c005829c802700240028eef01623b9402b8eeb00ee000c65480791dce004c0f481e31dc63a1408481b90b3e119c8f581c1228a47c42ab877108263ba482e878d096237fa03cc0051dde07d40588ee500ae3bac001843509b63bc46b3802301ca035418193591d0a04240dc846723d6061c01b40139dd63e1400987051062359a009c77f1fc611a4009815080133bac75280e9000a3bbc0588ee50112359c03c80df1bfe240c05c81730e1e07fc3cc88251dd2130400440df80063cf203ccd671dd63a940028eef01623b940d380b900f237fa05cc0e912061c1c38587130e8e42ec444857080f3069c6b380891dda3bac0df8e8503b61cb2002c0891dda3bac03c81a71ace001405c8ea4800b00140ac8e5c81730784396400580f2069c77584c501123bb42d681eb1ace02e47f180df02a23a94002870080f33bac26280891dda16b403c8ea502b2397406f80b91acd037e0f58fe30f4242fc2c98e850aae167a05cc0e5210d01e604482a501623b9403b810700f102c6224848901133bac0b3815d1d4a359c72e80b11dce11e4772853f0e0a1e2c0448eef01be02e474240898a7e1c3c3cc870b0e8e03a42d884c50e86402c0d3808881bf136c1c981fb1dd2055c2d440b985ea14fa058c1671d4a057472e8d6700d63baa048c4df01a9022600184b51e7a37fa03dcfdd26fd01e600687ca80ef152c03b84870a961b6409e81431de201dc08d800300f24d8422f87371e7a3dac0078de5253628ea03cc54b00ee122409e81431de2152c03b8eeb000614ac29784591abe37fc4568d6712061c2c3bc80231dda145c001847300f23bbc2d6854307ba2c94563407992f207d412c40778006458c269850280eb42fc742405d9bb6240a021c0231de1002e26288cd1ddd002625884ec80070fd40048eef00063a9407b8eeb0b62131406b805d09da1e54389800b012200ec6b3400b808639040018ea5001602f40d381ab0bd5017607b8eeb096a0174772404381ee3bac0048eef00063a942d884c501ae010c0d7807b1dca017438c809080bb002c07b8eeb018212c403b400380123bbc00180c1017a02fc41680f31bfe3b7402e8e4100ea1ce403c82d305ae10f476c8e8503ce093416481ad01fe433a03cc0750e2a02f405f80c1105a37fc6b3800b01ee3bac22087b11dca01de8a38ee880eb02f405f80c1105a13c46ff405d80160024777859f1d0a079c001805d048602f405f80c1105a37fc03a8d67007603cc76e80f71dd6002477784c5120620043838309060a1c4c7718ed906360eec164864905a61ec4774405d817a02fc060882d1bfe01d46b3803b01e63b7407b8eeb00123bbc26280d71d7a240c40082db0e0e0c143898ed90f62024c4108ee88017155c005805d1d0a01dc6ff81ab035a3a9472080f300f2015414b40798006155c005805d1d0a01dc6ff81ad1c82042c00491bf029501de00480030d5e155c02e85770dca1b848df857d1d0a002c0d380b901da3a940d48e410216013c9f387cf06f60d8445a83630946066a02ec00b034e03dc77580091dde131400180bd022a02240ce8ee3078207b476c805d1bfe03bc0768d671dba3a9448b85b108121d1c109405d8006002c0d38115017a06741e08ed900f20224771830d00123bbc0f68d6701ee3bac0048eef098a00ec45d400b81ee3bac0048eef001637fc03b8ea51ace01742d68eed0162058472e810f2796037c742410f8f261ce206fc0f31dba359c21e8fa88163002477781e703d63a148398e5c80bb01dc752800b1bfe002477780df016201744258ee7021e3ba206fc0f71dd6002477784c5001637fc6b385930f261e8a03dc4b50e32037a03bc0091dde078407b8eeb0b62035c10780091dde078407b8eeb0b6213143a087a10b29002e07b8eeb00123bbc00180d701de03b46b38edd1d4a016c2d8800b0e663b8c2118409061208443a0814f0c3221f2005c0f71dd6002477780ed1d4a16c406b8e5d0e861d1480a820c8013000c07b8eeb01ae0ccc752807b00123b946b385ed00821c14383870b215e1c4c3a381111d0a01dc06f8069041e37fc2d580ef1f0e3b742ab840903063b8c081800a80ef01dc1fa411180123b9407b83331ace17b4382878b0222000c77580bd022a067c8a284a680ef002477280f70666359c2f687050f16044475280031dd602f40d580771d0a3ba408a819f02af155c8c94111834e002477280f71dd6359c75483f48013)) (q (ReplayFast.packedGroup 6 0x1794236c46d0e6d12061ad80ab24122dda055c54b0155117e47d825304ce09d43c3811b024e2ddc2a5845f0a69116621e81bb04a6116223fc00f008a193c2f2846d8ace291a22cd02120ae29fa21ec43d17861106220800f0c5a19b45df4441a2762afa21ec2b9206110ee0068a4a82570f44095442da5ae1b3a16cc42d05b20b6c65d442d99220b5c649442b8cf6184c32d800f0c69108e2d291aa86d70d4c1b541f389a207ca20ac11722bd104e224922686270fec1ec831305823b0404b83c703f603321cdd2090736481a1faca3b128a02344d543a994a628ec4a28a5d144238244d5439387ea210c1d4865d0726104c46e91df001a24540a58a54882719b41d443f587ea0e4c35f884287eb0e4c367800f0c5a19b446e43bb8aca06621d9c9af1d7d0ea60978393a2b623aa1bec54509350cc616083c70806033204cc6ab0a22143428783110662026401b436585720df4545856b07ba0d944e48879028a3dea1bec56b07ba0d941be83a907a64cac1c9814513690e4e35f83a906fa0d941c983b31e2227b21d9c3dd07a6162435b90130ad50ea61be856b07ba0d941d489c310c205121d4c37d0ad60f741b283a9136a21140a243a98ad618e41b286bf15361eba1c9c37d0ad60f741c8c3df265605121bec4810c5618bc1be8b4d0cc62d3a1bec62f0c560df4228856b0d924b5429e93f50cb62e821bec56b16de196c5b9436586ca4fac007865d0c5e4a1c55d4365801a11b41b2437b8cba29521b2c6d3001a0d9449c800d129611fc8204365834e0f721b1ca6f149243dc29343618722018c1ff81a481130224114923a8487090c5264333a4e6293218dc24f08760f1a188c03506210836367820d20ae4642188c6510be60c42181c08106050c4615f8302861b00dc44593e8860734a432540e7801a162c07342e5a0422bb2164c34d1235029610b80a4856330ec373409183ea0242154d02115050a963e98ef685472844093894e852f21046ad42838d9e1c5c95d424d801e0932097c00d001e04bc1d982598e3a06ea126c71714a5090e8198156845b0f3420e82e52692358a108c5890b7216d4102853b03ae27940428848841b35a431784fc83ef308c4c641ef8a46501ca0941e98c5e2eca0f3c65523d1078e8108156839336fc13b40a78326029a0e0c305047242f20dcc3df005106ce42e81ba835f102c810832504a64e5c17c400983be002204cc3df013101ce10180728343187c0d04137810204da0d6d05704a605d4367419d8ca62c3c6f487b48337502c8ee4187a516369c14c40df81be10ba0c2ca37082a3dfa0c1cfc10cfe12bc2ff416784b62f520aecb1508222cea0abca8102ae3d540ae415782ae14ec0b38f0915fd059e20b8a8082af059c0ab8dbf15f1055e0ae815715fa059c0068a1d10ca18bc1ee93eb028a27120b3c25102b9055e0ab8af922b62bfc0d991df15f5055e0ab815da2b62bfa0abca81001a28740a5d27b0375043e4ad895d133225144cb898d0a9a24d2031c0630cea167433686c50e5e07e474a867709ea397c99e4063821e018a0a1c9c11412273a032c06512f5044606c90a51af5043e74a859d0afe043c37886a70aea4ebc7df81ef045a033408885c51f4504462ce857f10fd043e74a857f06461bac0a040b181622702085c45f0089041e1768d1c82030aa471440ff928e0dda07bc37d239903ce98b860a81d31f6c50c40e787c2442a06fc0311d5902e637386a3078502c63078ad6814f15541e440898d6a0604151864f1df901ee571862915ad01e6137821480ef1ff48684075805a020400d808304f61944325405d806a008413d4057a3221efa027c365176d012e8ad800d147e2a9402789d700f2015c3368b7b00962de493d821480972e0415c804a80af01e431c8b81154a003451f804f15d6017458b913b07ca408402b840d08162de40738f4b0c5e095c7f9405d95d6003451f8aa517020ae45bc8057a2762044810404f954a01dc02e8b17009e015c5c082b916f24774006825320ae28fa02bc07700ea2dfc02e8b170dae00343148057147d013e552800d147e022403d8aeb009e01da044d13b170101ee02e8b1711660ea203bc07700f32e04007913b154901de02e8fb3162d01d632e805d162e0b4c7d98b8100ea2bac15c86cd16f101d65be82ab075a017458b82d3001e0b34379405da2b6003451f8407170209dc552928700af0adc5bc404fa042094c12d91dd16f1012e0258b7f009e18ac8ad8b80809f1d44129825b13ae3a8432a83d1068a4d945be404b962e2a94314875104ba095c12d82532452174c45788b106b21b048d39135085a040437c875d00962bac1f290c5081610341cc832b03523f1a025c86b13ae0eb415892bd16fa465419286808087431c48140138096026c3c287891f061c3c053930880173fec39887628013039c848400580823b6a001c005001613340018503002637fc00481a71ace3ea4169868b1dba0b6c16b8ebd06223b6200ec94b09a9004e0048005001613340274009800a002c26680090006004c018801d0536003414e85030bce3502009c077053600348e6400b8016004c0ae8eec8027004c6ff80770016010c00280090a76121426780131bfe013e0278f29050632a40e44043820e00343e740139de2008c00580090a7612146b38ee51dd210ac002804701b2) (q (ReplayFast.packedGroup 6 0x22c839824f0d222bd4928816e81cf477412986c3001a007496e80d38d86003400e83650f92052c7cd40a186261b0c006801d157a1aec0508baf0cba013c4fa91350a362dd202ec05d0549028636386c31f2622ac29d86a50ca64c648b680a127ca099c217866b0cba4f4c1658e6d277614540c4819701cd028636386690d4a21448b6409f89722d42043c3b107f61cec11592431c86021c3548d6b074e086c8fa876101a6395414d40878cda0e9c135808706820e8471f408780e204945d9865d001a028404f8755053e0a74129823f10323f9404389fd208a281204fc0a1024a01c4006834d0676106409d8ecd279e37c435386a905361d841468d6b003e00c4091809f075e4c7c4e3413b814200347918e1b027600b400d827a82770d340928071019a085c03240a181420d34011841a824700649948499037a108a060cfe5096e001a050c65d001a08bc14e829f047e1fec0698ec900ba4e9423a848280e3028440980c101421ad4038800d03760684091864f0bca291c38882fb048a04ec78c4123814206840dd8253049a048a0d0c0a1037603041fd873b22e206940d081810ce609941128090834302840dd81a501820fec8b8873b0d6a0f34038800d03423e3434c8f9106d2193c77e858b140e1cda0d2c0c107f637b48b8873b01421ad41e680710636168c3b481a101aa1a64118826481830304050812f0c9e1a94038846d037503060508511025d0286097865d01420ae455a40a18d7e02841fe86c90da21b3c29e866d1c8e07ba050c2b901422b1c35f841f0d9d02967cd86d081430ff41ec8071225a08a405080a5018222742d0833722be375421040c187fa02840528279045244b403885bf082a03040d284d3148906961fe912d014202940388229082a161c1ec869d243a0bc41d38424814b0ffc71040a187fa0ae405080cf07fe02941c092c91d15028615c83fd00e2372c1fd81a5014203c49648e8b104d0ff6097800d0572032c129866d1ece3e4c10643b58cda47d41d3834107430ff444c436b9ece1b3a164c3a706d501c618983a100e200340658253025e19b416443a18ede0e8409783b507b21d3a1dac671076a2914353818d01990e86097866d001a01c4065865d04a60b2615c8f670419086e1d3821b248648ea06fc2c9019901c640980df00e20fec3e3856f0dc22284211821b874e31943aa40df80e20fec3e383cd0a22037a038c07102ab19b4097407189da06ec13383a7102601c4217812f0bca291c17784a1053a0e842d383ff04360552288c26b04c913b6327812e849b003434786bf049a29f43c089b4869719a49fb88d2820f0f4432b810727ca1ab43528ec70cd213b43788403091e0d2c7dc80f123f913b61e88fa109d913c60f981fb102d078e0f18a4c89db22fc2d444db9b2e1a5c6f444d789ae136c5d444d789ae0d948ad8bb289af135c1ee854f1765135e0068a5109d60f7c2c3854f156e0d6426b84eb176601cc368827706e60ce401444eb89b62ea40068a5113d2096c82b8ab689af3ecc5d984d705722ea226bcbb3001a135c52844db801a456c5288bb309af052c55b43b38766135c544800d0296289226bd15b163e2c6426b8b1d0c5e44ec54444d785c20ece8ad8b1e85cb197413b8bb3157a194c17284d708921844129800d0cba09dc82b8a5685cb12bc006865d04ee3e843298b0f00960b9452489e117262c7c98c83590bb21ee435586ad0f024c145768181076616644b78a1724f9135e32e82771f42136c8f6897b030227bc26b8bb689b7003432e827714ad135e2ec878115e913560fd83ca899b077c18480090e8e11fa25acbdb13f24c440ab44af8ca64d7c77f4393974e462459442e5801a292413782531f420e4c4b7865d03020b921c9cfa1009609bc0068393163e2d1c32e8253149227848108aed10063e9c1f1893706e205dc1ab83ca8727198c5d9826f0d9a197434992bd17250ab635a82ac80170e4c00544a7872618720a7c393029d0e0e1c9838289470e4c66044818726416a23fc3930e41117e1c9904a88b30e4c3d3444187261bfa21ec3930df110ee1c98fba85c72d944e982ab15cd08b64f78bb9045a2ebc8cd8205065247745a882530fee04c4810837705c625ec5d38af502360214426422d977227bc8cd82050652059c12d897b20420ddc1718af5023602141e9875f174e2d445dc89ef026313a44c44089811204c4116442da486457a098c13106271974097413182620c4a18dc3cd07f61c9a098c2b9178206ec129800d02610c4e18992d704ee19b432e8bc520522f02189c1bb04a6003413b865d0263296c82b8ac2811302241168813011208b418981310c5e10b2060c0bf018222a2189c81305721102147c3fb062617c2116d15b173902268ad8089173902ae8a387368113022421d89e3015623d4098c277157e19b489d862d177d02ae13b866d0296117a044c43b22b610f422c80ab074e0222055c28f13e225f409891dd01561a645a9928316ed04c61e683fb2572490c09883a704590a3e1fd83cd0376094c13382752572490c147831b02620b2c82b867708bf2b2c5604131a4861ad46df864f1dfa162c1188130851f1cec14787371e5d116621e845908be06ec129847f0e2d117e4f88af708be47745e4835b09d5117e129930688b310f422c8af712fa117c240449b8c9e) (ReplayFast.packedGroup 6 0xe341ca840f04c22ccc868863682331a7414b811917fa31fc83187051fc647840ff81fb18aa42fc6354119817a033c77c8118829733746ac8cda823307e45fe8c7f18aa31ac17a90628227044c1d380d1069a0d0408c84dd022e120c3e186b50d724e9418a411981a2390a089c3a7069a1a7436f8db081e717540c140ed86b60dcc9869021023605dc1298d33176645ec4a486e1106d037606e82db065902ae022915b176d011609780ed01560554022800d0cba03cc1ee897e81e71b240798189023248640f740f387ba1df452040ab8376094c07980ab032d03ce0aa80f3259e1b42079cf370e6d02ae05580ed04ce032a055c5e500ce193ca0186b502260bcc33880f3246a222c6c880aa8227055410180ed05821b24022864f0bca06ec129860908921b444ea809f030a0532076c1a1034a04bc006814b036605d432780ed006610ba076c067025e068400681a5029606cc0c783d31f2205d435a85e504ea19cc4628ecf1116100c92086b1022619b433880cd040606b40768e8b02dd06b610f81cc831f052c097807f0342063c0c9806702ea3b3c39b86b508720f0450f4175808a02961b280a4829701141b28313025e06ec0a5866d1ece05d436841a5825e025e1e980971aee0d0c0d2864501060cc20d2c0971aee0d0c03f81a4812f0f4c03e8097066206960c580cc834301141b281a1014b4b2405241a183760684097866d1f6106861298197808a00341289021129505d636493b303de18b429e8bd0829701141b2833c820b16d40828432808b019c022814b07be4424097858704a9052e0a5819702ea0c4c7094175862604bc3368bb1025e018c24d8174832f065c367812f0c5a19b42754197825e19b4101414b862600340a581971e221afc95d88f51369065e0068a5513362aea0a5c045025e052c33992c9008a1b4446c853b044614020a5c6b50c9e4c72022c0cb04a600340a58197025e0684141800d1f4229542f2864f0196094c022862d0cda11244d28a35030a24fa0d0c3dd025e032c129800d00e2268c514893d14661fdc194837a832f032c12981a5035a065c35f81a0835b032c129905707ba2ad20d2c3dd0196094c0d29057154d0696038812f0196094c0a580631f42069438b80450d9619b450f82a1035a0e743168aac836700b400d940304f5069642e80ca829704bc32e8813001a1b24097866d029606240f78119242a46420c4c3dd06d5052e40983dd001a04bc3368a11154e0a8c27e923080cf019c0278189001a1b1c35d8fa114aa123426b4067809e09cc0278063001a1b0c0c4814b0d4a28b40338a6f1f4229549f289ab0652477412982dd0e6e0a8450f4067831200343618a3b0d8e2ecc0a580670bee197402b877283130624033804f00c61b1c35d81a50112135c28381b3037a18ac9f5877313a106f655a91a706b244ec89a85db0bba18540948121094506ce0c48067034a052c027869d014204ec1ee8973156a2bc40939112834b06240d98189009e06941a4869d0296193c98e81bb0d4a291c2c3825300c614ec2e380450e2d06960c480670d7606860dd8253035a065e903894c8313052c0c491dd0d86013c031814b0312193c7d0930500ce003434e825304de1cdc24d8449143e4c7428882a10a4a20242b18f470fe10626361804f00c64c143638bb30d762af49178bae829704bc0a5804f00c61b0c98286c7001a1aec0c48a6f14ba294c9298a3a831304bc5d981230312469c56b4189825e2ecc9178063025e065a0a5c04f1f42018c00686c30d8e2ecc982814b17d229548b78ae28297052c02786c300ce00340c48ab914a6280c1ac83492412265a0c4c6c3009e018c98286c717661aec03181a1031217648d341a180c600340d08a5c8297013c03186c30d8e2ecc006814b14ba294c0d0c7eb1475052e02780630d861b1c5d9814b032f2ae40c4cac50fd62a7a0a5c04f00c61b0c98286c71766019c35483590f7209cc2a88b3921a248241b983e3100e265c08d936d13ee088c0c788e480cf1b0c5ba814b009e019c7d08063001a1b1c35d807104ee06ec12986cf008a287c150839d0c5a354452a414b80ce1a949f24067809e018c00686c30d8e1aec0338bb3260a2924557922f171104ee2c381b880cf01c413b86bb0d9e1b1c361865d03dd013e033804f1c890416273845480cf019c3618abc80cf1b0c0338ba6810f021c8af40a18d520282069c0872475019e069835902961b0c3638bb3009e1a945ba8b5100ce11242288baf0276147430682532125019e3618b510d8e2ecc3528189176e019c5dc84e9068e2ebc0828af51c5e47b44bd41059e6a4f944f740678d861b1c8f6897b1c5e2bd40828067175d04162c186c70d860bb408282e480cf3e4c59490a707ca019c4f741898d86062432e8bb883131b0c5a886a723da25ec08f82a70f59052e06986c30d8e2ecc027930516ea2af41ac852102772d442248451175e1cdc3dc8bb68247174c2ec8be281a71b0c3dd40a18dd6396a027c6c301a62dd436180a101a6013c5d786c717664fd491486c301a6013c5d7800d003a2af41ac86c717661aec28c904881cf1fac044404f8d86034c55e800d003a415c12986c30d8e034c5d9800d0142039c02786a5013e1fac0448e050916176431e82a1003a14ec353860d0c16118c22d86e10dc615d42bd86ed0b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x6a40a64015800e03f400a811b0046000c6538cad17ee313c6558ed30e0a00dc483851f196a11ec65785cd0dde32da01bc69f0d3a030200ac007023603f4011869f0d3a00dc62b80c10006314c1838bef007a315c359801508f6316c30b83ef1766035c11e8e76806f001c07e80230072000c35a86b30d7201546648bff19d23b4c3828fe31fb2024402b89070a3e33bc23d816b006e01cc3688bb28123046c34f869d0c26189c802847b197e05bc18e938501ea02446784055800e046c07e80230d3e1a7402a80c18c4e11ec75c4055800e03f401c86b50d661adc35c8057120e005423d816b006e01145d940378c2e18546018cf5190a14743ac8fa4802b046c011848502de133c07a80b48013000c0048c5318fa2f84653400981c63b4c38587470012312c8cb8c78800f03f400386b30d6a1ae49058056800f03f401c80030dba1ad435986b70222133c23d84710522001c0ad8165002a2fec6698c5318fa329c070919719921bbc2e4805519a9005601c80fd0222133c23d84710522001c0b2815b0c261b7435a86b30d6e00546048bf3006e1bbc2e48c0b00ab4fd405285af0c5e2e9a01bcbf717de071c5ff4015807203f408884cf08f611c4148800702ca056c02a86130046094c35180e31da61c14385870d1fb21d1c3b5801505a603dc08b8241063a0b9c01b810902a20304377838881831b7435986b70d7203020a8cc89094a30ac0d58c72822f038c6528c5118f619940ee801121b103de169802300061b7436f86b30d6e1b6c35c82a1060a401417e832d196a31e4078840919561d2c060c5c906ee007200ac0e302ca056c02a86b50d661adc35c85cf04f603dc11a81a70cca32d46278c790e8616ac00e80a506ca4a62003c61300061b7435a86df0d661adc35c8bed187230fc61a8d2b00820c1c38287071fb21c4c3a49005213e30dc11a8015063a001c7f280c111020e7c6218ced0966011c73c845307ba48dc87b4007800630e416982e7000e33b41de8c4281fb00e400186dd0dbe1b6c07e8667181a335c0208117103e349c38287070e260e9c7f1800319ae056c63182911972059464680e3232e33cc0ee86b702a242fc07d8c7501ee06fc83681a7185a1c6c662411781fa11ec19c8d0e81fb00e436e86df0db630342428169103e03f40b18c6281fb340407e8291197103f60018cd701c64c0c38285cd1a223f8c07e84e30dde33ca088c69f0d3a1fba01cc03900061ad436f86db0d722ff466d8111047e4e9423b8cdd022e184c26983210cf2060c3e691cf05f9060e5fe8003198e038c34f86db19be192c1738c1f0076188208bccdb08ee33740018cc70d6a1adc3e9843719be4ef43c481138e1e3b4a088c0030539035e18388571a4d00e6001829d0226134c35a869f0db61ae411f832100723f9417380d70c96045c33c40d7889223cc2a8848480730c8411f811300061b7435a86df0d661adc36d86b90306035c13d8881096e00e46638bfd183e32f415882d70222069c0c2c0450ea5035e22480030d461b7c35b86db05a6075417e91cf03ca0114242861308ae14ec6738daf01ae000c35986b709ea0ef42138cc717fa337460f8d2b00821c14383870d0efe1c4c3cf846f012618cc31a84cb023e00920c1c28d022f184c0018cc717fa337466f8041116d044e00186dd0d6a1b7c36d86b9053a188c449823f0226307c6638bfd19ce34ac483870708f61c4c671851f056212dc169906919da473c66f4113847e1ad435c8fe504c642da021c041007e325a001c0430006008c67340438006020436d869f0106192c36f86a31d8e008c03e86b305260a5465c8c0d198a30b440e83a5082e010a052cf9b175d000e00184dd0d6e011400184d90006137c052853b0006034436e86a10aea045c24184490cea19a43598bb30d6e4c140c18e230a42241a052c00301a2137408b84868007000c2a888e311fe044c36e8943066a3842001c11302aa000c1f186b3064a0612035c25b0bad000e05289611bf6044c34e894301de035c37885a90aae045c18b82970d6a1acc35c86a30dbe000c035816302b641cc4338d35078a19b40878c131ae6172c61885b3066501ae0528dfb0d66044c4b086b90d3a0a5c08b86f10b52155c4a180d700060a4c07783170d6e0c94035811b1a6a1fc407488090816479c83087070e26046c3ff83ed07d612040c79197189631740c48c10831f31e46598c190313139487a406b814a37ec08989610d3a0a5c08b86f10b52155c4a180d700060a4c0358c2f186a2fb408cd197187901ae0528dfb0226258435a869d052e045c37885a90aae250c06b80030d6e05a44338487091211c4285400399b231fc5fe8ce1023231540b6919700061f9c0358cdc82331b7436f86db20e61cd463589530561029608983250d661adc08c8293052a02941f18045030b102c59441838d6a1acc5d741558d6e0112052c6b50d6e029434e86a30dbe1acc35b82970de207fc45f81fb0b4e4c140aa818317ea313463b8be1191d060e0c18bef17e21ef45fb4183807e01bc3828fd90306318c627830f046e47041f7909f02ea316c30985fd0e1231620c1c03f00de1c147ec828518f232e463380e120b205d42fd838a82eb1ad43598b0507ca2cca0aac6b50d662ffc6798c8118ae31b46558c9501c2418c01f82370e0e1c3482c87030f3e) (ReplayFast.packedGroup 6 0x326c6678c2718860b6c3a9409d80aa000c0d380691936333c613905f208642b2034c6dd0d6a1b7c35b84370f8a142c04e4039800e008419086dd0d6a1b7c35b8069180a10dc3e687c50a1600e404ec83511ae075a034c00900062fec00a847709a6008c36e806901e21c7c97c850301aa069c16985ab044e2fcc2e486f704022ffa034c7c308ee300c0038bf500062fec0108beb0072069c85687151ffe0a049de403997ea000c5fd8beb05b61b6c36f83010d6a1adc6e286b30d721f2c065875317d9005600380030dbe1b6c010801509a600cc01c830105f203c4034409197ea17f460040698d3a1a8c36f86f10cda123c8fc4039804200cc01c866d1eed00e60048023002a1a7437886b50d661adc0228021006619b419084d30a76001c27080030dba1a8c36f86b9053e00e407880d5148a123c0fc85510e560e4c0874039806e1acc35b804513dd00de00182d9183a305c16a8c1a80670c842698009000e000c35a86df0d661adc36d86790c7201143b0828d05f2007c500907705b230740308c16802b16fc26880210dde0054004866d00061b7c0118021064220a421085bf09a2163429d800709c21a8c36d829f02d20244019830105f221dc078845711c100ce35c86b30d6e1ad435186df008a19b47bb83c3021e16d45ed8157149a27e41858bd2802b0c84004800700061ad434f86a30dbe1acc35b86db0cf20a7c022876117660be41e1864b1402005447982d918410086003804c80130084606800708fa00e40018cd71a4e1c143bf80090dde11ec680847d19f210a468884cb08d100862698d0f181a00240038021006e00ca023c0f510bd00ce0018cd71946121468080e3007e422438287070efe3f8c7ec8713277a25dc6838cb9277600cc0594037804230340048007000611dc66b8ca30072038c84487050e0e3f8c7ec871312ee32e40198cc5209a18e44494033863e328c0018cd70dbe1b6c123803301ea03c46468301185a41ac85681ab18e900ce0408ef9067e318c85f8c7480433034004800700061b7436f86db0c2600dc23b866719ae00e407190890e0e1c2c3a487471f7e11d46838021084e00cc40f851f08a612cc61680f1013a41dc6e6885305f100ce0198d070dba1adc35c86a11a2a069c0238c2d0faa06fc6468c750af624bc0ed8d11237208047444037800e184c004848500060a643e187768013303401b8009000e000c14f816b0006335c679803f0a761b7436f86b30d6e1b6c35c8421191a077c204816900d2207c0d386d30fe100de0038ca28013001c6518c0d0182340401f80370182184c001869f0d3a031466b8cf30c4e038c18480090642422405c80f50e0a34443bf83b9277a341a062c0c1090902e60f680b8818300dc003800308ee4e4414c40b38166331205cc4cb090102ce31c904c812b000c0718055056a0ce461c40378d3a00dc378406197d6413460d40558006038c06c8c1c809b000c14c40378d3e1a7436d80370102020c062864b1c6500de268803701ea170428140378006335c60680071946038c01b8039191a4224386876b0532000c66b8cf308120c2435186df23a2402406e8cc505a630b418c881901e207cc1e2404384b628b201cc043180201345fa403788ee001c6518cf31a02002441485c11d910026606803f0006335c18486dd0d6a1b7c35b86db191a077c00484c71a0e1f3421b8c2d0a1602cc40f4009981a000c66b80e30901001e00186b50d3e1a7436d86b90072001c02c84770f8a0a443138155001201d41ed864b05a60aec01b8d011a0e303466b8cb900c2131c071830700aa1bc46798829191a077c204843a80ab00e400382910d3a1a7c02c84770c4e055435c86b5001201d43e286db07b6192c15d8037181a0b9c6168cb90006335c1838d011a0e131c37788151a2232340f0827e806f0b9c2698449120e1ae435a86b300ae1b7436f926d23ca190c0fb4009800e11dc01c82910d661a7434f862702aa2ecc26986a30dbe19e419181b7001200dc30b801519d500de003803905221a7434f84770c4e1acc004815517661a8c36f84d30cf206dc1918cab002b0e9c06040098072001c148869d0d3e11dc31384d30cf20c8c37886a30dbe06dc05f8c0d19e6140c0018cd701c6016423b8d010f8a341c26380610d6a1b7c35b86db0d7217049d484db191a069c26640078d6e011401c8037002a001c07e86b50d3e1a7435986b900aa11ec0b1816b0c4e015c4838bb3024e01ec00491e680ab00e41d3801507c6001c08d80fd0dba1ad435186df0d661adc36d805503de0ecc55783e515da115c05c80f70789015607e8485099e00e400a80070236008c12986b50d661ae402a8095176601ec084d05700ad03de49492e480f71ad4359807a81831ad43598b0d0c5205d456b409587c6024636e869d0dbe19dc378839f043e03c40f981d080ab015412986b30d6e1ae40749057128901561d383e30dba1b7c35986b70db61ae40d381270fe203a42eb84f907ca288405c866d13d602aa01bc2910071005601c8291000e03f40118039002a00dc0af816300061b7436f907316d201546648ce919de320463680e303521bd202ad0730dba1ad435986b70d7207f444f8323016e173c04a80f105a60544609814c806f057c0b180230dba1b7c35986b717e62ffc60481fd20e60c8c5b48bf1012a)) (q (ReplayFast.packedGroup 6 0x594003803d188a0ce4684403d801e0e9c001803f002a002433e936f0d6a1acc35c815516661d44516403b8006002414c8155000e010c01d82530d6e1ad435986b906ee292452691e306c500ee003803f0002005400486b700760114129803d0d661ad402c805520ae2b5a02cc6b70d6a1acc35c833906c5015682287510cfa32cc82b80d680871b7484e403f800e00fc021404d829e1032021c6b30d6a2b8c02a8ad4807f000c004936f0d72415c52a400f8006002414e4001800200fc00740018002001c244403f82d62ff2007c00f000e301c0048bf700be00541838bf30706302c0008003053a12241d3816317de1bbc5ff87f3071e2a3a007c015000e003c6034001800e301c00a8001001f19f460640018076003c5f58007180e1ad435b804304c600042588dc51b463012000c6df00061b6c0078007180e0054075803b17d6016401f800917ee0c1c19787650e26010c17e876d012613040008c050c26473a021c6b90d6a1adc9d4403f8d6a0b4c16b86bd17f1003e606800f000e301c3e68c05007600540048bf7060e03ac35a86b70cfa0cbc3b387d31ffe10d460186172779003e3e6803b00b21ad436d86b905a60f6c01d82530892001c60380150d6a1acc606867d001e2fa486b8be4807700240264015802a001c0018bfb0012329c0018cd12056331c0b4815b02ca334c6298c7d232e0774205875a802b000c61c8155002a1acc35c86b7000e000c5fd8009194e40ac19c8cd3198e058c1d38c530fe2465c20540338d6a1acc35b85d7171100560aa8007000633445fd8009194e40ac25682c50d66069c830870b0e8e00545958acf08160fb41078410802b000c66381a7007a005462991970672334c0b58c7d08164f0200ac00302c6057c66985b318f900260048007000600cc668801500760b543b08cc28077000c00380090066342c03082910dbe1b6c786806a8067000c00380332056002401d8061007e1d8435a86b30d7200dc034805702aa2ecc021905700f5010e0aa86b90d6a1acc02b805b000620e412d901517ca19f465d81550d661ad435c805704b62f941908bb300fa1b7434e807b074e05040218bd321a2139c1f6885880d3000c66b8ca305aa331201fc03b0006001c019902b00121b7c36d8069080e1d8417c806b19ae328c662803f060a3054823876680d300243b0800300121b7c36d803b05f201ac0198ca3000e40ac82f8705203a01a2035c6b50d660554500406980061a7466b8ca3198a41d40e08639075a0c845de840480c300ec001829e80871ad435986b900862cca01dc23f00120bba019c03305222ff2019c009181a055435986b500062fec0038c070cfa2f9435c86df0db62fd47868be6801300246068003000e00ec01980090c261b7c36d8d0b0c4634042418ce70522018201dc6230006001c034902b051200cc00486130d6a1ae46858d010906130c9d28729194600fc69387050e0e1dfc38193bd1a0e1f3401d8cc500da41347e0826080d3002460640618602328c3e6803f1a4e341c8469070806700240018cd6801300cc00180090522331a019c033000600245fd800719a2184c64988390e1a1e7c0304033800600245fd800719a2039430986df0d661adc36d8623199a120c24384c30a7600cc1488729192620e401f87050e0e351c3bf87130e06333c23587cd08623074180803b006e098412f8093011e18bc9098152807719247bb40338006331c004c613000e0024019867d0c4633840038cfb0906000c81586b50dbe1b6c1488015007e417c6a387071a061c4c26c84370f9a30a418090ad034e14b401d91528067184c00480070066018631a863100ab0f74256836480671dd40894015993a0a446704009800e301c33e86130d6e00240228c09000e301c33e80030d6a1b7c35986db0d7218d45f287a90efe2ff41488bf501222f9c23c830118061f349de8c048013008c00386dd0d661adc29d848708e64fd46c588ff05160352003c00700060a640048015272200ca01cc62903d1008628f90328013005400380210642002460480550072341202ac00319a6327c35a86df0d6e1b6c21b87cd277601a42858301185600ee06580b8807300540048c090006334c0038c9f007e11dc67e8021116e184c019400988ee000c01c80610f86002403580e1012a31f2004c0070076002423b80150e3e1f0c030803900420c840118055007e349c04e870b0e8e1bf40d380f103863214279937919d61f5c67f405581c6069c078805b08ee0c840118c99098e027401e8c33038631dc76984cd0e1632543a387d726f2328201dc7c300c200e4003847700420c8402a806b0166326460b803b013902ce36d80030dbe0c0435a86b71b8a1f0c19086b30d7200fc69387070e26027461282db215a069c3e580cb0ea6310204ec281116d01ae00380210642000c6668c93007e0a046a340618072001c004847700420c8400a802300060184078871f0f9a069c64d8ccf007e349c385874709a6140c06a85ab044e07648dc8c8680c31ad435b8dc50072001c010832100061b7c35986db0d720c0404e87cb019602cc9dd80611926307461c8a1707ea01ac3a940618c72001c36d80030dbe0c040608c170c920182060c007019600543ef80b98c721acc35b86b9209a0b6c3a98649186d02ce36d80030dbe0c0435986b70d72) (q (ReplayFast.packedGroup 6 0x1141ee807b86fa0d92037c575011101b68df808880d70c9c9b8406987ba0114168836480c31b843fe81ae80bf0e9c069405d8ffa409a02dc6e1043901568ad8b2910f20154591805b00ba09dc1b2814505a101760228b2880b72ca402a805987ba2c8a02ac00d144e2ca4022810b04b1013603180888003000409d4047800206e2021c001039500a6000802880830004978403f8002364201ec00111f100ee0008572806f00044b5401980023a7a00ac0011f69004e00085bc801f0004373400b80021ac2004c0b115c6411456b4007800227641c3400587a2367c1e3835702ee04041b840038196094c364800d0006184c17081092275000e13b866d07ba0034534927b019500060078001000e1a7c34e800b0c4e00142c680030dba1ad435186df0d661adc36d86b90d42002427d890500260f14022865d002a203c335857b0f22022421080730032201c7b18a3b16be27d454f401980261a7435980070d3e002c31386b7008a2ecc6758cab0c2e33ca00ac0050002002427d890509fe1974143891e80271bbc002400f8002000c9a1800503f6000403f84ff11a5002e35b80010012000c36f86b30db6011433182ef0ec2007c11f82f920ee00dc4f740078006003c5fd8005000219ec36d868d00161bbc5f78bff0fce2fdc14e837f0ece3fec5f981f5125205940038bf8801f0014000867b00061b6c007800908ee1bbc0098ce91996316433380e30046465c8308cad0e1a0c843b587911ff6320a009c00f0006004c62980050dde3324020806f0e0a3f8c7ec87e7194e138c00880ae8027010400286ef01c64224386800f001211ec3f3876b000213fc002867b002632e465580231ff6005463c40138082000433d8d6f01c6004c631919719e5004e000879f0856004a00ac1f511a5004e16980030d6a1adc35c805d0531003e00080032686002e00281ff00021b7435084ff09f60d2a003c1c517d90016005800f0012000433d800309fe001423e801319aa33dc69587050e1a3f8c3b5800718c205a40b58c4726b6322a003c00319aa001c6788ffb02c2322a009c47d08f619ec0b1816902d600540098ed300461c2c386876b0f3e10ac00c8c5b190a3fec67583231cda07e43d58c7080333b4c80a870501c6016c26585f50b9a313c62581e11aae1d8462840138dba1b7c36d8d0119f2318c009881e802b000c6658ccd18a630e4009c4cb0025001634e86f1000a142400286b70002002427d84f709fe003c00186b30d720064687801d115634046888cd7000e02d40718c63191a17342d78741002a012a00cc0050012000427b84ff001e008c05b80b5064639b40fc803b18be34346448cfd0032418a01dc005090a000400486dd0d6a1adc6e284fb09c21b7c35986b9013e05bc3e592c103a500662e68704800b003c0048001000611dc00291e10646006462c866719ee332c0f5802301c639b486c81f9020631ba00cc4fb0d6a1acc35b80191a1e029404f8451006701145ba401980060c8c35084f709f613fc36e8023016a39b40ec81f90aee3dac00c8cd519a631f46348ccf0b5e156200cc6dd0d4215dc7b580411a561c343cf842b0032343468284c9094e1f9c65a40198d6e13ec36e86b50d661ae4052801d013e11442fc836500e62abc40791a6800b0004001800908ee13fc005800f0cf6001c0028cd519ee33c4695870d0ed63fec0af8c8a800f441405b4005800219ec004800f001613fc27d8005000e057c6404007800219ec004800f001613fc27d8005000e002c00c815f1919006600780010006002c00c815f18f9006602081ed01c60c2469584810e1a13243cf842b02be3efc643400788ee057c641400588ee000c07080050cce332c01180b720c233a49dc870c800b000c0028cd31a1e008c69580b70e1a4ee4677400580061b7436f86b70db61ae42d78005125e012c526870b024e1d1c003815b1872102440f8c3d004602da005c00f0012000400c8ce5006631fc27d800b19c616bc35c8a4d0d6e012c67186b50d66029404f83392561002e27f8003198e016c33d847b19ce337401184cb016e002c66c40338002002400c803303e203d436e86df09f608cc0ac929111a500ce00186df0db610746d280f509ee011c11085c30fc100666728c55001e0024000869f0d3a1a8c35c86a1006614ec27b817302e213fc15a8c1f12061c147f190bf18d6167c23380191cd619840cc40338012003c671847b08fa052a007c0091816003c604833917da000435a86b30d6e13ec0528bfd02ca2fcc2d78365174d00569368742801f302c0078bef03d6002423d847d18063004265809b0f0a3e0c984863b17d9003e5fe816302b6302419c8bec801300040019342800f078410940018006001c00480150002016c815803f001e41843828fe30f4200ec102816502d6057c01e8327006601540218c5d009a3182021c0032056010c9c280591889010e0218cb680b307ac2cb40559a12317c68684c503d61162019c03b002a00fc01e832902aa00cc10280030d6627bc55e910715ea465404b85691aed00ce00380090002003c01d816502be005401f803d0652000c0aa80550ab607d435b86df0d661b6c35c805909be19dc10f882d00661d4c05589eb05f90166003800f007605ac0454055800640ac61a8c2f0dde0462021d197081900f6007803b02d6) (ReplayFast.packedGroup 6 0x6ec32e80270bb23e84378804f095e073c9b7829d1bba04fa0a1c65d019e244408a413f809e1a9c29b816901f9045620180cf139a07ec76040fd8d4e14c402740f78cd603dc7364075833e3d2408a807481ef03dc006810707a21f0207bc65d1f4200340c080c122b603160e780d903124a1c0c140c1801a456c25781890306058490a81728147198c8ad82e480f70eec4af40759f3a002a00ac01505dd01c68ad80710cba009a038cf9700ea01ec05181cf01820d6c038922d016d01c603d80c1001a028c03a866303763e8433d80710286037407086c106b607948109339220e082c10383991e9608ec9d887668183003403a818c814701ec03a86630376176431c800d014606e431e40a3895e198c0dd85d9001a0d6c06086c1018a028c17240c58cc634cc0dd40c18f0202da051c0e503ca146c34d407b80ea003433181bb01fa030406283590346073c25782e5089602e203ac00d0c7206740e786630376176432a83450d1a13fc03a829904a6028c1ef86e504da098c3008603004620fc03d81aa814718e400784db0b0616247e08603027e40840d54075801a01d43268655004e028c07b80fd014a06341af83b70dc640b2051c07503d2073c05181a306b607a491681ce83474a1c06040a38caa1b8c13e86630376031405b86c101460d6c70b8663037602dc36083ce814703141ad80b702860e5a03ac00d03d2073c33187610cd646d432e80270146389403a8325069e06340d180dd0286102a0d1c25b250e4c44060418d81ee03f4052918b01fd01d633187610cd646d40518e2503d20a3432e8027006a00b400f81bb0d1a248c83b92a111a6068c0e381cf00ea02c412d818d026d01d603a8ec31bb2032c09f84510f6602e20d1c1e90cc619ac8da828d005a1d840518e252542234c0e7865d004e06ec0d18cb1038f009c0068663037606e495e41a3839e00340528137016e063691187eb0a0a063404440a38cc619ac1468035006200b400f876101460d1493885ba81470034331876103d2073c335828d0cba007c05181a30bd2072403380150a0a009c03981c6839306e40d581c51c0d071e0e380cb018a29ac05c41c78cc635140dd41a38cc619ac146824b0cba009c12481bb03d2073c0d18e7b0112450c3f581c68347198c3b0866b051a19740f481cf001a07ac1f093db0112007c0518035095607240ed80310346003c01386eb0a963bdc22481550a5e0d6c0bd81ed1ce608140a18e2c83db073c1ad817b21ae39cc058910701b907ae331866b051a1bac1a78379005a0b2446941e98cc6194c5878f5883cb029489a80b683bf3f040e741dda4a6009a0edc09b250e04020ecc12f04b604da0ebc40311a5075644b808883a34d4c0dd4003800622120e7c003175d002600180088247000c09141cb800612d2076c00301d9072600183a8838f000c17141c580060fd20e1c003045903a600180e88383000c19940b1800602c20a1c00302850196001806482bb000c0ae41bf80061f6a0dec003101106ee0018bb28373000c53b41b780062f9a0d9c0030ac506b6001920e8357000c87b413f800604fa012c003004906a60018694834b000c98241a18006352a0cbc00307e1064600187f0831f000c4de4189800620ba0c1c00310a905d600187d882e7000c3ee4171800624220b7c0031219059600188ec82c7000c47341618006233a0afc0031119056e001854082b3000c5dc415780062af20aac00315e9054e0018ba682a3000c52b414f80062b920a5c003165505160018b3a8283000c5a3413b80062a7a09bc00313a504be0018a3a8233000c5a8411780062c4a089c00316cd04460018b58821f000c451410b8006258a084c0031309040e00189988203000c49a40ff800628b207ec003144103de0018a1881eb000c52440f180062a42075c003155d039600189e081c7000c50240e1800627e206ec003139d0366001880a81af000c5ee40d580062b3a065c00315cd031600189c68183000c54340b980062bb205bc003138102d60018ae28167000c4ae40af8006256a055c00313dd029600189aa813f000c4a2409d800625ea04dc00312ad0266001896e812b000c5ca40938006232a047c17702f636cc044407180060d649168bae80d31f94162405990d20d82013cbb700070c4c04780270196094c049807100d2000c02c894f15aa26e451e8a968127024c0138071019609bc0018253001a01a41548a108127009c1e8812f0ca20b04934812f00e2009c065826f000601a433692c909fa1b3a048c191011101162868088804f04bc022839101220114047831300e201a4097800d01264b24368853b170a04f433686a70d561abc2878027041a12ec37182530c96010c40c848713660a62049c84f0089024604780690122100c96486d10a7601141e9932b025e1624423813d251e0332048c045011e01a41e9812f25921b4429d8e7120821abc2878461026e0f0a047c07103920112045c74d088101fe2a88a6c80f7415c81080fe80eb415c81089ac8077002c6c081cf08860f440e782c1007501a602280750a1a143c35580690ad60f743288303013101d603f806900ea032c1ef80450ad60d942a9865100f60c4415f82cf09de37ec17c407f80d201d406583df103a19440974075801a17dc129856b00fe008c03a85d10c0101fe034826304da)))) (q (q (ReplayFast.packedGroup 6 0x63c03e80410302001c9c480b106aa3dbc07780cf078a0734150803d0106043421740cf802e0f4c020817d03020b1c0c7806702ee41ac320855e816327dc1e98ec7002e01040c083fb01bd025e911809701e10206040842e812f073c0dd80c7208a025c05887590149031e05a8a55036e415a04bc039268a16c47a6409181ae03848288a4c81130f4c020817d002e063c006855d0b1a019c8b88181000e01540e18150810706ec003800d039e00c491180b7016202d47a380f080fb005c1e980410cda0602038c043001d018e07881310275013e8228158802f01f40388017009e163404b817700c60e1408c407180fa020c027810708060fec1f18097001a006406781cf05a60f4c1d68071087e018c0444071800e12fc038813d022902261e9932b080220a42c48403012e18e421f804500ea4e6c92e848280fb041c041804f0b1a100c20080cf012e001c1e9813500c6010c038807d03a6081410f816f115616da03ec07d0329013e027808387a6442408384011c91013e04b8007019e0f4c091813500c6010c04480c70122013c0419259061904d60e7813382b204640a9803308a24a52091c0cf039e025c0ea925302310456091805502b2058c0ab811902a6102c274832b20ae1034108823903c21c8a083c1150542025c06781cf07a604cc0318043078a1abc0834133839e0a84091cdef0926046208ac0cf039e025c2ea83d3078e0f0c0bb818b00c61abc35486f11bda163489490dd028220ac21f4097812e009a083d25b00e903f68bd81ba819f033c1fc802726a603e60dd80f78fd60462067c3d30086206a063c063008601ea004c1cf00fe00340bc800900ae00e40db80c6801305e400681bb0012029403f81cf01ee1dcc1df80ce801305e403f9135001103de09b9185025d03ce2498026811b02dc046813a81cf01fc81940d1a26a02d203fc11b00fd033e07a90510129031e92580b4818b00fc03740c3864a0d141a0815c8183011401f8532815b00fc022858d023e14ec0638531273601d2053c5570b15028e2ab84a8811315dc044407b8af2022203ac57b011101ce2d3808880e31694044406383260222027c5130111010e2c18088807f160404440358afe0222015c007051d006601a80270056073c7e0804f0d8e001c52a812f0086293401a802707a2062424584930112018c00e849f01fe250404f84452512160c05386af00320bac15e803f02720dd2031c12f006a009c24980890916010c526800714aa2c4446f809f093e163407f805384124dda027c00714aa04bc01a80270056073c02b80f2808704bc01a802700c6022424981df0057074432b812f000e295401a802707a22d8c07a826f0086293427487eb0112381495e848b0542029c39f82ff00a602140154043806a009c01bc06301cd00d6336865107a201e4018c12f0376001c52a81cf00ae48a424e81ab101a2932017c989020100b60e08003149900161b6819104123e9c20883e3064a001415082c1004e4af40dd9353019d00ae6cc935d039d007e89a813a803704bc1fb8136800f001c0384015801a04dc0658dd9025d001e00a800703cd005600d80151f42152c027401b800e198c3348866802b3e84003865d030200b4334868d003e005430d8296802b001c016868d06a2198c00d86af002a0da41b38fa10cba0604006802b1f5a0a6c017816d1f7a234c06080c4805f003425b84af239900ae003865d001a00b4346835100360d9c3fa86ad06ae1abc331919922b606ec09180c511a600ac08a85a700e61b940998160805b456c003865d00360d9c3fa86e3022a194c33186af002a19ac7d08181001a031434488d30cc600340c3829911324e9407c816b0911007e003868d0cd619741fd869922e20d4c39d84f08037001c32e801f0fea198c1778fa103020034016801b0dc21b8c7638e9d13b60f0c03a866912c21bbc0cc85751b1a010c7348482803700b4003865d003e1fd4331800d0cd21a34018801b005e031409a86d50016010c241852908c900c61a889610056100c26a402d800e197400f87f50cd63e840c086531f720d44060802b03ae13c41e5401f803e194c587401f800e198c0218035003e120c69284648057075c3784007800e198c32e802b05de0d9c343802d08060f54056402d8cc60bbc016868b2542234a015cfa10056001c32e86630ec20034354804f0d8612bc06280310dc604541e184011cd900c6003865d0d86009c00686630ec21aa40158fa1009e12bc0e786a7030219ac14691b5006200dc372868b1d2e152c08d80fd03ca0a7c22490a7074500de08a83c927b6067a015c6550cd60f4400386630d161d848da82f8800f003407b80c3017a034420180070cba0f4401b8107005601ec05189f703161abc35486ad078e0a84345813f019e009a09fc6d508f611f414c84471a25033e8a181ce8147001c07b80a30d160f4432a84030cba041c05e86631b2e0a8409f91f3019d04fe33186e90a92033e0dd8027024618f2051cfa101ee100c003803700ce1bc42d3858a800f456c07b868b0d0e3e8432e8181085a100c05e80cf018600340a186e5027e07d40f986e903fe46cc00384af01460ab481f40078cc603dc345840302861b9432e88a1027e1ba403980bd0186033c0f981bb004e176414c8e5507961abc1ab800702c3069434d413f8cc6) (q (ReplayFast.packedGroup 6 0x44d40de8185032213a4040802e8017021c015809d02aa010c01380f9004616340aa8043004e024c2c383d300821b1c2f1811909263d8c2b08505031e05940bb800b028e222c22e8e9080470554021807d009e00c40dd86c7023a008c031403182aa010c07b80268047008c3f4815e805700ac0028031007a013c055832900a9013e0038158807b00ac2d58005034e001c01e804f09d200d40cb404f834e00ac2d58683007b001c0ae4035965e045a018c00d02a2055c0a9800d000a00ac1ac81a7000e00c41b981bd030a064401a898923361384102909c8063069c015803d000a16142a38e1506b20dcc08d804f01b202d405f8030809f046c2c2928710e6073a01ec005000e044c09b801f022e26248cd84e1276900c62a38585268e1a9c787402b80be055200cc06101e628aa00bc3a700b1003e01f8045015a01ba002c02b02aa127c0138005001e003400c8017000e034200bc00d0032005c018804f226a04ec01e800d009a07048fd805302ee1634036404f801a006489a80f0801f0014013811b002e003400c80070232003c0ac815302ae027402a84e90a96415c10480c104a6104424992d3064a38e4224808500b614e201dc11b0a960302007c11b002e0f44026880d0926195c0e78def054216142a393471c2a1abc2274005801e0012018d1350135001600b804d005a003400c8031000a005c04e4031801a006489a8156801f009c0078017014e0f44018881b039d00b6006802c8063001c099400f802e003400c8027001e195c0e79253003f01c400f400f87a2009c007803b006100f6249800d0ff2006201ac007001a06f401a81be8077124c7e087eb011900c60038113006a04ea015c2d3000e0034328815500320f44015803b006216ac025800e80631944018800d003219b401e81cf009e00e404b404f8ca200c400680190056001c08181450736025201dc6510062003400c866d0376028400380c904a6013c01d81ce8123181c0484097801a00640e7875104a6465406483250186025c89a813b0eae035204bc0030eae01c2015c65121fe00aa00ec11b001a04f400e809320660552049c043002e0602046c1d1039d02264a481ba81030db489a8b2f032101c60a081270215015e2fb8a55014a01c402b87e880e30eb4203866d031a009a031c0170062060403886f106de100427a40438082193c0184035801a054401a80630086073a031c3590042020403192090215018e01a85ab20ae096c0314081806a16ac0108099076605040b3806380960772021d05704a61b84021802700c605042498e0501f9018e1ac8507012d012e02a8043039e008402581ad012a06a48f2404b8042018c0858141026e48f41cd80ca804b00840258003004a4792031c02100f219b403180b080f3040493780e480c7095c12e8253004218e433681bb007248a43b9886b089a009404c8093006a0d7421e875d056648fc05c8271025501868ee8253145602ec51b4043810e0adc009804300c5014604d80d501d2023491540438336055401ec0a10075004e2c28035007a010c0c7801280871b8400685e50042019c15680b30322045c0a7807900a215b406e4013810e00f42c28067006a004c0108043007602bc09380b88077179401d85df0429010e2f2837306ee0d5c129803b0152104c05c4013810e1b8400685e50042161403382ad00a2004c0898103035a15b40714013804200342c286e10bca019c15680130de20f8c86880210202039490a80b68027008402880350b0a179437286e10b1a004c2ae848b05e60a840218137020203940d987e324d9010e3708590807b00340cd8150804302242c38589001a1b940038067019e008407a83b30096025406387fd00c200f2010c0430b0e1b8401880bd001a022400390ab004e19b40dd802103c6035c1298607010100862c380430b12003405e80892156009c33681bb019e001c43a801d2042008412991dd039e48a49fa40cf8dc200c40aa40cda066008408d877b0979031e02584e90129022600686e100621b9409780cb022e4084129808924ee04ea044c0430b0e1624006812f0dc200c40658117000e044c0338141206604a41ad8111017a1b9409b808921a2466c0e787fd01da16cc0829172817b16342c480670de20f8c0068007017a1b8401886e502a205540d78054817b01540ac90d1015502d672180cd03761fac01340978f7203f2020c0070082073c03e808704b6005c0c08097016a19b4058d0450375025e0e7807d250e021e006815080e302f410c818b1ca5010600681cf002e001c063801707a601040e7808700e206ac91480918cda06ea038c07d039e096c82b807101d5022609781d906e1021e00b82d08083001c32c8040810700340f24081a3ba073a03ec017015501c612d9057027611444b4403da1a20392018c3d300e2005c0be818f00fa0f4c02081810112122c01886ad0c960a8401e8083002e0f4c02081810112122c01886ad0c960da4040403d82fa019c3b79170806300c401e8087002e0f4c020818100620a840be818f00fa003400386470106018c04b8091056e03fa04bc2b714a902462c882b70149018e05b80b500c60352018c0890916005c0be818f00fa06ec1e98041001a060400382f30c9635ac1e183c9039e17441f18177012200c404b855e807b0f4c763801702fa) (ReplayFast.packedGroup 5 0x163408f9377040a002c00180cc8017013c00280010b5600242c69377040a047c274808700ce007400180210002019c02783f300ee0392004c0210002013c2748005010e0d6c0338373023600240bb807b091638e404281cd040a1ff42064009800a0004043806700ba013a001c17700b900060038159001200040bc8152800300240008003004e002c0e7801324a60132009c11700260084002800d025e004c1ef813b07ca0b0c8834013809a0014085817b16d604ea005c119004e00dc0e84003801a001400482d30002009c526811102e205bc81990210092094c005800d149a0014819814b0222002400080270baa44a401d8003004a0f7c40283e501a9002e0e7865722f606ec95e8e05055e1244134826101f6022a004c001004e00141d6800d0012004c52681110296038400583290556073c0e582df04a6042415592bd01da3d440dd40138156004c0268027000a0aac72c93011ebe18fc0878117092e0f9c737919b271e400a009c00d009a009c0978493000a0eb40dc863e80130004009816f002e06ec06d80010012004c002800d002a0eb4121800d149a046c001803f10e5005e0008013004e001469980e0802b000400980e10222009c00282ab1ebd004e002800d004e013400982ab003604bc00a8149013d005600283ad002d004e03f8082801300141d6800d0002009c00381cf0016013403f80090cea028c16680150926004c81980a480270aac1d38f06801729346ec80e08003054c336800d02a206ec0058001009a004c002800d003e06840bd9201039e01548199229023611245b58d9b01d1007e32882d3000e00a4406804a80270ed4005c00b0026054c00dc0e70009004e0068007149a004c3368008802701fc026800d000a166c04f81c50369002e006800b149a00141d6800d000e03fc02b801f039d002e00580e10036073c12d905701a9002e009800a803f193c2f2804d23ba1cdc52386710e49004e01080130037066c0024013800a00340e7866d037600e4828801b245240cc303844902364e64072400b800a0eb400683e10016004c0e7866d037640cc810811b03b2096c03c92290892366a009c00700260ba2005c0e1029604248198167000636fc0e740058016055401180d3000a007a005c00b009a00340aa8093038200ec0164023801a002c0268023074e001401d81c0800b001c0ac80050156002c043802b01e200ec89a402b82aa002c0268093005613a40028b2f005d00ae005804d02aa024c0028007022604dc08880350215008e1d3801f801a00140aa800b009a024c0168087003e008c02880f080470554005804d012600340438005000e))) (q (ReplayFast.packedGroup 4 0x9a007c01900c2003a005c00307ae002404e8005001a05440b2874f23ea236c1f1808f204d00260008119001a0544003815909d2000c20381a70b1200247938047039e009c2ea815720ae1274341863d0bfa0c147fb84bc8013000c1ec8005001a0544055815720ae4a1c12981cf23ba03b4013400380020464002804f010e0024001851702c60154035801102b6393c08f89410416081c2c7809d0016117a008c06b02c61e6c3ce800b013a4a8c7d38053247e0cac1f4858f10b1002e7e2900720664084024854b06b6145c0d38e71252e04b428281cf002205fc7ae922d05663962004c0010232000c0278005075a00fc02280090916031403a858d00e61a12004c003000204640278045007e26743d64003823200cc0028001010e40841298003009e13a40048027033602440e74009a5a6124c22484511c0a02240e7400380aa00140008003001202645ab80ea8013000c002808706b60004027800b0012394415080130412082c103817506e64084035840b21a204a409088f104a608e419281b30e721cf47ef82f7087a413c23f80850566125471c4013881a00260018001009e13a404380050b560024727923d0299002e00280870002000c02784e90b56409c0048e4f03620532004c7ed009d000e000804f09d2021c00280670012) (q (ReplayFast.packedGroup 1 0xc003803302a204640ac84e9247a01a404e4009800200141d68007001a054408c8159001202740058065015638e4245800f039e414418581bb0cda) (ReplayFast.packedGroup 0 0x307560002001c1250003001400680090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35304 : (runProg 6 (evenMask 217) (s35304,get4 s35304 0) p35304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h100 h102 h107 h116 h119 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z751 71),Z5305,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1594 127),(R Z5998 u68 68),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6962,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4448,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),(R Z5424 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 (R Z1866 u68 68) 100),Z6314,(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R Z7310 u28 28),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2900 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z396 1),Z4656,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1128,Z5572,Z1128,Z1128⟩,⟨Z2076,(R Z6646 u116 116),Z2076,Z2076⟩,⟨Z3326,Z7637,Z3326,Z3326⟩⟩,⟨⟨Z620,Z5037,Z620,Z620⟩,⟨Z1337,Z5772,Z1337,Z1337⟩,⟨(R u126 Z2380 126),(R Z6832 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4290,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),Z5338,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1656 u128 128),Z6066,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u119 Z2657 119),Z7004,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4544 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1023,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1023,Z1023⟩,⟨Z1911,Z6390,Z1911,Z1911⟩,⟨(R u121 Z2952 121),(R Z7386 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z450,Z4704,Z450,Z450⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5618 u43 43) u107 107),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z6721 u28 28) u68 68),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7699,Z3386,Z3386⟩⟩,⟨⟨Z649,Z5201,Z649,Z649⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5797 u43 43) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u127 Z2435 127),(R Z6870 u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4334 u43 43) u91 91) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5376,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z6142,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7097 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z322 71),Z4576,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1058,(R Z5483 u91 91),Z1058,Z1058⟩,⟨(R u7 Z1981 7),Z6470,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7502 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4948,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1219 84),(R Z5711 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R Z6769 u28 28) u68 68),(R (R (R Z2266 u12 12) u36 36) u43 43),(R (R (R Z2266 u12 12) u36 36) u43 43)⟩,⟨Z3469,Z7776,Z3469,Z3469⟩⟩,⟨⟨Z685,(R Z5220 u91 91),Z685,Z685⟩,⟨Z1490,Z5825,Z1490,Z1490⟩,⟨Z2489,Z6898,Z2489,Z2489⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4388 u43 43) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z5398,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1753 100),Z6222,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u119 Z2855 119),Z7232,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4608 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5504 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,⟨(R u126 Z3207 126),Z7582,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z5008 u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1268 121),(R Z5744 u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6803 u68 68),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),Z5275,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1547,Z5855,Z1547,Z1547⟩,⟨(R u57 Z2525 57),Z6928,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4244,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z774,(R Z5314 u91 91),Z774,Z774⟩,⟨Z1614,(R Z6014 u68 68),Z1614,Z1614⟩,⟨(R Z2607 u116 116),Z6976,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z265,Z4460,Z265,Z265⟩,⟨(R u84 Z947 84),(R Z5433 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),Z6334,(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨(R u119 Z2908 119),Z7326,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u65 Z418 65),Z4665,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5579,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),Z6674,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R Z7647 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z626,Z5043,Z626,Z626⟩,⟨Z1352,Z5777,Z1352,Z1352⟩,⟨(R u126 Z2393 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4302,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z800,Z5346,Z800,Z800⟩,⟨(R u1 Z1663 1),Z6082,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z7047,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4554 u43 43) u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1030,(R Z5468 u91 91),Z1030,Z1030⟩,⟨(R Z1921 u102 102),(R Z6410 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2957 121),Z7417,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z460,Z4722,Z460,Z460⟩,⟨Z1197,(R (R Z5623 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2164,(R Z6728 u68 68),Z2164,Z2164⟩,⟨Z3415,Z7720,Z3415,Z3415⟩⟩,⟨⟨Z653,Z5205,Z653,Z653⟩,⟨(R u84 Z1438 84),(R (R Z5802 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2449 u107 107),Z6886,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4344 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z5380,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z6162 u116 116),Z1712,Z1712⟩,⟨(R u119 Z2761 119),(R Z7131 u28 28),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u71 Z327 71),Z4580,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1070,(R Z5489 u91 91),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z485,(R (R Z4955 u91 91) u102 102),Z485,Z485⟩,⟨Z1223,(R (R (R Z5718 u43 43) u102 102) u107 107),Z1223,Z1223⟩,⟨(R u100 Z2282 100),(R Z6780 u68 68),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3489⟩,⟨⟨Z695,(R (R Z5238 u43 43) u107 107),Z695,Z695⟩,⟨(R Z1498 u125 125),Z5833,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2503 u128 128),Z6906,(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R (R Z4086 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4404,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z897,Z5403,Z897,Z897⟩,⟨(R (R Z1787 u36 36) u43 43),Z6250,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z7248 u28 28),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4614 u43 43) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1109,(R (R Z5542 u43 43) u107 107),Z1109,Z1109⟩,⟨Z2044,Z6570,Z2044,Z2044⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7591 u28 28),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u76 Z588 76),Z5015,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u121 Z1280 121),(R (R Z5753 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2326,(R Z6809 u68 68),Z2326,Z2326⟩,Z3548⟩,⟨⟨(R u7 Z722 7),(R (R Z5280 u43 43) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1556,Z5869,Z1556,Z1556⟩,⟨(R u121 Z2542 121),(R Z6936 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4272 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z782,(R Z5321 u91 91),Z782,Z782⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6034,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),(R Z6990 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z269,(R (R (R Z4520 u43 43) u102 102) u107 107),Z269,Z269⟩,⟨(R u84 Z998 84),(R Z5441 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1877,Z6354,Z1877,Z1877⟩,⟨(R u57 Z2940 57),Z7347,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4679,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5604 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z6702 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩,⟨⟨Z632,Z5048,Z632,Z632⟩,⟨Z1359,Z5783,Z1359,Z1359⟩,⟨Z2405,(R Z6849 u68 68),Z2405,Z2405⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4316 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,(R Z5366 u102 102),Z804,Z804⟩,⟨(R u1 Z1674 1),Z6110,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7063,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z314 7),Z4563,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1044,Z1044⟩,⟨Z1928,Z6426,Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),Z7438,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z469 76),Z4933,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1206,Z5640,Z1206,Z1206⟩,⟨Z2183,(R Z6753 u68 68),Z2183,Z2183⟩,⟨Z3427,(R Z7736 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5211 u91 91) u102 102),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1464,(R (R Z5808 u43 43) u107 107),Z1464,Z1464⟩,⟨Z2463,Z6890,Z2463,Z2463⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4360 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R (R Z5385 u43 43) u107 107),Z859,Z859⟩,⟨Z1729,Z6186,Z1729,Z1729⟩,⟨(R u126 Z2807 126),(R Z7161 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4592 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1075,(R Z5494 u91 91),Z1075,Z1075⟩,⟨(R u71 Z2012 71),Z6514,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7533,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4961 u91 91),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u84 Z1227 84),(R (R (R Z5723 u43 43) u102 102) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6785 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3500⟩,⟨⟨Z701,(R (R (R Z5259 u43 43) u102 102) u107 107),Z701,Z701⟩,⟨(R u126 Z1535 126),Z5840,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z4100⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4416,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z904 84),Z5408,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1794 100),Z6266,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7278,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4628,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1118,(R (R Z5553 u43 43) u107 107),Z1118,Z1118⟩,⟨(R Z2055 u36 36),Z6590,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7595 u28 28) u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5022 u43 43) u107 107),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5757 u43 43) u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R (R Z6819 u28 28) u68 68),Z2336,Z2336⟩,Z3608⟩,⟨⟨(R u71 Z736 71),Z5290,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1574,(R Z5966 u68 68),Z1574,Z1574⟩,⟨(R u121 Z2550 121),Z6941,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4279 u43 43) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z788,(R Z5325 u91 91),Z788,Z788⟩,⟨Z1640,Z6050,Z1640,Z1640⟩,⟨(R u119 Z2651 119),(R Z6996 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z290,(R Z4532 u102 102),Z290,Z290⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5459 u91 91) u102 102),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1893,Z6374,Z1893,Z1893⟩,⟨(R u57 Z2947 57),Z7364,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,Z4688,Z436,Z436⟩,⟨(R u71 Z1167 71),Z5611,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,(R Z6717 u68 68),Z2138,Z2138⟩,⟨Z3380,(R Z7691 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z641,Z5054,Z641,Z641⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5790 u43 43) u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6857 u68 68),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R (R Z4328 u91 91) u102 102),Z35,Z35⟩,⟨(R u1 Z817 1),(R Z5370 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6126,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z7076,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),Z4570,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,(R (R (R Z5477 u43 43) u91 91) u107 107),Z1051,Z1051⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6442 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7474,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4943 u43 43) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1212,Z5648,Z1212,Z1212⟩,⟨Z2188,(R Z6765 u68 68),Z2188,Z2188⟩,⟨Z3445,(R Z7743 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z679,(R Z5216 u91 91),Z679,Z679⟩,⟨Z1475,(R (R Z5814 u43 43) u107 107),Z1475,Z1475⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6894,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z3914 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4380 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,Z5390,Z881,Z881⟩,⟨(R u100 Z1740 100),Z6202,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2821 u102 102),Z7196,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4600 u43 43) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,(R Z5499 u91 91),Z1082,Z1082⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6534 u28 28),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R Z3120 u128 128),(R Z7568 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4976,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1239 57),(R Z5736 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6795 u68 68),Z2310,Z2310⟩,Z3517⟩,⟨⟨Z705,Z5271,Z705,Z705⟩,⟨(R u126 Z1542 126),Z5845,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),Z6923,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4113⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4436 u43 43) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z909,Z5415,Z909,Z909⟩,⟨(R u100 Z1846 100),Z6298,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u119 Z2874 119),Z7299,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R Z386 u68 68),Z4640,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1124,Z5566,Z1124,Z1124⟩,⟨Z2064,(R Z6622 u116 116),Z2064,Z2064⟩,⟨Z3321,Z7620,Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z5026 u43 43) u107 107),Z602,Z602⟩,⟨Z1319,Z5768,Z1319,Z1319⟩,⟨(R Z2345 u125 125),(R Z6826 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3633⟩,⟨⟨(R u71 Z745 71),Z5296,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,(R Z5982 u68 68),Z1582,Z1582⟩,⟨Z2563,Z6953,Z2563,Z2563⟩,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4239,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,Z5308,Z754,Z754⟩,⟨(R u127 Z1595 127),(R Z6002 u68 68),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6965,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4452,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),(R Z5425 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),Z6318,(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),Z7314,(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2902 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z398 1),Z4659,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1129,Z5574,Z1129,Z1129⟩,⟨(R Z2080 u102 102),Z6654,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3327,(R Z7641 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z621,Z5038,Z621,Z621⟩,⟨Z1338,Z5774,Z1338,Z1338⟩,⟨(R u126 Z2384 126),(R Z6833 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4292,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u76 Z797 76),(R Z5341 u102 102),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1657 u128 128),Z6070,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u119 Z2658 119),Z7010,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4545 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1025,(R Z5465 u91 91),Z1025,Z1025⟩,⟨Z1914,(R Z6394 u116 116),Z1914,Z1914⟩,⟨(R u121 Z2953 121),Z7405,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z457,Z4711,Z457,Z457⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5619 u43 43) u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6722 u68 68),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7706,Z3388,Z3388⟩⟩,⟨⟨Z650,Z5202,Z650,Z650⟩,⟨(R u84 Z1435 84),(R (R Z5798 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u127 Z2437 127),(R Z6871 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4335 u43 43) u91 91) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5377,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6146,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u119 Z2749 119),Z7101,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R u71 Z324 71),Z4577,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1060,(R Z5485 u91 91),Z1060,Z1060⟩,⟨(R u7 Z1984 7),Z6474,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7506,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z482 76),Z4949,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1220 84),(R Z5712 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6770 u68 68),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3470,Z7782,Z3470,Z3470⟩⟩,⟨⟨Z689,(R (R Z5226 u43 43) u107 107),Z689,Z689⟩,⟨(R Z1495 u125 125),Z5826,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2495,(R Z6899 u116 116),Z2495,Z2495⟩,Z4072⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4392,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z5399,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1754 100),(R Z6226 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7239,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4610 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5506 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2032,(R Z6554 u28 28),Z2032,Z2032⟩,⟨(R u126 Z3208 126),(R Z7588 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z582 76),(R Z5010 u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1270 121),(R Z5745 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6806 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3545⟩,⟨⟨(R u7 Z716 7),(R (R Z5277 u43 43) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6933,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4248,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z778,(R (R Z5316 u91 91) u102 102),Z778,Z778⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6018 u68 68),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R Z6980 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z266,Z4462,Z266,Z266⟩,⟨(R u84 Z950 84),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z6338,Z1871,Z1871⟩,⟨(R u119 Z2914 119),Z7337,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u65 Z421 65),Z4667,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5582,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2102 57),(R Z6682 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,(R (R Z7650 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z628,Z5044,Z628,Z628⟩,⟨Z1353,Z5779,Z1353,Z1353⟩,⟨(R Z2396 u102 102),(R (R Z6842 u28 28) u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4304,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z801 76),Z5348,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1666 1),Z6086,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z7056,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4556 u43 43) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1032,(R Z5469 u91 91),Z1032,Z1032⟩,⟨(R Z1922 u102 102),Z6414,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2961 121),Z7418,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4724,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1202,Z5636,Z1202,Z1202⟩,⟨Z2171,(R Z6742 u68 68),Z2171,Z2171⟩,⟨Z3417,(R Z7721 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z654,Z5206,Z654,Z654⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5803 u43 43) u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2454,Z6887,Z2454,Z2454⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4348 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R (R Z5382 u43 43) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1717,Z6174,Z1717,Z1717⟩,⟨(R Z2770 u125 125),Z7139,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4581,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1072,(R Z5490 u91 91),Z1072,Z1072⟩,⟨(R u7 Z1995 7),Z6502,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3079,(R Z7525 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z491,(R Z4956 u91 91),Z491,Z491⟩,⟨Z1224,(R (R (R Z5719 u43 43) u102 102) u107 107),Z1224,Z1224⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6781 u68 68),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3491⟩,⟨⟨Z696,Z5241,Z696,Z696⟩,⟨(R Z1499 u125 125),Z5835,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2504 u128 128),Z6909,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4408,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z901 84),Z5404,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1788 u36 36),(R Z6254 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z7251 u28 28),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4615 u43 43) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1112,Z5544,Z1112,Z1112⟩,⟨Z2046,Z6574,Z2046,Z2046⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7592 u28 28),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨(R u76 Z591 76),Z5016,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1282 u91 91),(R (R Z5754 u43 43) u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2330,(R Z6812 u68 68),Z2330,Z2330⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R Z5281 u43 43) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R Z5954 u68 68),Z1558,Z1558⟩,⟨(R u121 Z2544 121),Z6937,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4213⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4274,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z783 u12 12),(R Z5322 u91 91),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1635,Z6038,Z1635,Z1635⟩,⟨Z2613,(R Z6992 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z270,(R Z4524 u102 102),Z270,Z270⟩,⟨(R u84 Z1001 84),(R (R Z5454 u91 91) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨(R u57 Z2941 57),(R Z7356 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4680,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5606 u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2126 121),(R Z6713 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,Z7673,Z3373,Z3373⟩⟩,⟨⟨Z635,Z5049,Z635,Z635⟩,⟨Z1360,Z5784,Z1360,Z1360⟩,⟨(R Z2423 u43 43),(R Z6850 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4320 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z808,(R Z5367 u102 102),Z808,Z808⟩,⟨(R Z1680 u161 161),Z6114,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7064,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z315 7),Z4564,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1046,Z1046⟩,⟨Z1931,Z6430,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7447 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4934,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1207 u20 20),Z5641,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2185,(R Z6755 u68 68),Z2185,Z2185⟩,⟨Z3428,(R Z7738 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5212 u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5809 u43 43) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2472,(R Z6891 u28 28),Z2472,Z2472⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R (R Z5386 u43 43) u107 107),Z864,Z864⟩,⟨(R Z1734 u36 36),Z6190,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z2809 126),(R Z7178 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4594 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,(R Z5495 u91 91),Z1076,Z1076⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6518,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7540,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4962 u91 91),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1228,(R Z5730 u102 102),Z1228,Z1228⟩,⟨(R u76 Z2287 76),(R Z6787 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3501⟩,⟨⟨Z702,(R Z5266 u102 102),Z702,Z702⟩,⟨(R u126 Z1536 126),Z5841,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4104⟩⟩,⟨⟨⟨Z194,(R Z4428 u102 102),Z194,Z194⟩,⟨(R u84 Z905 84),Z5409,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1797 100),Z6278,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7295,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4632,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1119,(R (R Z5556 u43 43) u107 107),Z1119,Z1119⟩,⟨(R Z2056 u36 36),(R Z6594 u116 116),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3317,Z7597,Z3317,Z3317⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5023 u43 43) u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5758 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,(R Z6820 u68 68),Z2339,Z2339⟩,Z3610⟩,⟨⟨(R u71 Z739 71),Z5292,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1577 u63 63),(R Z5970 u68 68),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2551 121),Z6942,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4280 u43 43) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R (R Z5331 u43 43) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1649,Z6054,Z1649,Z1649⟩,⟨(R u119 Z2652 119),(R (R Z6999 u28 28) u116 116),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z294,(R Z4536 u102 102),Z294,Z294⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R Z5460 u91 91) u102 102),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1894,Z6378,Z1894,Z1894⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7383,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z440,Z4696,Z440,Z440⟩,⟨(R u71 Z1169 71),Z5612,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,(R Z6718 u68 68),Z2140,Z2140⟩,⟨Z3382,(R (R Z7695 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z644,(R Z5193 u91 91),Z644,Z644⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5793 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2429,(R Z6863 u68 68),Z2429,Z2429⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4329 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z5371 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z6130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),Z7077,(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2740 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z319 71),Z4572,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1053,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1053,Z1053⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6450,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3018,Z7476,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z478 76),Z4945,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1213 84),Z5650,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2242,(R Z6766 u68 68),Z2242,Z2242⟩,⟨Z3446,(R Z7754 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z680,(R Z5217 u91 91),Z680,Z680⟩,⟨Z1484,Z5817,Z1484,Z1484⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6895,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4382,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z5394,Z882,Z882⟩,⟨(R u100 Z1741 100),Z6206,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u119 Z2852 119),Z7209,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4602 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R Z5500 u91 91),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z7572,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4977,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1242 57),(R Z5738 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6797 u68 68),Z2313,Z2313⟩,Z3519⟩,⟨⟨(R u7 Z707 7),Z5272,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1544 126),Z5848,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2521 57),Z6924,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4440,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z915,(R Z5421 u91 91),Z915,Z915⟩,⟨(R u100 Z1849 100),Z6302,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2878,Z7301,Z2878,Z2878⟩⟩,⟨⟨Z387,Z4644,Z387,Z387⟩,⟨Z1125,Z5567,Z1125,Z1125⟩,⟨(R u100 Z2073 100),Z6634,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3322,(R Z7621 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R Z5027 u43 43) u107 107),Z609,Z609⟩,⟨Z1322,Z5769,Z1322,Z1322⟩,⟨(R Z2346 u125 125),(R (R Z6829 u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3635⟩,⟨⟨(R u71 Z746 71),Z5298,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1583 127),(R Z5986 u68 68),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2564,(R Z6957 u116 116),Z2564,Z2564⟩,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4240,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5310,Z758,Z758⟩,⟨(R Z1600 u91 91),(R Z6006 u68 68),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6972 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z247,Z4455,Z247,Z247⟩,⟨(R Z942 u20 20),(R Z5428 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6322,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7322 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z405 1),Z4660,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),Z5575,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6658,Z2083,Z2083⟩,⟨Z3351,(R Z7643 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z623,Z5040,Z623,Z623⟩,⟨Z1339,Z5775,Z1339,Z1339⟩,⟨(R u126 Z2386 126),(R Z6836 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4296,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,Z5342,Z798,Z798⟩,⟨(R Z1658 u128 128),Z6074,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2659,Z7016,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z302 7),(R Z4546 u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1027,(R Z5466 u91 91),Z1027,Z1027⟩,⟨(R Z1919 u102 102),Z6402,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z458,Z4712,Z458,Z458⟩,⟨Z1182,(R (R Z5620 u43 43) u107 107),Z1182,Z1182⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6724 u68 68),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,Z7712,Z3390,Z3390⟩⟩,⟨⟨Z651,Z5203,Z651,Z651⟩,⟨(R u76 Z1436 76),(R (R Z5799 u43 43) u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 Z2441 127),Z6884,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4336 u43 43) u91 91) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z5378,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z6150,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u119 Z2757 119),Z7112,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4578,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1064,(R Z5486 u91 91),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R Z6486 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),(R Z7510 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z483,Z4950,Z483,Z483⟩,⟨(R u84 Z1221 84),(R Z5714 u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u100 Z2279 100),(R Z6772 u68 68),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3471,(R Z7838 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z692,Z5228,Z692,Z692⟩,⟨(R Z1496 u125 125),Z5829,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2498,Z6901,Z2498,Z2498⟩,(R Z4080 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4396,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z5400,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1763 u102 102),Z6234,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u119 Z2857 119),Z7240,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4612 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z5519,Z1103,Z1103⟩,⟨Z2033,(R Z6558 u28 28),Z2033,Z2033⟩,⟨(R u126 Z3209 126),(R Z7589 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z5012 u43 43) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1271 121),(R Z5748 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2323,(R Z6807 u68 68),Z2323,Z2323⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R (R Z5278 u43 43) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5860,Z1554,Z1554⟩,⟨(R u121 Z2538 121),Z6934,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4260,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z6022 u68 68) u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),Z6983,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z267,Z4464,Z267,Z267⟩,⟨(R Z969 u91 91),(R Z5437 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1873,(R Z6342 u116 116),Z1873,Z1873⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7343 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4668,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1143 7),Z5584,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),Z6690,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,Z7654,Z3357,Z3357⟩⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨Z1355,Z5780,Z1355,Z1355⟩,⟨Z2401,(R (R Z6845 u28 28) u68 68),Z2401,Z2401⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z802 76),Z5350,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1668 1),(R Z6094 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2671,Z7059,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z309 7),Z4560,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1038,(R Z5470 u91 91),Z1038,Z1038⟩,⟨Z1923,Z6418,Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R Z7424 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4931,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1203 u20 20),Z5638,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,(R Z6749 u68 68),Z2177,Z2177⟩,⟨Z3422,(R Z7734 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z657,(R Z5208 u91 91),Z657,Z657⟩,⟨Z1447,(R (R Z5804 u43 43) u107 107),Z1447,Z1447⟩,⟨Z2459,Z6888,Z2459,Z2459⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4352 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z5383 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1718,Z6178,Z1718,Z1718⟩,⟨(R u126 Z2800 126),Z7158,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1073,(R Z5491 u91 91),Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z6506,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7529 u28 28) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R (R (R Z4957 u43 43) u91 91) u107 107),Z493,Z493⟩,⟨(R u84 Z1225 84),(R (R (R Z5720 u43 43) u102 102) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u76 Z2284 76),(R Z6782 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3495⟩,⟨⟨Z699,Z5243,Z699,Z699⟩,⟨(R u126 Z1530 126),Z5838,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2505 u128 128),Z6911,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4092⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4412,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z902 84),Z5405,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6258,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R Z7252 u28 28),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4616 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,Z5549,Z1114,Z1114⟩,⟨(R Z2052 u36 36),Z6578,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z3256 127),(R Z7593 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5018,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1288,(R (R Z5755 u43 43) u107 107),Z1288,Z1288⟩,⟨Z2332,(R Z6815 u68 68),Z2332,Z2332⟩,Z3551⟩,⟨⟨(R u7 Z725 7),(R (R Z5282 u43 43) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1559,(R Z5958 u68 68),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z6938,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4276,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z5323 u91 91),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,Z6042,Z1637,Z1637⟩,⟨Z2617,(R Z6993 u28 28),Z2617,Z2617⟩⟩,⟨⟨Z271,(R Z4528 u102 102),Z271,Z271⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5455 u43 43) u91 91) u102 102) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1883,Z6366,Z1883,Z1883⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4683,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R (R Z5608 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2128 121),(R Z6715 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,Z7675,Z3375,Z3375⟩⟩,⟨⟨Z637,Z5051,Z637,Z637⟩,⟨Z1361,Z5786,Z1361,Z1361⟩,⟨(R Z2425 u63 63),(R Z6853 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4325 u91 91) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z5368 u102 102),Z811,Z811⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7070,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z316 7),Z4566,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1047,Z1047⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7453,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨(R u84 Z1209 84),Z5644,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2186,(R Z6758 u68 68),Z2186,Z2186⟩,⟨Z3441,(R (R Z7739 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5213 u43 43) u91 91) u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5811 u43 43) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6892,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4364 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R (R Z5387 u43 43) u107 107),Z869,Z869⟩,⟨(R Z1735 u36 36),(R Z6194 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2813 126),Z7182,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4596 u43 43) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1077,(R Z5496 u91 91),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6522,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7546,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4963 u91 91),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1232,(R Z5732 u102 102),Z1232,Z1232⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6793 u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3503⟩,⟨⟨Z703,(R (R Z5268 u43 43) u107 107),Z703,Z703⟩,⟨(R u126 Z1539 126),Z5843,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),Z6921,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4108⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4432,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),Z5410,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1817 u107 107),(R Z6286 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 (R u119 Z2868 119) 127),(R Z7297 u28 28),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4635,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1121,(R (R Z5557 u43 43) u107 107),Z1121,Z1121⟩,⟨(R u100 Z2061 100),Z6602,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3318,Z7599,Z3318,Z3318⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5024 u43 43) u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5759 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2342 u125 125),(R Z6822 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),Z5294,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1579 u63 63),(R Z5974 u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2556,(R Z6949 u28 28),Z2556,Z2556⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4284,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),Z5333,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1654 u128 128),Z6058,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2655,Z7001,Z2655,Z2655⟩⟩,⟨⟨(R Z295 u102 102),(R Z4539 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5461 u91 91) u102 102),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1897,Z6382,Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z7384,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z446,Z4700,Z446,Z446⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5614,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2145,(R Z6719 u68 68),Z2145,Z2145⟩,⟨Z3384,Z7697,Z3384,Z3384⟩⟩,⟨⟨Z646,Z5195,Z646,Z646⟩,⟨(R u84 Z1431 84),(R (R Z5794 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u127 Z2430 127),(R Z6866 u68 68),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4331 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z825 1),(R (R Z5373 u43 43) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z6134,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),Z7078,(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2741 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z320 71),Z4574,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1054,Z1054⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6454 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),(R Z7491 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4946,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1215 84),(R (R (R Z5708 u43 43) u102 102) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2254,(R Z6767 u68 68),Z2254,Z2254⟩,⟨Z3447,(R (R Z7757 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨Z682,(R Z5218 u91 91),Z682,Z682⟩,⟨Z1485,Z5821,Z1485,Z1485⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,Z4056⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4384,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,Z5395,Z884,Z884⟩,⟨Z1746,Z6214,Z1746,Z1746⟩,⟨(R u127 (R u119 Z2853 119) 127),(R Z7217 u28 28),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4603 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5501 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6542 u28 28),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 Z3205 126),(R Z7578 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4989,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1245 57),(R Z5740 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6799 u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),Z5273,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1545 126),Z5850,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2522 57),Z6926,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4443,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z917,(R (R (R Z5422 u43 43) u91 91) u107 107),Z917,Z917⟩,⟨(R u100 Z1855 100),Z6306,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2897,Z7302,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4651,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1126,Z5569,Z1126,Z1126⟩,⟨(R u100 Z2074 100),Z6638,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3323,(R Z7633 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨Z1328,Z5770,Z1328,Z1328⟩,⟨(R Z2347 u125 125),(R Z6830 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3641⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1588 127),(R (R Z5990 u28 28) u68 68),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2576,Z6960,Z2576,Z2576⟩,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4243,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z768,(R Z5313 u91 91),Z768,Z768⟩,⟨Z1606,(R Z6010 u68 68),Z1606,Z1606⟩,⟨Z2605,Z6974,Z2605,Z2605⟩⟩,⟨⟨Z263,Z4456,Z263,Z263⟩,⟨Z943,(R Z5429 u91 91),Z943,Z943⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),Z6326,(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨(R u119 Z2907 119),Z7323,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u65 Z415 65),Z4664,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5578,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),(R Z6666 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7646 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨Z1340,Z5776,Z1340,Z1340⟩,⟨(R u126 Z2390 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4300,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z799,(R (R Z5343 u43 43) u107 107),Z799,Z799⟩,⟨Z1659,Z6078,Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z7027,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4548 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1028,(R Z5467 u91 91),Z1028,Z1028⟩,⟨(R Z1920 u102 102),Z6406,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2956 121),Z7414,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1191,(R (R Z5622 u43 43) u107 107),Z1191,Z1191⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6725 u68 68),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3413,Z7718,Z3413,Z3413⟩⟩,⟨⟨Z652,Z5204,Z652,Z652⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5800 u43 43) u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u127 Z2443 127),Z6885,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5379,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,Z6158,Z1706,Z1706⟩,⟨(R u119 Z2758 119),Z7122,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u71 Z326 71),Z4579,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1067,(R Z5488 u91 91),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R Z6494 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7516,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z484,(R Z4952 u91 91),Z484,Z484⟩,⟨Z1222,(R Z5715 u102 102),Z1222,Z1222⟩,⟨(R u76 Z2281 76),(R Z6773 u68 68),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3472⟩,⟨⟨Z693,Z5233,Z693,Z693⟩,⟨(R Z1497 u125 125),Z5830,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2501 u128 128),Z6902,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4084⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4400,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),Z5401,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1777,Z6242,Z1777,Z1777⟩,⟨(R u119 Z2858 119),Z7242,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4613 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,(R Z5540 u102 102),Z1108,Z1108⟩,⟨Z2038,(R (R Z6562 u28 28) u116 116),Z2038,Z2038⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7590 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),Z5014,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1279 121),(R Z5750 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,(R (R Z6808 u28 28) u68 68),Z2325,Z2325⟩,Z3547⟩,⟨⟨(R u7 Z720 7),(R (R Z5279 u43 43) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1555,Z5864,Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6935,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4264,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R Z5320 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6030,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6986,Z2611,Z2611⟩⟩,⟨⟨Z268,(R Z4516 u102 102),Z268,Z268⟩,⟨(R u84 Z997 84),(R Z5440 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,Z6350,Z1876,Z1876⟩,⟨(R u57 Z2939 57),Z7344,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5602 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z6694 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,Z7661,Z3359,Z3359⟩⟩,⟨⟨Z631,Z5047,Z631,Z631⟩,⟨Z1358,Z5781,Z1358,Z1358⟩,⟨Z2403,(R Z6848 u68 68),Z2403,Z2403⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4308,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z803 76),(R (R (R Z5364 u43 43) u102 102) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1672 1),Z6102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z7062,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z312 7),Z4561,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1041,(R Z5471 u91 91),Z1041,Z1041⟩,⟨Z1925,Z6422,Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4932,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1205 u20 20),Z5639,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,(R Z6751 u68 68),Z2180,Z2180⟩,⟨Z3425,(R Z7735 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z663,(R Z5209 u91 91),Z663,Z663⟩,⟨Z1461,(R (R Z5805 u43 43) u107 107),Z1461,Z1461⟩,⟨Z2461,Z6889,Z2461,Z2461⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R Z5384 u43 43) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,Z6182,Z1720,Z1720⟩,⟨(R u126 Z2803 126),Z7160,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4584,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1074,(R Z5492 u91 91),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z6510,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7532,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4960 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 Z1226 84),(R (R (R Z5722 u43 43) u102 102) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u100 Z2285 100),(R Z6784 u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3498⟩,⟨⟨Z700,Z5245,Z700,Z700⟩,⟨(R u126 Z1533 126),Z5839,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2506 u128 128),Z6917,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z4096⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4414,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z903 84),Z5406,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1791 u43 43),Z6262,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u119 Z2864 119),Z7259,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4624,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1116,(R (R Z5552 u43 43) u107 107),Z1116,Z1116⟩,⟨(R Z2053 u36 36),Z6586,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7594 u28 28),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5019,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1296,(R (R Z5756 u43 43) u107 107),Z1296,Z1296⟩,⟨Z2334,(R Z6818 u68 68),Z2334,Z2334⟩,Z3606⟩,⟨⟨(R u71 Z733 71),(R (R Z5283 u43 43) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1565,(R Z5962 u68 68),Z1565,Z1565⟩,⟨(R u121 Z2548 121),Z6940,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4278 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z787,(R Z5324 u91 91),Z787,Z787⟩,⟨Z1638,Z6046,Z1638,Z1638⟩,⟨Z2623,(R Z6995 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z287,(R Z4531 u102 102),Z287,Z287⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5458 u91 91) u102 102),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1885,Z6370,Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R (R Z7360 u28 28) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4684,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5610,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2136,(R Z6716 u68 68),Z2136,Z2136⟩,⟨Z3378,(R Z7676 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z638,Z5052,Z638,Z638⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5789 u43 43) u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6856 u68 68),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4327 u91 91) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),(R Z5369 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7073,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z317 7),Z4568,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1049,Z1049⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6438,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7455,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z473,(R Z4937 u91 91),Z473,Z473⟩,⟨Z1210,Z5645,Z1210,Z1210⟩,⟨Z2187,(R Z6764 u68 68),Z2187,Z2187⟩,⟨Z3443,(R Z7742 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5215 u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5812 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6893,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4372,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R (R Z5388 u43 43) u107 107),Z873,Z873⟩,⟨(R Z1736 u36 36),Z6198,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z2816 126),Z7191,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,(R (R Z4598 u43 43) u107 107),Z334,Z334⟩,⟨Z1079,(R Z5497 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z6526 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7554,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4964 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1235,(R Z5734 u102 102),Z1235,Z1235⟩,⟨Z2295,(R Z6794 u68 68),Z2295,Z2295⟩,Z3505⟩,⟨⟨Z704,Z5270,Z704,Z704⟩,⟨(R u126 Z1541 126),Z5844,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2515 57),(R Z6922 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4112⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4434 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z908,Z5413,Z908,Z908⟩,⟨(R u100 Z1845 100),Z6294,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7298,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4636,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1123,Z5564,Z1123,Z1123⟩,⟨(R u100 Z2062 100),Z6618,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z599,(R (R Z5025 u43 43) u107 107),Z599,Z599⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5766,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u125 125),(R Z6823 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3632⟩,⟨⟨(R u71 Z742 71),Z5295,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,(R Z5978 u68 68),Z1581,Z1581⟩,⟨Z2560,Z6950,Z2560,Z2560⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4288,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),Z5334,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1655 u128 128),(R Z6062 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u119 Z2656 119),Z7003,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4540 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z5462 u91 91) u102 102),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1908,Z6386,Z1908,Z1908⟩,⟨(R u121 Z2951 121),Z7385,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z447,Z4701,Z447,Z447⟩,⟨(R u71 Z1172 71),Z5615,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R Z6720 u68 68),Z2151,Z2151⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩,⟨⟨Z647,(R (R Z5199 u43 43) u107 107),Z647,Z647⟩,⟨(R u76 Z1432 76),(R (R Z5796 u43 43) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2431,(R Z6869 u68 68),Z2431,Z2431⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4332 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5375,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z6138,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),Z7089,(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181),(R (R (R (R Z2743 u54 54) u55 55) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z321 71),Z4575,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,(R Z5482 u91 91),Z1056,Z1056⟩,⟨Z1977,Z6458,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7495,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z480 76),Z4947,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1217,(R Z5710 u102 102),Z1217,Z1217⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R Z6768 u68 68),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,⟨Z3449,Z7770,Z3449,Z3449⟩⟩,⟨⟨Z683,(R Z5219 u91 91),Z683,Z683⟩,⟨Z1487,Z5823,Z1487,Z1487⟩,⟨Z2485,Z6897,Z2485,Z2485⟩,Z4060⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4386 u43 43) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),Z5397,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1752 100),Z6218,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u119 Z2854 119),Z7221,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4604 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5503 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z6546 u28 28),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z3206 126),Z7580,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5007 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u57 Z1248 57),(R Z5741 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6800 u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3522⟩,⟨⟨(R u7 Z713 7),Z5274,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1546 126),Z5853,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2524 57),Z6927,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4447,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,(R Z5423 u91 91),Z935,Z935⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6310 u28 28),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),Z7303,(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184),(R (R (R (R Z2899 u54 54) u55 55) u64 64) u184 184)⟩⟩,⟨⟨(R u1 Z392 1),Z4652,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1127,Z5570,Z1127,Z1127⟩,⟨(R u100 Z2075 100),Z6642,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3325,Z7634,Z3325,Z3325⟩⟩,⟨⟨Z618,Z5036,Z618,Z618⟩,⟨Z1336,Z5771,Z1336,Z1336⟩,⟨(R u126 Z2377 126),(R Z6831 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨(R u71 Z749 71),Z5304,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1589 127),(R Z5994 u68 68),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6961 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35304 ok35304)
