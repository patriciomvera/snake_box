import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s34284 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359067) (lf 93468823470106) (lf 155653)) (node (lf 11745419427) (lf 7527109346167288709164) (lf 11745419427) (lf 11745419427)) (node (lf 15503843529) (lf 918839884214009920) (lf 15503843529) (lf 15503843529)) (node (lf 128108474425541) (lf 16442933274) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 24740152582149) (lf 12080734260) (lf 127554489745446) (lf 24740152582149)) (node (lf 3288719403) (lf 8043618184630142189620) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 126457259802696) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811059) (lf 1130534359763107882) (lf 811059) (lf 811059))) (node (node (lf 47832447000599) (lf 15033171979) (lf 1071967769371279434) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 1116991672091082804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1531272257522401300) (lf 981902374967394390) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1720444884563640382) (lf 74772696432648) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819112095) (lf 8486367048604578218008) (lf 12819112095) (lf 12819112095)) (node (lf 175926223028272) (lf 12214681654) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 1130500272620437512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 84668301131796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3457383) (lf 1044919782925336602) (lf 1597587)) (node (lf 15637815461) (lf 109962706092076) (lf 15637815461) (lf 15637815461)) (node (lf 57729259970569) (lf 9150566950839874437184) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 2007200) (lf 16577798375) (lf 16577798375))) (node (node (lf 647215) (lf 100064014286859) (lf 1044928579018358826) (lf 647215)) (node (lf 16040452267) (lf 7896107282434980642868) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 981896877409255500) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 16443326538) (lf 1859763) (lf 1859763))) (node (node (lf 963857191877664914) (lf 1032203) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1414164371814629418) (lf 8043645207327418089526) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16577716439) (lf 1117010363788755030) (lf 16577716439) (lf 16577716439)) (node (lf 3350935) (lf 114358336749576) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745617040) (lf 8412634115505134338072) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5033730115) (lf 7822338323837052616762) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195735) (lf 1130485979237498892) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 93464394285076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 104464342777918) (lf 13221568645)) (node (lf 102816082665643) (lf 8265105209906579554348) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 7896125307828606435400) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 1130514568150859812) (lf 16712016103) (lf 16712016103))) (node (node (lf 5435957261) (lf 954868683447631936) (lf 114362363281476) (lf 5435957261)) (node (lf 106114751766673) (lf 8265096207105371308084) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 8043744303011894837332) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 1103509464806129726) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268885128) (lf 7379508360984463310872) (lf 10268885128) (lf 10268885128)) (node (lf 12685058221) (lf 8412634131997808754742) (lf 12685058221) (lf 12685058221)) (node (lf 53332287332377) (lf 1026943868799320160) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 909815095054909452) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 9150548914451132366872) (lf 15235080355) (lf 15235080355)) (node (lf 55531042054213) (lf 8412679170193105797178) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 1130534357749841932) (lf 193520556818520) (lf 193520556818520)) (node (lf 3375425) (lf 107758045659156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110511187370117) (lf 105562444922887) (lf 130852890460196) (lf 110511187370117)) (node (lf 3288703013) (lf 136350985551916) (lf 3288703013) (lf 3288703013)) (node (lf 5436448843) (lf 963880278534307912) (lf 5436448843) (lf 5436448843)) (node (lf 827469) (lf 134701315194918) (lf 827469) (lf 827469))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 15972810840) (lf 1812111379)) (node (lf 12550824099) (lf 9150566944242804670516) (lf 12550824099) (lf 12550824099)) (node (lf 14430150867) (lf 1008922873220038740) (lf 14430150867) (lf 14430150867)) (node (lf 140754200461544) (lf 1103509466014089296) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 8043618172539877081226) (lf 819738702179123224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 8486484158687564480566) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558295504352788506) (lf 16643981418) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244315) (lf 130851279847436) (lf 3244315) (lf 3244315))) (node (node (lf 11611185285) (lf 10201415704) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 102263037968442) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 1130500273559961622) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 7453277321781414592534) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 7453277323980437848090) (lf 286739)) (node (lf 15503581351) (lf 837764095804915756) (lf 15503581351) (lf 15503581351)) (node (lf 15503909071) (lf 8265096213702441074752) (lf 15503909071) (lf 15503909071)) (node (lf 1099005867797004484) (lf 1103492969715548186) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 112711552835717) (lf 98965375664180) (lf 909818390100131878) (lf 112711552835717)) (node (lf 3154468903) (lf 9150422829054728552500) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1103489672657010736) (lf 2056437) (lf 2056437))) (node (node (lf 84023517546404981246148614) (lf 15301640203) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 7896044233139708969014) (lf 100617327796375) (lf 100617327796375)) (node (lf 134154714497220) (lf 9150593984532266614870) (lf 134154714497220) (lf 134154714497220)) (node (lf 17249018049) (lf 7010456377123196321800) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 7527172385566955733016) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1116992771602710582) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001999) (lf 1103489669972656136) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 1310740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 872488965) (lf 3506539) (lf 909818394931970086) (lf 872488965)) (node (lf 127555161342116) (lf 8412634126500250615852) (lf 127555161342116) (lf 127555161342116)) (node (lf 57730333745161) (lf 9150593972437638709312) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 138002669240400) (lf 16577781927) (lf 16577781927))) (node (node (lf 1433745) (lf 981886979388424199) (lf 127555160834096) (lf 1433745)) (node (lf 8781505959783715651750) (lf 109963242962996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 1008918475173527628) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 2007128) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 864791191127326774) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287348821) (lf 125358956118106) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 7453340364479616499720) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453030032) (lf 7896161310237346398232) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13624713411) (lf 8486421110491804434490) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162911) (lf 1103473177566429196) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359035) (lf 1044931877552914452) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882795696314450053) (lf 3506553) (lf 1044949473497514064) (lf 882795696314450053)) (node (lf 783720904639398026) (lf 981879283881033772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 9150503904843137646664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 1130525563267301412) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731940489) (lf 105561572507659) (lf 130855037943876) (lf 9731940489)) (node (lf 3691421747) (lf 116560312827956) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 117661971955796) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 1103496271069052996) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959676955) (lf 8043591147639215128600) (lf 3959676955) (lf 3959676955)) (node (lf 35738356244527) (lf 918834387998048310) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769417) (lf 15033417824) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 7453232280287582666764) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 8412697184591615311930) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025113761) (lf 134701985955860) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 122052099637268) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490135177) (lf 837764092583575559) (lf 999889283538681892) (lf 13490135177)) (node (lf 97318390292621) (lf 7527091336166825705524) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996941) (lf 8265123239698251857992) (lf 5167996941) (lf 5167996941)) (node (lf 69826438324327) (lf 1103512761730449446) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161207443) (lf 1008923973604081750) (lf 882809986475393086) (lf 14161207443)) (node (lf 169328347856916) (lf 123157382692916) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698602707) (lf 1026937271729553492) (lf 14698602707) (lf 14698602707)) (node (lf 2056413) (lf 134705744511064) (lf 2056413) (lf 2056413))) (node (node (lf 19059130380) (lf 7822257240352062128152) (lf 19059130380) (lf 19059130380)) (node (lf 105015911309487) (lf 981884782781349942) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224371956933029675210) (lf 1130480481410842632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 7674755338759085572108) (lf 3391773) (lf 3391773))) (node (node (lf 15369281669) (lf 7527082324569524437036) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 7527172407557188288576) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363)) (node (lf 3375445) (lf 7453340372176197894166) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 10335485978) (lf 1138821)) (node (lf 1035927981531652258) (lf 8412580083304722071596) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200178888) (lf 9150539929242110165056) (lf 126458200178888) (lf 126458200178888)) (node (lf 1099005867796758692) (lf 1130525562596212762) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 918828891648401546) (lf 918834388870463542) (lf 8560081977201117233194) (lf 918828891648401546)) (node (lf 7449468967) (lf 7822284277342989189172) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 134701986283568) (lf 2056439) (lf 2056439))) (node (node (lf 118207768879251) (lf 15436177510) (lf 118207768879251) (lf 118207768879251)) (node (lf 855784546461073558) (lf 8486340043499488362550) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775721043) (lf 1026938371241181270) (lf 52232775721043) (lf 52232775721043)) (node (lf 3187075) (lf 936836692550746120) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627843104918) (lf 8412616101106624823320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 8043645209526441345082) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364451407) (lf 1130517864806744072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 130852622024724) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 13557301322) (lf 1409392645)) (node (lf 127555161325704) (lf 918828890439909420) (lf 127555161325704) (lf 127555161325704)) (node (lf 13490495625) (lf 1026926276613275712) (lf 13490495625) (lf 13490495625)) (node (lf 57731273498697) (lf 138004682506350) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695883) (lf 102261695397895) (lf 1071953475720118320) (lf 1695883)) (node (lf 1369121227842879504) (lf 8265060178308352278580) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750363153) (lf 1026932873683042380) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523817079) (lf 16443572328) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 8486276976612030644248) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 7527172402059630149686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287348809) (lf 14630600794) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 8781559980984648679432) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 954846691000483864) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 918836587021303866) (lf 1728707) (lf 1728707)) (node (lf 8265145767599913156766) (lf 16442818572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506491) (lf 13959299092) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3416479) (lf 91270471270436) (lf 1122313)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 8412670170690432434248) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449960491) (lf 1130500274633703462) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805715081) (lf 981896878281670732) (lf 127556905664586) (lf 10805715081)) (node (lf 3959873587) (lf 8265105214304626065460) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 8412697198885266473044) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264484952) (lf 1130517869235929162) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85232590957989897410068490) (lf 98966247473176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 116560447045686) (lf 35738356211743) (lf 35738356211743)) (node (lf 103971162662587912732344344) (lf 1117018059967381604) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227927) (lf 7453277316283856453644) (lf 3227927) (lf 3227927))) (node (node (lf 10773132750418740527108) (lf 9150593950447406153752) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 981886981804605498) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564942032) (lf 138002668584980) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227973) (lf 10738647062) (lf 3227973) (lf 3227973)))) (node (node (node (lf 221195) (lf 94567328989228) (lf 96768163708966) (lf 221195)) (node (lf 103915728511117) (lf 8412535051706494795828) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 1008916274808094792) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 16845717546) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3556941843) (lf 1026940571136852058) (lf 8191264200311683235902) (lf 3556941843)) (node (lf 134153036538034) (lf 1026919678201331764) (lf 134153036538034) (lf 134153036538034)) (node (lf 14698569875) (lf 116556689129556) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 1103512765488545886) (lf 2105533) (lf 2105533))) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 1008906380545622070) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9224371956382669815962) (lf 137999447818248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 1044912086343942156) (lf 3522845) (lf 3522845))) (node (node (lf 125906229436549) (lf 810742498040643628) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 8412616123096857378880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258211) (lf 1130525562327777302) (lf 7047258211) (lf 7047258211)) (node (lf 3539285) (lf 8781559988681230073878) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 7231979445490303877146) (lf 1204363)) (node (lf 11879637129) (lf 7527172396562072010796) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 963875880487796800) (lf 57729796874309) (lf 57729796874309)) (node (lf 13208400238713586335782) (lf 137999716450340) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 253969) (lf 100064887128118) (lf 7453340383171314171946) (lf 253969)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (node (lf 1712335) (lf 954875279644983372) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 1130534360165761072) (lf 2056419) (lf 2056419))) (node (node (lf 118208171532435) (lf 136348770959466) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989974220062870) (lf 837769594705231926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12618104419557713788950) (lf 1117010363385987158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3252619) (lf 7453250292487068925960) (lf 3252619) (lf 3252619))) (node (node (lf 106113677861009) (lf 900803496814116888) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595480224) (lf 105565599039546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 105785658228184424664186910) (lf 1103509461182251016) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3391797) (lf 909818389160312852) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3506547) (lf 15570567272) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 954857686116761644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 136352327729216) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621361843598311496) (lf 1130500274499485732) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 927837191354318986) (lf 12483387450) (lf 12751405118) (lf 927837191354318986)) (node (lf 106114751783085) (lf 9150503893848021368884) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 112158642618444) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 1130514569895690302) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929289) (lf 774702707247513624) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107381) (lf 900819989488533558) (lf 12685107381) (lf 12685107381)) (node (lf 48934106505241) (lf 1117012562812010586) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195149) (lf 6272586616372495335436) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 8043744270026546003992) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 116560715481146) (lf 1613893) (lf 1613893)) (node (lf 1004422578034032798) (lf 1103496267310956556) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244351) (lf 15972810772) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205138888510980100) (lf 3441023) (lf 107763145932836) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 954873080621727816) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355938164155175485482) (lf 1103489671985922086) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14027071633) (lf 963886874261880839) (lf 127557308317776) (lf 14027071633)) (node (lf 12148170899) (lf 8265123228703135580212) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 1130531063375659082) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 837756402512576650) (lf 7084369463003828371480) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96111964126363120197550110) (lf 963870382929657910) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232909840411) (lf 15435907174) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 111060070252556) (lf 3424537) (lf 3424537))) (node (node (lf 15369281699) (lf 9150611964845915668504) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 125356808634426) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214430625952) (lf 137999447932950) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195211) (lf 91269531746326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 94567329153068) (lf 111061815083046) (lf 1269899)) (node (lf 846773498580123788) (lf 819754096684089396) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510062301381) (lf 8486529204579442917448) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407076245678) (lf 134701583630378) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704425477) (lf 14630871130) (lf 1071961172301512766) (lf 5704425477)) (node (lf 30239992635415) (lf 1035926878798266420) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531272257522516036) (lf 8412697199984778100822) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1153058959936684220) (lf 7453115184498247565320) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 6375596055) (lf 7527136356769936703512) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 1026920779055136822) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 1130494775062216712) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 1071939182068416532) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794593103878) (lf 7527091331768779194412) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893181635) (lf 7822338327135587500096) (lf 13893181635) (lf 13893181635)) (node (lf 7047258149) (lf 1130493676758532122) (lf 7047258149) (lf 7047258149)) (node (lf 3490135) (lf 855771900465889306) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 7010528444612839030810) (lf 286725)) (node (lf 12282290339) (lf 7822257251347178405932) (lf 12282290339) (lf 12282290339)) (node (lf 15503909065) (lf 112163071557696) (lf 15503909065) (lf 15503909065)) (node (lf 128108474425509) (lf 16845586458) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 5167751181) (lf 1116991671687872519) (lf 130853024677926) (lf 5167751181)) (node (lf 3288719399) (lf 8264979113515059462196) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 13422641224) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 679987) (lf 16443113520) (lf 679987) (lf 679987))) (node (node (lf 47832447049751) (lf 123153758814219) (lf 1071978764487606360) (lf 47832447049751)) (node (lf 11437512780695877238806) (lf 7084387493895012302902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330785989) (lf 8412724221582542372950) (lf 121510330785989) (lf 121510330785989)) (node (lf 1720444884563509310) (lf 1071931485487005704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (node (lf 21475369008) (lf 100064014712886) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034767) (lf 16442785800) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 1044919782924828692) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3228009) (lf 1071941381092212762) (lf 1597603)) (node (lf 15637717129) (lf 9150485875051465343020) (lf 15637717129) (lf 15637717129)) (node (lf 57730333810761) (lf 981890280339488832) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 2056352) (lf 15638257831) (lf 15638257831))) (node (node (lf 81605370723245044590002182) (lf 100064887291958) (lf 1071950177185234986) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8043681235024925491252) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8412724216084984234060) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 16845979722) (lf 1728691) (lf 1728691))) (node (node (lf 963870386017198226) (lf 1138814) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1414164371814629402) (lf 8265006136212335362102) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14967038103) (lf 8412724223781565628506) (lf 14967038103) (lf 14967038103)) (node (lf 3449251) (lf 9127526408) (lf 3449251) (lf 3449251))) (node (node (lf 1008894837821472912) (lf 918817893981454360) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5570650179) (lf 7896125300132025040954) (lf 5570650179) (lf 5570650179)) (node (lf 123710025195727) (lf 1130488178260787212) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 1044928579017981972) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 999903581619077182) (lf 11074117765)) (node (lf 102815948431523) (lf 8412679162496524402732) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 8265060189303468556360) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 1103496268921569316) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473609) (lf 981890277923356683) (lf 13154058308) (lf 3288473609)) (node (lf 12953460881) (lf 8412670159695316156468) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 8265105231896812109908) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130791) (lf 1130531062570352702) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971199107208) (lf 7527082313574408159256) (lf 87971199107208) (lf 87971199107208)) (node (lf 864795044787683500) (lf 8486421108292781178934) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 66526426865737) (lf 126458870415456) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 936836692819181580) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 963853891597418520) (lf 12013887651) (lf 12013887651)) (node (lf 55531042086981) (lf 963872581952913466) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818512) (lf 16845635604) (lf 193520556818512) (lf 193520556818512)) (node (lf 3408193) (lf 111056580591636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13490004101) (lf 837753102903230488) (lf 855774095059959844) (lf 13490004101)) (node (lf 3288702989) (lf 11543756844) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921869) (lf 117661166649416) (lf 44535388921869) (lf 44535388921869)) (node (lf 827437) (lf 137999850078246) (lf 827437) (lf 827437))) (node (node (lf 1812127763) (lf 14227767307) (lf 127558247841886) (lf 1812127763)) (node (lf 12550824083) (lf 981883683269722164) (lf 12550824083) (lf 12550824083)) (node (lf 14698586323) (lf 1026937270387376212) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 1103512764549021776) (lf 2056411) (lf 2056411))) (node (node (lf 1812111373) (lf 100065759117336) (lf 1812111373) (lf 1812111373)) (node (lf 106115691405487) (lf 981884781439172662) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350171) (lf 1032298) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7453340366678639755276) (lf 3277083) (lf 3277083))) (node (node (lf 15369347237) (lf 1116976278525526040) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 136351925076026) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 16442900502) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 107762206408726) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 104463939911706) (lf 548883)) (node (lf 15503646887) (lf 102266124582956) (lf 15503646887) (lf 15503646887)) (node (lf 117661570236610) (lf 8412670166292385923136) (lf 117661570236610) (lf 117661570236610)) (node (lf 1099005867797004452) (lf 1130514567479771162) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 774698310208405636) (lf 837769590141796359) (lf 8191264187117543702566) (lf 774698310208405636)) (node (lf 4228243499) (lf 837768495193604148) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 13422805064) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 1130514568956166192) (lf 2007267) (lf 2007267))) (node (node (lf 84023517546408279848181766) (lf 15301959780) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 8043618185729653817398) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364932) (lf 1026938369899003990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248821441) (lf 7453178234893030866952) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819095703) (lf 7822320290746845429784) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744817) (lf 7379562422871689527354) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825498701911) (lf 1103492968507588616) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 111061412429844) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 936839992696242214) (lf 1409359877)) (node (lf 1044931881714614408) (lf 918828889097732140) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12101532535098123517960) (lf 1008911878103760960) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870068535266394278) (lf 16845635672) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 981886979388424203) (lf 130853695766576) (lf 1695889)) (node (lf 1450033) (lf 9150485879449511854132) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1026932872340865100) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 2056280) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 105565330604086) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 48934106603593) (lf 1026940570264436826) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 855758701897170952) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 8043735262827291246616) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 918836585679126586) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 1130494775330652172) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391803) (lf 12751192084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 73735) (lf 3539321) (lf 1071971071261786192) (lf 73735)) (node (lf 837765199746654346) (lf 119858310889516) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291179273090748661770) (lf 7896161336625625464904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016073) (lf 1103509463061299236) (lf 16712016073) (lf 16712016073))) (node (node (lf 10805715085) (lf 105562445430848) (lf 114362765934666) (lf 10805715085)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9150548947436481200212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577781943) (lf 134703328460868) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107160603) (lf 8264952076524132401176) (lf 6107160603) (lf 6107160603)) (node (lf 35738356244511) (lf 8043735279319965663286) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287234073) (lf 1117015861346893920) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 7453250294686092181516) (lf 3195157) (lf 3195157))) (node (node (lf 55528894275619) (lf 981868290106933272) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681115943859833552900) (lf 981886980462428218) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345490593) (lf 2007060) (lf 141302345490593) (lf 141302345490593)) (node (lf 3547567) (lf 127550328864788) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900803498022609028) (lf 1008900883859898412) (lf 1044925280483475492) (lf 900803498022609028)) (node (lf 95119232770189) (lf 7822239241346715402292) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 119860189937736) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076833871) (lf 1130534359494672422) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 1026938372113596502) (lf 8781532989073698357310) (lf 12013756563)) (node (lf 1387137825643986964) (lf 9150593965840568942644) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14430134467) (lf 126458065109076) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 134706147213400) (lf 2056381) (lf 2056381))) (node (node (lf 156132396138508) (lf 7896044216647034552344) (lf 156132396138508) (lf 156132396138508)) (node (lf 105015911309471) (lf 8412724203990356328502) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956933029675162) (lf 1103464381204840456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 8191264172823892541452) (lf 3440925) (lf 3440925))) (node (node (lf 99517413499013) (lf 7822230229749414133804) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 7822320312737077985344) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 1130514567211335702) (lf 15504007331) (lf 15504007331)) (node (lf 3391829) (lf 855766398478565398) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 122056126218266) (lf 1204357)) (node (lf 11879637157) (lf 864785693569187884) (lf 11879637157) (lf 11879637157)) (node (lf 126458200178882) (lf 954868682575216704) (lf 126458200178882) (lf 126458200178882)) (node (lf 1892455) (lf 1103509462390210586) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 954863185889493046) (lf 111062083518506) (lf 918828891447050372)) (node (lf 7449600047) (lf 8043645206227906461748) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 954875278302806092) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 138000521166896) (lf 2023651) (lf 2023651))) (node (node (lf 100615985504407) (lf 868359) (lf 100615985504407) (lf 100615985504407)) (node (lf 1107989974220161190) (lf 837769593363054646) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232775720983) (lf 126458199326806) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 7453223270889304653832) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910169) (lf 900803495471939608) (lf 106113677910169) (lf 106113677910169)) (node (lf 869299194305052832) (lf 8265006138411358617658) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 69825364451359) (lf 134699301928968) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 11006148628) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 13959954512) (lf 2483134469)) (node (lf 1400875) (lf 7896161321232462676012) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 126456722931776) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755017) (lf 1103473179177041956) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433759) (lf 102263910383674) (lf 107764890763326) (lf 1433759)) (node (lf 1369129474381430800) (lf 8412634130898297126964) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 101553310987325458780586000) (lf 126457528238156) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 16443621486) (lf 8121147495) (lf 8121147495))) (node (node (lf 1261056275853262868) (lf 774702705905336344) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224218816401005428890) (lf 8412616117599299239990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 66526963769431) (lf 119855224012890) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 9395404812) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 116558433779736) (lf 3422871587) (lf 3422871587)) (node (lf 1859779) (lf 7896161328929044070458) (lf 1859779) (lf 1859779)) (node (lf 1008928926708973726) (lf 16845471756) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522875) (lf 720916) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 7453232293481722200100) (lf 40133852274697)) (node (lf 26941055131685) (lf 9150593961442522431532) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 954873079279550536) (lf 120410282221763) (lf 120410282221763)) (node (lf 7181459499) (lf 16443031590) (lf 7181459499) (lf 7181459499))) (node (node (lf 11879456905) (lf 13690830859) (lf 130855440597066) (lf 11879456905)) (node (lf 12282405043) (lf 8412679166894570913844) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229187940496) (lf 119860995244116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 206716307161192) (lf 134703731114058) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 102815008776339) (lf 9150395792063801491480) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956087) (lf 954863185017077814) (lf 69823350956087) (lf 69823350956087)) (node (lf 103972048106303450790821912) (lf 125352782151780) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3277079) (lf 8560081960708442816524) (lf 3277079) (lf 3277079))) (node (node (lf 10773348923200854310916) (lf 1008889887871205400) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 123157785346106) (lf 125907571876035) (lf 125907571876035)) (node (lf 1013431976714698912) (lf 134705744510996) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260741) (lf 909815095725998102) (lf 3260741) (lf 3260741)))) (node (node (node (lf 352267) (lf 11543085067) (lf 7453277330577507614758) (lf 352267)) (node (lf 103915460010125) (lf 8486322028001467220020) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 123158724870216) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040902862) (lf 1130507971483648042) (lf 16040902862) (lf 16040902862))) (node (node (lf 3556974613) (lf 119853881704455) (lf 8781560010671462629438) (lf 3556974613)) (node (lf 134152566751396) (lf 125356405981236) (lf 134152566751396) (lf 134152566751396)) (node (lf 1744981) (lf 136353669906516) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1130534363252768862) (lf 2007261) (lf 2007261))) (node (node (lf 4228112411) (lf 9150422813661565763608) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 8486529194683838267446) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305051) (lf 1103472077786349576) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 1071933684510818316) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 900825485704495168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731139264549) (lf 1103509462121775126) (lf 57731139264549) (lf 57731139264549)) (node (lf 3359063) (lf 1044917583902081046) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 7453340374375221149722) (lf 1335435)) (node (lf 15637815463) (lf 7822320301741961707564) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257891) (lf 137999850668070) (lf 15638257891) (lf 15638257891))) (node (node (lf 385041) (lf 12214255627) (lf 855777393594843178) (lf 385041)) (node (lf 16040468655) (lf 9150449850652492824628) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 8265105227498765598796) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 16443228222) (lf 2056403) (lf 2056403))) (node (node (lf 118209782145171) (lf 9329164394) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 117656200757334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 7453277314084833198088) (lf 3260675) (lf 3260675))) (node (node (lf 123705863905425) (lf 7822338305145354944536) (lf 123705863905425) (lf 123705863905425)) (node (lf 1153027620231053472) (lf 9150449853951027707962) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 105785658228184424664121374) (lf 1130531058946473992) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 91265370996756) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 15973220462) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 116559775957036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 12885934144) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835916005) (lf 16443015204) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 1116994971498381370) (lf 127556100358206) (lf 1187857)) (node (lf 12953460911) (lf 918833288486420532) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 136353133035596) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 1130517868430622782) (lf 8523800663) (lf 8523800663))) (node (node (lf 87971199107208) (lf 6715425574329711493144) (lf 87971199107208) (lf 87971199107208)) (node (lf 12685107373) (lf 7822338321638029361206) (lf 12685107373) (lf 12685107373)) (node (lf 66526426882073) (lf 1026943867457142880) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 84671790792716) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 55530236715075) (lf 9150539925943575281722) (lf 55530236715075) (lf 55530236715075)) (node (lf 1843297) (lf 1130517865075179532) (lf 1843297) (lf 1843297)) (node (lf 3277119) (lf 909831583300042772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205143286557491204) (lf 3473791) (lf 111061680865316) (lf 9740205143286557491204)) (node (lf 3020251173) (lf 126455380754476) (lf 3020251173) (lf 3020251173)) (node (lf 981897982089117834) (lf 8043744296414825070664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 876645) (lf 1130514568285077542) (lf 876645) (lf 876645))) (node (node (lf 14027202705) (lf 963886874261880843) (lf 130855843250256) (lf 14027202705)) (node (lf 12550856883) (lf 8412697181293080428596) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 1008922871877861460) (lf 6107619411) (lf 6107619411)) (node (lf 1153058410315284712) (lf 1130534361910591562) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 981871590588432522) (lf 7527091320773662916632) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251527134608856825886) (lf 117659958689846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224275530) (lf 136354877866086) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 114358605185036) (lf 3490073) (lf 3490073))) (node (node (lf 125905692565667) (lf 1026904286380720152) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 1026922978078392378) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 1130493676490096662) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 7453232285785140805654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 1008905281906409524) (lf 114360350015526) (lf 1400971)) (node (lf 846771849111306380) (lf 7084387492795500675124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 125357748158536) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407076245678) (lf 138000118513706) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5704687637) (lf 1117012563684425818) (lf 8560226109981379395658) (lf 5704687637)) (node (lf 34638307581975) (lf 12080463924) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 981902373625217110) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826975096895) (lf 87970057191432) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 6375858207) (lf 7822284261949826400280) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 1035927976967716918) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 1103475376321282056) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 10334978068) (lf 3211559) (lf 3211559))) (node (node (lf 10847144912192639614982) (lf 8412535047308448284716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430052547) (lf 8265060184905422045248) (lf 14430052547) (lf 14430052547)) (node (lf 57731139018789) (lf 1130494776270176282) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178841) (lf 909815095994433562) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 7453250302382673575962) (lf 548869)) (node (lf 15503515811) (lf 8043618180232095678508) (lf 15503515811) (lf 15503515811)) (node (lf 14430101699) (lf 9150503900445091135552) (lf 14430101699) (lf 14430101699)) (node (lf 125909316706469) (lf 1130507970409906202) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 98964502642695) (lf 7453340380972290916390) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 837768493851426868) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 1117002666804592712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1666396739890462770) (lf 16845766704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84022336846697872777953286) (lf 123154631475296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730988573316399126) (lf 7527109351664846848054) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364932) (lf 1008923971389489238) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884026638398) (lf 82472499068936) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10671579287) (lf 9150449835259330035736) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421873) (lf 136351656640566) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 16845438984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 90170691190804) (lf 3195179) (lf 3195179)))) (node (node (node (lf 873787397950750852) (lf 3342697) (lf 936838893184614436) (lf 873787397950750852)) (node (lf 15637815433) (lf 7822338316140471222316) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852041) (lf 1008911876761583680) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 138001461280830) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187979) (lf 918836583665713159) (lf 111062486171696) (lf 1187979)) (node (lf 16040452263) (lf 8265042163909842763828) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 1008918473831350348) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 16443375696) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 963870386419859607) (lf 136348771008632) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1414164371814563866) (lf 8412580088802280210486) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16577650839) (lf 123159932829786) (lf 16577650839) (lf 16577650839)) (node (lf 3514795) (lf 127552476479496) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079192) (lf 112160387203096) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6644392003) (lf 8043699252721969889338) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195679) (lf 137999447851020) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424567) (lf 11811553300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 999910178688843850) (lf 13221601413)) (node (lf 102816082649251) (lf 117659287601196) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979639883) (lf 918844282260521032) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835899593) (lf 1130517866685792292) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957257) (lf 981890281211904064) (lf 122058944790596) (lf 5435957257)) (node (lf 864788446912544912) (lf 8486457135990288580660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 8412679184486756958292) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130775) (lf 1103512763341062206) (lf 16712130775) (lf 16712130775))) (node (node (lf 10738671752) (lf 7822230218754297856024) (lf 10738671752) (lf 10738671752)) (node (lf 1564735) (lf 918834386655871030) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 15033253984) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 8560027917512914272268) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 8265123213309972791320) (lf 15235113123) (lf 15235113123)) (node (lf 97926090784102505085681668) (lf 117660227125306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556769360) (lf 134701180551188) (lf 193520556769360) (lf 193520556769360)) (node (lf 3440961) (lf 114355115524116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268844169) (lf 954846693215076376) (lf 7453367401470543560740) (lf 10268844169)) (node (lf 3020201997) (lf 6863008549512073887796) (lf 3020201997) (lf 3020201997)) (node (lf 5167996997) (lf 9150548940839411433544) (lf 5167996997) (lf 5167996997)) (node (lf 630829) (lf 1130525563401519142) (lf 630829) (lf 630829))) (node (node (lf 10403111059) (lf 116556688949259) (lf 130856782774366) (lf 10403111059)) (node (lf 1482805) (lf 8412724202890844700724) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 125358553464916) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 1130534362313244752) (lf 2056379) (lf 2056379))) (node (node (lf 156132396138508) (lf 819738703521300504) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115691372719) (lf 119858981978166) (lf 106115691372719) (lf 106115691372719)) (node (lf 121510733373595) (lf 16644030584) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 855760900920426508) (lf 3293467) (lf 3293467))) (node (node (lf 12148056197) (lf 136349643374616) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 12483280954) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 16845553686) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 111060741341206) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 111061009776666) (lf 548899)) (node (lf 127005875298467) (lf 9150422824656682041388) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457663258818) (lf 954868681233039424) (lf 126457663258818) (lf 126457663258818)) (node (lf 9003056068993060733092) (lf 1130517866014703642) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 918813498284261508) (lf 837769595577647158) (lf 1044926379995103270) (lf 918813498284261508)) (node (lf 7449468971) (lf 7379562419573154644020) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1117002667207360584) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 1103496269726875696) (lf 2007251) (lf 2007251))) (node (node (lf 84023517546408279781031942) (lf 15435874311) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 8264979114614571089974) (lf 135802505322663) (lf 135802505322663)) (node (lf 134155184283844) (lf 125358687682646) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303889002688) (lf 10738532360) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966579351) (lf 7896107267041817853976) (lf 14966579351) (lf 14966579351)) (node (lf 141300197744801) (lf 7527136375461634375738) (lf 141300197744801) (lf 141300197744801)) (node (lf 52232909938767) (lf 1130514566271811592) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 114359947362324) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 909823892490108976) (lf 2483101701)) (node (lf 127554490237064) (lf 112161729380396) (lf 127554490237064) (lf 127554490237064)) (node (lf 14027399365) (lf 1026926275271098432) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 138003608764510) (lf 1908841) (lf 1908841))) (node (node (lf 1302667) (lf 981886982677020730) (lf 7453340386469849055280) (lf 1302667)) (node (lf 11215908654132681342992) (lf 900818889976905780) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750412361) (lf 125358016593996) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007221) (lf 16443490398) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346069) (lf 7822194189957278826520) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 9150449851752004452406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882133) (lf 1035947768177016922) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 7674755336560062316552) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 112162668904506) (lf 15235326147) (lf 15235326147)) (node (lf 122610245099679) (lf 1130496974353940492) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440955) (lf 13153894420) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3187075) (lf 127554087092312) (lf 188423)) (node (lf 837764100167843978) (lf 8412724198492798189612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385855918090) (lf 8043735289215570313288) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117020816129425608) (lf 1130534359360454692) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 918844284475113544) (lf 13556711498) (lf 11879456909)) (node (lf 3557187619) (lf 954862085505450036) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 963886876946251860) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577650871) (lf 1103509465208782916) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 8412526029114077249560) (lf 6107389979) (lf 6107389979)) (node (lf 69823350956091) (lf 8412670160794827784246) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769369) (lf 126459138850916) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162391) (lf 765688908372852748) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 8412724187497681911832) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904068) (lf 119859250413626) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709890896033) (lf 2056212) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178821) (lf 130849266401300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 93469628776486) (lf 1138699)) (node (lf 103915460059277) (lf 8043600170231632674868) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448781) (lf 981894678385999944) (lf 5436448781) (lf 5436448781)) (node (lf 61030076833839) (lf 1130500274902138922) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 117656200593419) (lf 7674755366246876266558) (lf 14161240211)) (node (lf 169328347742228) (lf 1008905281033994292) (lf 169328347742228) (lf 169328347742228)) (node (lf 14430134419) (lf 14227947604) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 138004682096728) (lf 2105589) (lf 2105589))) (node (node (lf 19059081228) (lf 8412553050711841521688) (lf 19059081228) (lf 19059081228)) (node (lf 7084410014100092207262) (lf 1008906379203444790) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224371956933029609626) (lf 1130485978969063432) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3473693) (lf 8781559983183671934988) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 8043591158634331406380) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 8043681241621995257920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1035953273856082082) (lf 1103496267982045206) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424597) (lf 909809594007109654) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 127553684439066) (lf 1335429)) (node (lf 11208532105) (lf 105564659515436) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 1130531060154433562) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 981884783653765174) (lf 11409227818) (lf 139275)) (node (lf 11879702699) (lf 8265006135112823734324) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 116561923440716) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 1130525564072607792) (lf 2023635) (lf 2023635))) (node (node (lf 118208171548823) (lf 868363) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974220161174) (lf 102266795671606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104422856315822162) (lf 9150621006130030886998) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3219847) (lf 91268592222216) (lf 3219847) (lf 3219847))) (node (node (lf 123705863954585) (lf 109961363914776) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231151792) (lf 8412580091001303466042) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 69825364418639) (lf 137997836812296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326257) (lf 1044925280483049492) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 1310808) (lf 4630618117)) (node (lf 58827831877675) (lf 8412670155297269645356) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399305) (lf 12885770304) (lf 14027399305) (lf 14027399305)) (node (lf 66527500738633) (lf 1130494776941264932) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 12482723847) (lf 111063425695806) (lf 1695903)) (node (lf 1369129474381414416) (lf 918833287144243252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396576851988690042896) (lf 1035940072937799756) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 16846274670) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261056275853262856) (lf 94568200896536) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224227823600260169882) (lf 900819988146356278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287348761) (lf 136354072559706) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326217) (lf 909804095509004300) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8043735281518988918842) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 1130507969470382092) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162431) (lf 14898937876) (lf 3162431) (lf 3162431)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 8560054952304818077732) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1026915280154820652) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 116561655005256) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7181262891) (lf 16845684774) (lf 7181262891) (lf 7181262891))) (node (node (lf 14026940553) (lf 13691347020) (lf 13959364688) (lf 14026940553)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 9150566961834990714964) (lf 1728595) (lf 1728595)) (node (lf 206716307161176) (lf 138002265997386) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 120409073901723) (lf 810731504266543128) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 8412679167994082541622) (lf 69823216705591) (lf 69823216705591)) (node (lf 103972048137830297449857048) (lf 136354743648356) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3293463) (lf 104463000387596) (lf 3293463) (lf 3293463))) (node (node (lf 11611185315) (lf 1026904285038542872) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 9150593969139103825978) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564941984) (lf 138004279394324) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457353) (lf 7453223278585886048278) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 11543863340) (lf 104464745218086) (lf 614411)) (node (lf 846773498580123812) (lf 100067638165556) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 9150593976835685220424) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040902830) (lf 1130514568553513002) (lf 16040902830) (lf 16040902830))) (node (node (lf 5704458261) (lf 119856096428122) (lf 999903577189843006) (lf 5704458261)) (node (lf 134153036538020) (lf 1026919679543509044) (lf 134153036538020) (lf 134153036538020)) (node (lf 48933972369429) (lf 14228111444) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 1103512766159634536) (lf 2007229) (lf 2007229))) (node (node (lf 6375596059) (lf 837753102030815256) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 1026920777712959542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 1130493675550572552) (lf 14832853205) (lf 14832853205)) (node (lf 3227941) (lf 10066509844) (lf 3227941) (lf 3227941))) (node (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 109964048269376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806309) (lf 1130534358420930582) (lf 6778806309) (lf 6778806309)) (node (lf 3408215) (lf 1071939182068957206) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597579) (lf 3391845) (lf 855768597501820954) (lf 1597579)) (node (lf 15637733513) (lf 7896107278036934131756) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745221) (lf 8412697187890150195264) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608643239) (lf 138000119103530) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385055) (lf 12214951990) (lf 909820589123387434) (lf 385055)) (node (lf 11745452199) (lf 864790092957876276) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 117661435084876) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 16845881406) (lf 2056371) (lf 2056371))) (node (node (lf 118209782210711) (lf 16643981323) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 14967038163) (lf 136353804124246) (lf 14967038163) (lf 14967038163)) (node (lf 3293443) (lf 107761266884616) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454617) (lf 7896125281440327368728) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620096835744) (lf 864793391492759610) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 105785658228184424395685918) (lf 1103512759717183496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506485) (lf 11408850964) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 909831589071503422) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 128107132035209) (lf 1116998269160849472) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608659657) (lf 16845668388) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140957193) (lf 102263037575175) (lf 130854635290686) (lf 1140957193)) (node (lf 12953460909) (lf 7896161325630509187124) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 13691240524) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800631) (lf 138001460691006) (lf 8523800631) (lf 8523800631))) (node (node (lf 87971199107208) (lf 6862999526919656341528) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559221) (lf 8043699250522946633782) (lf 12953559221) (lf 12953559221)) (node (lf 53332287332425) (lf 125359358771296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 7010456379322219577356) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 8412679151501408124952) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 954865384040333370) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 134699570364428) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309887) (lf 104459510726676) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205143287027277830) (lf 3506559) (lf 11006574628) (lf 9740205143287027277830)) (node (lf 3020251149) (lf 11543593004) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 8265105225299742343240) (lf 1679437) (lf 1679437)) (node (lf 876621) (lf 1103496269055787046) (lf 876621) (lf 876621))) (node (node (lf 1204243) (lf 963886877818667092) (lf 14898937944) (lf 1204243)) (node (lf 12282388643) (lf 8486484157588052852788) (lf 12282388643) (lf 12282388643)) (node (lf 6107586627) (lf 123159530176596) (lf 6107586627) (lf 6107586627)) (node (lf 140754200477940) (lf 134704133767248) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 981886983952621706) (lf 8412535036313332006936) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96114251527134608588390430) (lf 963870384271835190) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1558297154224275482) (lf 15436071014) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 9395961868) (lf 3162395) (lf 3162395))) (node (node (lf 125906229436579) (lf 126454038577176) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 126456320278586) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 1130494776001740822) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 7453250300183650320406) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 12080021511) (lf 11140792358) (lf 1663115)) (node (lf 846773498580074636) (lf 7527109350565335220276) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 9150611991234194735176) (lf 121509793800333) (lf 121509793800333)) (node (lf 974931) (lf 1130525563669954602) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 119855223881739) (lf 8781587038866296668234) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 136351522422836) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544182333624451366932) (lf 119861129461846) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438225983) (lf 9126969352) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805829787) (lf 8043645190834743672856) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 126456051843126) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832804045) (lf 1130496974085505032) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 855768595756695572) (lf 3227943) (lf 3227943))) (node (node (lf 10847144912193109417990) (lf 819749697295401004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503794371) (lf 8412634137495366893632) (lf 15503794371) (lf 15503794371)) (node (lf 6778560549) (lf 1130496975293464602) (lf 6778560549) (lf 6778560549)) (node (lf 3227993) (lf 91269800181786) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 286727) (lf 3490139) (lf 96767358402586) (lf 286727)) (node (lf 12282355879) (lf 8264979109117012951084) (lf 12282355879) (lf 12282355879)) (node (lf 15503909059) (lf 8043735284817523802176) (lf 15503909059) (lf 15503909059)) (node (lf 128108474179749) (lf 1130511268944838682) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 98964502642699) (lf 7674755353052736733222) (lf 112711552868493)) (node (lf 7449485359) (lf 102266661453876) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 109959619362888) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023669) (lf 1130507971886301232) (lf 2023669) (lf 2023669))) (node (node (lf 84023517438318590189256710) (lf 15301640199) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841255) (lf 7822257256844736544822) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283858) (lf 123159664394326) (lf 134155184283858) (lf 134155184283858)) (node (lf 17249018081) (lf 7453160220494521352200) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 864774699795087384) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421857) (lf 12214845494) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690034719) (lf 1130507969201946632) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 91270202834964) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3457387) (lf 11141382182) (lf 1089541)) (node (lf 96768164659336) (lf 8265060173910305767468) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729796874249) (lf 123158187999296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 138002266587210) (lf 16040911015) (lf 16040911015))) (node (node (lf 1302673) (lf 918836587893719098) (lf 11811881008) (lf 1302673)) (node (lf 16040583343) (lf 8412616116499787612212) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 123158993305676) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 16846028880) (lf 2040053) (lf 2040053))) (node (node (lf 963870386419851410) (lf 6641602569237720039448) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1414162721943142426) (lf 8486367065097252634678) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951382) (lf 9150593986731289870426) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3547567) (lf 130851011411976) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 9150503878454858579992) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 8265060181606887161914) (lf 1614019) (lf 1614019)) (node (lf 123710025162959) (lf 1130493675819008012) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522871) (lf 96762929217556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 114359947427920) (lf 13221798021)) (node (lf 6862972516324592599178) (lf 9150548925446248644652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 112163608428616) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712016101) (lf 134701180977188) (lf 16712016101) (lf 16712016101))) (node (node (lf 5436219409) (lf 12885426187) (lf 127556503011396) (lf 5436219409)) (node (lf 1466419) (lf 954862084163272756) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 963886875604074580) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130743) (lf 1130534361105285182) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 7896017195049270280216) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426865689) (lf 136354475212896) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 91268860657676) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 8412697165899917639704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681079912863791333380) (lf 963872583295090746) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 134701314785300) (lf 123710025212065) (lf 123710025212065)) (node (lf 3506497) (lf 1044949469739221012) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490069641) (lf 83571339624459) (lf 909817290588504100) (lf 13490069641)) (node (lf 97318390292645) (lf 7084369478396991160372) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 963880279876485192) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1103509463195516966) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 116557561708628) (lf 7453367415764194721854) (lf 12013723795)) (node (lf 169328347856932) (lf 8486511179185817124916) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 138003608223832) (lf 2105595) (lf 2105595))) (node (node (lf 19059130388) (lf 7084387477402337886232) (lf 19059130388) (lf 19059130388)) (node (lf 106115691372703) (lf 9150566945342316298294) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245001371) (lf 1103458883646619656) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 7453367388276404027404) (lf 3375389) (lf 3375389))) (node (node (lf 15369412773) (lf 10201579544) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1116994970625966138) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130507970141470742) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 10067050518) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 114359544709146) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 7822284272944942678060) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200129730) (lf 116561118134336) (lf 126458200129730) (lf 126458200129730)) (node (lf 1099004218327990436) (lf 137999044771866) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7527046280383705464964) (lf 864791193341919286) (lf 7453277332776530870314) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 7527136372163099492404) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 7896161338824648720460) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1130517867491098672) (lf 2007219) (lf 2007219))) (node (node (lf 100615582834835) (lf 15435874315) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 8412553067204515938358) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 9150611998930776129622) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 909815094786473992) (lf 3162371) (lf 3162371))) (node (node (lf 14966841503) (lf 8265042148516679974936) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 7822284280641524072506) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825364451415) (lf 1103496267042521096) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 127554087092244) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 12751994942) (lf 4630585349)) (node (lf 127555161342088) (lf 9150503889449974857772) (lf 127555161342088) (lf 127555161342088)) (node (lf 15638012101) (lf 125357211287616) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 134705744969832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 1026922978950807610) (lf 8191264192615101841456) (lf 1433739)) (node (lf 1369129474381430828) (lf 8043699249423435006004) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750395977) (lf 9150611993433217990732) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 16846143582) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 864791192469504054) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 48934106603545) (lf 126458467762266) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227913) (lf 8191264170624869285896) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 8412670144302153367576) (lf 2885984291) (lf 2885984291)) (node (lf 1663171) (lf 9150503897146556252218) (lf 1663171) (lf 1663171)) (node (lf 1008928926708973774) (lf 1130500272888872972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3473723) (lf 13556596756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3219847) (lf 1044957170078908510) (lf 319495)) (node (lf 837765199679471754) (lf 1008900881645305900) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 8265096218100487585864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1130496976098770982) (lf 7449960523) (lf 7449960523))) (node (node (lf 14026940557) (lf 13422911560) (lf 122059347443786) (lf 14026940557)) (node (lf 3557187603) (lf 8043744285419708792884) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 8265123246295321624660) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 1130534361507938372) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 810731502924365848) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 954863183674900534) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526426767385) (lf 15301689444) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211543) (lf 8560054939110678544396) (lf 3211543) (lf 3211543))) (node (node (lf 55528894275589) (lf 123155503644696) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713432342723) (lf 9150566947541339553850) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345375905) (lf 134703730999316) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195205) (lf 7453178242589612261398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 106507) (lf 1035922481624170540) (lf 7453250308979743342630) (lf 106507)) (node (lf 97318390243469) (lf 8264961099116549947444) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 8412724213885960978504) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 16443064362) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 945853788618670227) (lf 1008926172627337306) (lf 909831584239665214) (lf 945853788618670227)) (node (lf 1098981675319574692) (lf 8486529193584326639668) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14698569923) (lf 1117009263874359380) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 1103509466953613406) (lf 2105565) (lf 2105565))) (node (node (lf 1302559) (lf 837753100688637976) (lf 1302559) (lf 1302559)) (node (lf 864796144299327662) (lf 123157516910646) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 9224362949183415074970) (lf 1130488177992351752) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490077) (lf 999876089399148556) (lf 3490077) (lf 3490077))) (node (node (lf 125905692565637) (lf 8412526040109193527340) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 1130517865746268182) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 8191264178321450680342) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 130852219371546) (lf 1597573)) (node (lf 15637733541) (lf 9150449846254446313516) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852101) (lf 8412679173491640680512) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012188368994) (lf 1130534358689366042) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 139271) (lf 1008906381418037302) (lf 127554758180906) (lf 139271)) (node (lf 11879702695) (lf 8412580087702768582708) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 9150539935839179931724) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 1103509463866605616) (lf 2023603) (lf 2023603))) (node (node (lf 118209782161559) (lf 1138794) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 9150422830154240180278) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038939215151126) (lf 14362165334) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 7453232278088559411208) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 9150485864056349065240) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231151776) (lf 864793390150582330) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 105784551419033653416149022) (lf 1130525561388253192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375413) (lf 11140382740) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 14899478622) (lf 2483200005)) (node (lf 58827831894059) (lf 8486457131592242069548) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638012041) (lf 105561572851776) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 1130496975964553252) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1695919) (lf 12482723851) (lf 114361960628286) (lf 1695919)) (node (lf 11879702701) (lf 112162266251316) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 13691076684) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 1130511271360757822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261056275853246472) (lf 9150359763266782461976) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12953559227) (lf 109963377180726) (lf 12953559227) (lf 12953559227)) (node (lf 66526426882121) (lf 14630764634) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178765) (lf 7453160222693544607756) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 954846692342661144) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 8412670162993851039802) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926440472734) (lf 1130514566540247052) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211583) (lf 15570108436) (lf 3211583) (lf 3211583)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 8560081973902582349860) (lf 79791760533807327459983364)) (node (lf 3288703019) (lf 125355869110316) (lf 3288703019) (lf 3288703019)) (node (lf 927853687049044106) (lf 9150539933640156676168) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030076604459) (lf 1130507971215212582) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879587985) (lf 1117004867103031372) (lf 122059750096976) (lf 11879587985)) (node (lf 12148170915) (lf 963869284760207412) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 981901275455766612) (lf 5839167571) (lf 5839167571)) (node (lf 206716307046488) (lf 1130525565817438282) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 120409073868947) (lf 6863008534118911098904) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705567) (lf 8486466144289054965814) (lf 69823216705567) (lf 69823216705567)) (node (lf 1794139) (lf 15301853284) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 107761535320076) (lf 3326231) (lf 3326231))) (node (node (lf 12148056227) (lf 125354526933016) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1008908579568877626) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564843680) (lf 1130488178931875862) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162443) (lf 738672808166719510) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 107763280150566) (lf 1155211)) (node (lf 792728653582860428) (lf 9150404814656219037748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849485) (lf 1008916276150272072) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040706222) (lf 1130517867088445482) (lf 16040706222) (lf 16040706222))) (node (node (lf 46732801155093) (lf 14630469643) (lf 1044939574134636606) (lf 46732801155093)) (node (lf 1499191) (lf 126455917625396) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 1117009264277127252) (lf 48933972254741) (lf 48933972254741)) (node (lf 1810621) (lf 720652915320127496) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 7379562404179991855128) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 125356540198966) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853197) (lf 1103473177297993736) (lf 14832853197) (lf 14832853197)) (node (lf 3309861) (lf 82469277843476) (lf 3309861) (lf 3309861))) (node (node (lf 10846928735012479320070) (lf 810742499382820908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167501956) (lf 9150485886046581620800) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7047258181) (lf 137999447965722) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 10738679834) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 999883785980543002) (lf 1335443)) (node (lf 11879620745) (lf 900814490588217388) (lf 11879620745) (lf 11879620745)) (node (lf 48933166948361) (lf 119859653066816) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 138000521756720) (lf 16040927463) (lf 16040927463))) (node (node (lf 647199) (lf 1116992772475125814) (lf 999892582073565226) (lf 647199)) (node (lf 12819226795) (lf 7822320306140008218676) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 119860458373196) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 16443277380) (lf 1859795) (lf 1859795))) (node (node (lf 819742003801809042) (lf 16644137080) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430134423) (lf 14362329174) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 111059801817096) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454609) (lf 8265060162915189489688) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 105785658223678075989245982) (lf 1130534357481406472) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 909820588183601172) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 936853186835775550) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 954857687458938924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044949476249731208) (lf 7822338331533634011208) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257893) (lf 1103489671851704356) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288473613) (lf 102263037575179) (lf 111063828348996) (lf 3288473613)) (node (lf 11879686289) (lf 8043735278220454035508) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 1117004866230616140) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 1130525565012131902) (lf 7986798679) (lf 7986798679))) (node (node (lf 10738671766) (lf 7084360455804573614104) (lf 10738671766) (lf 10738671766)) (node (lf 12953559213) (lf 8265060179407863906358) (lf 12953559213) (lf 12953559213)) (node (lf 66526963769429) (lf 9150612004428334268512) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 117657945423896) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8043744288718243676218) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 1130525561656688652) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3350935) (lf 1044939574134423572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 3539327) (lf 127554355527716) (lf 10268778629)) (node (lf 26941055082509) (lf 94566456573996) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 8412679177889687191624) (lf 44535388921925) (lf 44535388921925)) (node (lf 876589) (lf 1130517866820010022) (lf 876589) (lf 876589))) (node (node (lf 1543675923) (lf 981901276328181844) (lf 15570108504) (lf 1543675923)) (node (lf 12282388627) (lf 119858847760436) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 9150593983432754987092) (lf 6107586579) (lf 6107586579)) (node (lf 136905708437736) (lf 1130525566220091472) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 981886983751221386) (lf 8486322012608304431128) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251522628260181950494) (lf 8265123229802647207990) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1558297154224209946) (lf 1117019159881777254) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 127552744914956) (lf 3195163) (lf 3195163))) (node (node (lf 12148121765) (lf 9150620972045170425880) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 12483117114) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181475939) (lf 1130496975025029142) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 765694405930991638) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 12080021515) (lf 122056931524646) (lf 1155085)) (node (lf 1433647) (lf 7822257255745224917044) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 1026930674659786824) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974899) (lf 1130531061228175402) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 119856096591962) (lf 999910174259609674) (lf 1237015)) (node (lf 11437512784544503578662) (lf 12080627764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1531270608053633044) (lf 9150566962934502342742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 909801896485748744) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805829783) (lf 8412580072309605793816) (lf 10805829783) (lf 10805829783)) (node (lf 21475369022) (lf 1035927978309894198) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 1103478674856214536) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 909811792090447892) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430101705) (lf 8486421113790339317824) (lf 14430101705) (lf 14430101705)) (node (lf 13134550210374361710628) (lf 1130500273828397082) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277145) (lf 7453232287984164061210) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p34284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4604745416180f2058243cc4a50dc621be29185b88c133ad437282a30c12484c91c886f02de0ddc1058e851b66095452d923f14b921be75a92390c12484c8fc82a30dca48f40c0837306ee0c2c1058e851b660de4371825524621224247849510de02e406c819f0b6a3b7a437c87910e219a4437523f8cd2298a91ec2a30dd61b9c372839d06de0dcc185818f1d0a0a340398db304aa02fc7578de5092a013491dc0a30e7a1c443c682b0a46301cc12a80bf246148e6304921323f239c291bd1811c1548d602a8001020948ce39c922d909e1e3a912c6e5162a27fc11a8b808c1318240c08e22a44320f43a8521f8ea21e4e41e87408c130a8c910922500ee487c75a86e506e60ddc05c8379061647b4304825124591c7e38f8792a45b48b425292331c2205e46eb523382e205d46f8522d9d0a48bc2449231093208549165231850e1b8c15691e50f1a001c02687111bbe1e0c8c0823b0cae37aa917c07100e637f2916c0c701863642304c1b5008601dc375869d0d361a64344808f05e203bc0f99169042e0f5c3045225854601dc90f8eb50dca48941b9837706f20c2c91080b923da48b47388de51d0a380c146817100e2122402691e5018e1264753522d9d0a38f41298e708e9b21343a652259c7a4894742522b80aa478e05191e30e55489675a82a300ee487c7388181030e062c0c7816f016a1bac13a8253245601dc37180c7244a38a48fb8e26a4570a34039922b0f1a1c4439e8de51d5e013424a80a2a4570a34158522986de0de41595227905e1d8a912c6e30cae29246fb92238ab238b2910c6eb0dce1b9405380cb2239487e37281bd049d45de8bb82aca4030a0c02786e5014647943a083790e320dbc3be82f703ed47be9008778a3c31b8c8f091e51dca477c8f7521d82e2041290dc2a3062d4866156917703ed485e4268778a42b213c3af52138dd61b9413c827d00f60a7c908c1b7049d483e427873ea41b0604372829924170e241b952098086022a903c753105e1dfa902c10500aa480e3a69201909a1caa3a5c84f0e9547fe21a806aa3fb117422451fb893202e28fcc6e523e301ec8f851f788e611628b1c07d22c547d638f8780a3bb1b8c8ee51f38f02028c38f874482c31b943718160a3e30a7c12551efa2663bca8f6c6e50dc647ae03c815ca3d301e40b051e7836207da0b0c0e502c1479615680a30f1a478e426873ca3c31b8c06382ad0f1a1c4439e80a3091647728efc6e3092247768c08edaa3b71b9405380a906ed44761ce8372903f1ac438091190da11ca641f8729103e185a3d3c6b122390dc634d8691081a103c252852686df0dc4059836e8a0b1aac1ed857d0a091c9e39387a6a36346c43d446dd8d561b720e0c1bf03821a928ecc4fb0fde1b54392c7251091475e8db91c5a38a214a8eac3230d0615728e9c117062d47460a68166a39f1fbc16587250f3a0ba28e6c6b10e0546868d087a8a3970ba48e4c8410f3321443cc51c790821b528e1c6ad23851c8e42187230f8a0df28e2c729107e1b528e1c2d305e146ae36391aaa3831a0c17451bf8d621b528dec5c109ae20548ddc7ed09f546e626c855ca36f1af438151b586fe0c043e087a190aa1e828d6c33923591e6e3cd837f0e461f128d9c853236321543cb51af85920ba28d6c6ab05aa0bc28d5c70923531a9c36e4837906e1a128d3c76b0fdb21143f651a5900221543b3475b8e4a1d6a8d1c8551001468642a883ea33f1c8c3d283008fd314543f487f390aa1fca8cec76b233721143cd5199803e00842f651978202145a8cac29f048d464e14e8248a32315f41f2847e89bf136426f83c5001e1f34426870e89a7210c42288148993132405584d2a31f1aa4304518d8a56462e26b84f8a31306e40db9172a30f0cbc8b9807b036e0a7c12451858dde1bdc2bc81a5034606041ca5183875e45028c0c07d093e0ebc22d517f8d5a0cf4177517d995a45ee65d862f19651b8638386e0a2f30ac48bbc77922eb21343c643338dca0cec19951738dca0cca3dac84d0f6945c619f86f8a2df02ac05a81a2a2db1034364840a8c4320bc3a9461b8c361884352516b86720b541775169816200920ddc1b903761a928b3c6c9093e10328b2c49f0815458e250845aa2c3298419d8be2a2bf03440bf81390341457625480b8a2b715ec24151598d261a7c2935157893616c60c185b0a2ab1c2437051538d861b7a25bc48b096d4546068817f0272068a0d4c57b090d06960d480a70349285e50b833b1735453e35386e0a29b17248a5c49b09a1452605981a6a28f1b945f0514581ae0b128a1c29b0cf1450603e849f08a944fe37386e90bb144f62e785cd0df144ee6c685591b2d44e635681e70c2144de29386c9226944b603e83a9225944d624c842d0b670e9c20645af8b6602d42d7512b893244aa899c1830b92126c2da5131893210d4206512f81aa10e4035512d88de125c22a512b886a1342894c1f103ba0092893c6b70a9a1b5240ec8511039449634d868d224715ec37c51218d461a541058316a23f12fc26380b8a23b1b4c88dc701223320fc88bc85510a5445635a853b0da9444e076815aa223444466e852d1a0d4446299853f1991443e35b86d4a21b13942738024a217442c32f81e715f5442e0f181e713e5442616883470641441e0de829d042144162c084db0ab5) (ReplayFast.packedGroup 6 0x49ee1278e72a4d3058443886eb0dc61b9c3729285250e49ec93452878d3a1a4418a52858d3a1a448bac315186f0de43728c37250a451a3c1c78322ea0ab2934c6e524d14a060d88d2d9a5a479a934cc37172d21c6375807b00ee09e44385261809e1b948f381f7247e37f26ffca5f24c249a46ff4a5f86ae1b9452f92751c06061c943837294bf4a0452f8e0525120d346b14c37a5160d1c1aa8c36a5172e0c1a68b28a51330d4943c2bd14b9297e0b092810d3a1a4418a9287057a297c94489fca50f1a74348831525024a1c5948c3725130d5474e52878d3a1a4418a92811d3a0d341a38b82a50b0d4c589435786ae4a02941d1c905cd4a063728bdea4ff184c339527d83160c5a930d2611d09385635d858b0e050d5e1ab8e14a4f30b2c17352258922476c75c4e079d72124c7634df9830e0dda1abd27d244a0d1412886eb0d3a1a4437386e51bf20d341ab807902c20c5459483950576092c738435784a21b946fe835700f61f726fcd225068a0944372891b24f205846fe83570fbb06ac126435784a21b8c3728dfd00f609341258015004606dc0de80a9016e09fc14a82a108b637e46fd8dff1c2e382c12f804f03ee01d42498da30f02023c407845d0e8a1f7422583a11c0e11ec70680c701460d5c6b152259c06489493ec3551ac548961a29224a4f70e640aec17d02b948960b082510d3a1a4418a9224a4f31a7434883151705385670a8e051c4a49de0be91ec82c306140b04e159c2a380a93ac2a70532053a930c18702c21a7434886e50556053c153837724c20c5a939c2d106aa0c8a938c2a724df127433b485390aa214c8e6526d9bfa195c705513ba27635ba935c4a90ced49a6155814f24cf0a9c932c4a70ced498e24e80b8a4c3082c33a525f819249126e1cdc31bee058c6d2525d816a19da918c2cb2461369e6d38dd8a4b708ec907c0a3241e1e1292ac84d0f05244e92a89131b59496637191811ce9495e41e877ca4ab097c12a8e36a4a720f439747df809e1f7a927c6571cb51c8637184930e41492e02680a3243e0432388c0a30e7a1c443c682b2829f1b8c8c0814ea473031c051414f829e3a8a918c2e723620c8a3d4c8550f5148a6218806aa42704bc76a5201a30237aa8edc6e323013aae8e486d29c2b061c8f64da782e237da67dc23b04d71e1491682b0829f09ac6f2860904d648e4338829f0d22060475a86e30d3639c432b91ed1c06053c8998eaf0ab23aac29388f38a2633ea0a7ceb50c1209ac91c8671053e39c432b88f3092601d474282871d4e031c0a7491384a6369a479c6091ca91f7e01580548e73472c36946718dca1a743488181062e0dda135c60904d619c2390d1811cb51c6642787388ce319c43718715a3023a8a0a7c1b1009e1b943718d3117be476c0a7871101461e343a082b30e320de43be836f05ee479a338c8f30316058491786710c263a143048eb50dd21b9c37184930cae244c6fd804f0c2a385443c8e110e2a094412982551bf2368c11180431ade030c3908d311ac616142e88d448e4301dc21980cf093244d4206808f1c0e0e7c22e802f1c1e112c20f87df00b21c8439a47158362013c38a49139d6a23cc32b818b0c12244c90088791cc94806371923092273ad4479818b02c248bc74282571225476e39e87830146053c11f511d90f23b7a6dbc8791b7d244e0d8804f0cae1c5614386e504761e0c3c287110e2a1e343bd91e705ee0dbc1bc82ae91e7062c0b0922f0ce23ad474282870c121b943718e4f1bfa013c8c08879122639d473e849302ea1564051873d0e7e1d0438887150e321e343ec877d11e607dc17b922891e71b8c8c08e750926003422786691a6d19c60c581611d6a3a1414386090dc6460443c867104d6393c73e8dfd1cea125403a8913009e062c43c8e7d0dca05d447980a323ca1d041bc871906de1df417b81fc922702ec06380c3017e387473b8d7d122636b2479c18b10f239f42ac817500ea013c12888f3014602ec06180bf1afa49146d648f384a201d402786e50e7e1d0438a87190fb21df40fe81f905ee00348ed8377089202bc22e8083012236b2135c6e500f60a7c125824f04d6075411484372426062c37586e70dca00f4064822300d609d409c829f223919c60c5887902c23ad474282870c1219c46db86571c6a37ec4798e649c6b01cc02781b1247a34b611d877b1493213c3c248f39d6a1824742818b0ce236dc32b8493046601cc14386eb0dc61a6434881750ab223cc6968a490c5609d41118e3501461d0438c8e550efa48f271ac0c31b0936de039818b10f21b8c8c081611c16396c76b81750362125490080bb018e030c05f8e271da236346db8913827200f48ff47938f261df2416ce350086492a338c87902c20a1c92784930cae19c441687190efa244c7329251809e48f2489c6e3122634c491e85591bf5493e12a825304a201cc43c86e3230205841438db71c16396c7208ed7009e48f4021849502ea1df438c87410146031c768924d80ee492e067808aa4931cf4426873684d71b9403d829f049609ac9095247817e097c158524580ee00f404551f7892e47da921c741014509ae03b86e5053e092c13582268ef31de491e52418e3e0ac291fc1ab049d48f60d881f8a3ef01dc37191f6a4731bac37386e50d3a1a4418b839d06dd48c62ac8d309b67)) (q (ReplayFast.packedGroup 6 0x116c011824f24b1478624a82fd02de012c03880a30e7e213c3ec87850322062c371918100e212545f08e5724f63ae42ac88718cae21c25f0c6e50dfa0c7c3288be08ce3195c5e542fd832205fc0c5835d0e2a02cc37186e5018602f40628df71c4a38b47188e1f1b4a38a495a91f71c3a389c18f86570ab22f2a0c8c35d03221c540b780b3015a012c3728dd71bba37c403882fd240219c46ef824f00462c246fa829123c22d7c06180bd258637828f0c0b50d221a6c309852708252d7e8f981f88ce3064405a80b3258a06441ae8df10e2a375c05986e323b637ac2ac86571a661bf46f386711bb121c611d866508990d760c8818d1bc90bf605980ad0dca06ac0d8824f1bbd064634e869101fe395417e8871068a0bec18d926123c24b4405e92f3068a03fc38a81911d5e038c17d828f016602b402586e525c60c7c1ae81f7035606b412792111c6e4a5c6d6435d82de1b8c3c0877d101e20f43aa87b9021a0d742c5858f1642065c5af52d185f649840718071051e05bc02592d11d5e4bbc0d681f70f021df4407883d0e8a1d543dc80a3021a16541ae52d182de0bec147926100e202d4059804b030648fc3c0880f0e8a028c96892c98dc6124c96551e19caa0bf443882fb01fe1a7434883450636498402580c31612478497992c91de54bce17d92f524c14b26038828f0dca4b2473e831f16324be458952c982de02d405980ad0dc61b94127824b0046094422d91e509263b5a8f0c04b051e0bec0618b0924c201c438a816f016602b497992e323c21bf424a92c8a58f4b1c05151e18dca478495c825104954986147871502de02d405980ad25e249843be883d0f720d7437e86771c2d4bbe05992e3063e4844738928b1c794b8e37186e525de2c2a438c8711d394b3632b8e728e230a4402580c30e212c2605a80b30ced21c605980ff0ce2388a1d2c667029d0bf607f871501662c241bd82fd1c0a19c46fb437b8306063c71242fd816603fc58492cd06f2395405a92f710e249ec071807102de02d402586e305fa3aec062848d01461cf439f8741109a213c41e872b0e261f643be81f90c26460475c855906f60e7c00283a3881a105402c437b814e02b4025800f0892009c014845d011a36d217ed2fb05fa0be493d80e301fe012c1d181f90f02203c8ed8eb909220dea1d1c0b501661a4434d86130cf63b1c30a8ec30866149c208437b80e205bc02587450e3a028c06192e306f6003c3e183a3074a20d642888350d094bee93d816f00964bec0fb8781101e1d54953812f1d794bee05a80b310e30a4443852f79caa03fc05a80b30dca19c41b782f725e60a4496852f3809603fc0b7805125e54b3675f86711c592c2672a80ff0e2a1a74348834505f60c6c9668c3716124bc497a92f6a5f305bc05a80b325f207f43c0880f0e8a028c33786771de54be605a80b325f14bde17d828f02de02d4059804b0dca053458c92f7101e1e040fe92f98c2619a433d8ef2a5ef012c3aa92a7025e3b9a97ac2fb051e03fc0b7804b00a2060c979ce2b254e1d4c417877f247d4bc670881831bed2c2617d92cd01fe1a44372869b0afe4bcc978834d16114bc638a92f10a26383a978c57f01fe1a4434d92f0a5e74b340a692eea5e3149c5ae52ef8afe03fc34886e50d362c64584c58f0a4e2c22976c6e30dca4b341a3835317a12c8637186e51642308c1aa8b90a5bb012c96e52eb863e0d62974d2530f214b9e8f1805ca5c7029c0568027005200bc6da92e31d6d49ee05980ad0dca06ac0d8927aa5cb107c75e52e388f60232970c3a708154b7e025805ca5bb00b402a4e4d9d024a2c726522b809648aa96dc28b05023a1a96bd2d725b3460476b52d7816a02cc24992cf1de54b0632b8ed68e2b1c54960817d1c354b561498e808e2b1b8c38a92ad028e057496a86571ce14b560be80b501664b3c71852d3816a02cc967c6270cf548fe05980ad0dca479c0fb9235a47e3872902c04b246a203c3c081f70012000c90252c182fa06249608e2ca46b012c39987552469477e24a91dea5834b3c9608161030e1a7434881f506364b4c5c347938f2607f2969c17d016a02cc37e92d18cee38c2967c18702fa3892966c6e30dca2da41a68b0aa597460471352c981460d74963c7430f7720bc3dd4e199c3a4a2c70c52c1a58205f40b08dd8a58b19dc6fa52c3a56a3682900c6e309224802960c17d030e0bec71252bf9d0e0bec6f052bd986e2e5a95dc80f0f1548463728e391cda01ec90852b9a572385a945c1b725154ae618f8e808fa320f43e852b7852a393a95ac0770dca09a412552b3853619da924d24901454ac639f80a2a55f39b418f8e86a55b01ec94852aba5260e0a945c6e500f6099c1264e2ba51638aa954d2530e754a9e0718104a54b0c7c11c52a389b616042ae52a18b02350294fc29906e54a760398238a5370d341be52918dca4a423d5c8510f554a664178788a52f01dc066826f24114a560ce85d8a527210c3e25291837a0a741274ac7a51e253c07a8ac6a51f03cc07d89b0a51b203c38e528b9bb204bc6b8528989b2151c8ec47258e4a1fba943c4d30b814a1635886d2a4d3215c401c8511005210e42288429bff1d140514a5f8ff2206442e47eb90a21faa1abc2cb05d105761ab8a5f1bfe380c934815d1c4921c633b8ec682bb21c437186e502b9) (ReplayFast.packedGroup 6 0x38c2878107025e39ea1b8d301178e492c9838bc702e60a4c038804b01461d0441e875106e2376e091804b0dc621e42528ddd0b72038c2878107025e398a1b8c07b0526012c0518741107a1d4439e884d0f1a0d1409186e30dca4c2405b85b90a1e21e474983711d1609321b8c741107a1df439e884d0e56012c01181ab036e07e40fb861305f60dc46ed841522e93a4e02592bf1d263784097810aa61301ec09186eb0dd21b8c37386e50496093c0db827d094a16d405c8b9701961762983c07b178e048c14a93058dd21b8c37384a50b6a02e406d80d70bb1492e149807102e6048c3718e4f10f212949258ddea607126c2dc5301978e4bf41a281230d3a1a443728e811db601ec9488e6b2602111443c831b1bea0bec0a68b12a6033a0403d92911cd60d1417e817300e2048c3718879094a37d4925c5b901c60bec287924a9c9b1d0441e877d0e7a21343958e8100f64a44735834505fa048c02586e51c9a0a540d692dd049e07dc094801f05ee0bec08f8df4a5fb12a497e92ff854a19da97ec123095205cc95a92d710f21c547278e7b1bbe04bc97dc2fb24094b5e142828f1ca14b5637184a90b72143c0b9807110f21c54727927b1bbd4ad625492b2a4f7038c17d924aa4db0a5495a4bc7978e3aba8bac02d00b13b1e03e849701b602e25e3c6e323022f1a720c0290109386602586e500f64a441278e5b004606ac0db82911c82028c0168e189c93494c3c34d01809634021bdc04b0dca4a441278e65036e0a3c1bd8e489c1b030c05e8dae9b471f8425a4d01a4fe2d7a5cbc6eb0dca01ec125824f017206dc5cb4bc78ab23a8a5dfc2a70ced2e5e067827c92df184c5af48f384fe19da38ac2a10ced0dee051802d24f5048e05980b50e2a0dec05e80c50246368c70691f70cee49b2091c0b501661b8c3728e230302060c8ed896f0cee048c4798ebf1dae3bcc18f867091e7048c4b791db1c46060437186e511e62f2c5e88b970dfa4b525cbc96f0dca1b8c47980b3016a19dc711817f1bea2e5c5df85131dd923ce09180b3016a19dc4b791db1c46060c0c0817f0dc61a4434d831f1bce3b1c75c86570a4e23cc75e4123816602d4091867712de388c0c1818102fe4ab43718e731bbe39f474086fd172e34042898e7a972f388c0c1817f0d221a6c293496f86f602f406280b523b6388c0c1818102fe048c95680b30d221b9434d92ef25c64b5c18f8677247e25bc76b86fd0a4e3b542898bc692df388c0c180b3016a048c1bd80bd018a19dc91f92ad25c60604977831f02fe4b5c34e86910dca156432b8ee7025e25bc0c99175172d4b5e9658da123ee37ba1bdc123016a02cc371837b23024b3c936437b8e2a048c956922f02de02d4059804b06f6388c0bf818103060a3496b80a30e7e213c3af87850fb24b3c371918125f64bdc97a80e302a20c7c75c8657089e1134006866504754bde6fa92f71d8d4bee3718e7324b239f474092f98dfa193c69952f781c60c7c0a852f59bce37ac969c00b089d4b069568e70a28f1bf496047478e8e028a1bdc71502464ab4917816f016a02cc02586e306f606040c192ef051a4b8c96b80a30e7e213c3af87850fb22c248c0923f063e4b4c76b86fd0ca2451a969c31f2423195c0059210a59737c42ac8deaa47f3bcc2ac91dc8e2337d42498dea851b1c44145828d259e3b1a388d2ad1ce64b3c91f437b86f62c243888e3086f74b2c0c78123255a4b4c1bd92d1a47e4b421bdd2cb25a6053438a8123255a48bc0b780a7015a012c37180a30e7e213c3af87850fb24bd48c08e3106f6389c0058657089608f422e808304a202446d252f582464bce9568e1ca59738b4371855925954b4e9698122a5af02d405986e30cee477c96b52ef8dc63afc8c085591d714b8e92c85591cf94b5632b8eb8a5a339cc1468ec6a58b1bf41af52c3814649ee39e884d0e560162936c123255a1c54930c15d24da385a227c657089d48fe14592d4a46b494c3f15211847a1994225400b85160c7c005800d02a2111c11f471189261c42900c6e325b11c4637192c9092a1c428f0c64f24b11c460c192d886bb1cf40514191a5b60a147394123816a02cc33b81910316048c17ec2fd05220a4c72b42fd9cd60a3c7634123832205fc71882fd0322062c1ae87150dc6048c7328ebf1c221c4473e831f23c247ce24992d8a3c31c4473e81b10e2a3844038816f00961b8c051873f109e1e1411f865725b11c4638a8e1100e205bc05a80b3015a012c37186e5049e008c0d581b708b6392476b802d09264802091c2fd032205fc09191e1242247cc70d871102fe02cc05686e524691c4624a816f009601c40518741107a1df439e884d0f1a1b9c375818b02fe0e640fb82f7247e1bf43888e270ab24bb291fc0b3015a1b947398e8704963a2e12882b08e2301c424a86e318461c442ac8e8aa42306440bf87151bed47860c8817f0e2a47846fb4123892a0bf438a86e3024605746fd9211230249b2908c71502de02d405980ad00961b9412792b5004606ac6d1806f005248060518e1996be1cf4309884d0e560e8a091c49505fa06440bf818b02de02cc056804b0dca01c4051873d0e821d0c426883d105e1cac3be880d23c247cc70d8e251c4e387470c86fd0ab2093c96e859f003e48fc094850f05ee048a8f9c0b5016602b437186e50882))) (q (q (ReplayFast.packedGroup 6 0x2134395830b0dc61b948c0800b0b360c7c5e5914717a1166e371918102e601c40918e2b0b36496414a8e189c573b7c73e80db178d166e0b9830b02461b8c37e88ff0b3616ec71580b9052a39dc722841509a139162dd830b00e245d4224845d099d38ae06d80d71c51002e0b980710096028c39f884f0fb21e143af830b0dc61b947728e4d23ba036c18f81b100161124456823908ba020c12880911b8107460b9837b061601c402586e30dca02c405b84a705fa028c39e884d0e561dcc24c8edf1dca1bf45e8831f1cee4c1c945824f049600a472281ab04a24b740e880f31ba125be32a8bca86f738ac4b7837b00e2048c02586e3094a16e4959850f05fa4b9a773c84f0fb125be4b78e2b8912123c24592b323b925be0b9837b09560c2c038812300961ba437186e712de16e42da850f25660bf4051873f0e82213c41e875f0f0a1f643a8927b1bb6460443c921125ea176492580d7178f01ec14a80b888b301f422c496f894a0dee185807100961b8c1bd8e1b178e3afc72b817523023ae495982fd1d6a028c39e873f109a213c39587d91c560e7c0069175082a25ba70dc6e3091a122c96c4bc786f60c2c09186e30dca4acc17e8bc71cca39ac37e8bd111fe0c7c7278e1b052a035c05c4bc78dc6460403881730096028c39f884f0fb20c2c3728bc7084a3b9c88e831f17a244fc776511d8e8620bc406873f109e1f640b9830b00e244747264ee7882a01c40b9804b073e00344b7c96f08192f1e37191810e7e213c3ec830b00e21b945e38ee7063e2f4475a913f889e44fa773c6e323021cfc42787d9061601c472688f31dcd4be602580a30e7a2134395805900062d7a935c0d703450dee185807100961b8c05880b709120dec75f81752302129c75c82fd1d6a028c39e873f109a213c39b87850fb238ac002800d24d621c4739526b8dca49b41258db504a2118c0424e2b889e1124739846324da36d21bdc489061601c402586e30dca05cc25382fd01461cfc3a1884f105e1f64406918106f6381c715911d063e113c5e8913f8dfa3b5a88ec4ab0dd21b8c77386fd0b3612bc2248ca124b249b42414ee79dae39f4224926d08c636fa715c04b0616129c244807102e60bf40518e070e8620bc40686e3230238ac1bd8425082a1d0441e877d073e0034773850f081e184c0fc4ee782e612242cf8ee69c0f1cfc42787850ebe05cc03891dd1c9a002c7034e2b8dc6399472d92f91cd50dee37191810e7e213c3ec830b178e381c4798173091202dc058830b00e20dea703c73f109e1f6424480ab01620c2c03891dd0892117422f84631d9e3704022808c86f70dec76b844f1cf9167e37e859e978f1cf4426872b22e923ce37e8d3686e336d49368e728617048c5e38371061602ec06180bd018a4c6c986930f0532483403b8e29074b126c05c430b978e0e94185931d054649ac304430b874a23cc3718bc7024644742da837100a21b9414b93171c0e0ddc185913f01b638ac0a19311029a218a703d11d074a0a5c33b81230dc62f1c2da8e6306e2381c99043a5a63e4c8c1d293230dc62f1c091911d0b721a7434886e505320ddc2918316a6474c7c33383710dc64c8c992d1811c0d4c7e88e8eb5177e4c765e38371263623ce88e837111e64bfc75a848f263e1824743828726394c7e88e8bc70dc6048c2da88f309561ba43738297263e447447992ff1d6a123c990c28d263923ce2558bc7024644744798eb5091e4c8c990814ea6470bf498e53218dc616d437486e7263f48342ec531d978e1b8c091911d0b72143c1b8807100964b9e43c8de71d7a038c0b8812f243f028c90f810691e744744798371223a1b8c5df92e72302122c75c52e7978e048c1b88071009621e46f38ebd02e204bc21292e6a6371b8c75d91331c49369e0a386e51b4e389498cc30b06ed4c5e3719133241a3aea98ac6e308b701f422d511d894a2f1a5d8c65717bd2ea65d58bb10cd22ea21b8cbc702461b8c34e86910dca0d141b880bb018602f4062930d26160c7c9878077094a4c448ed911d2266389c70d887925660c6c6ec8e3126270bec32b8b12a23b12941a2857f0d3a1a443728ed1223a4c0472f831b05f64acc58986571dc94c4614b80b8a61f1b8c6dd91331b494c363718e1f22663a3a985c6e3260e44cc70e926d1b494c1e6dd926d1ced4bee740926d1b810dc6371918106e1484e2478ed5a5fe4772745c41b0965398e03e86e308b60ea422c82971d8e02e406681a886e30dc40b98bc702461b8c7458489242621e46f58ed5025e4bec97f8edb091e398a97dcdeb05164bec72d521386e23a2c18f86e5088a2f7a745c371051605cc5e380710246012c37180a30e7e1d04427883d0ebe1e143ec8751260e3a2c43c84a51bd616e4071850f2426041a983c371051601c40b9804b01461d0441e8751178e129493d92ff260d49ee3718123094a16e4287804b24f6038c083812f1dd94c2614b8676a60f1b8c5e38123094a16e42878371051601c40b9804b01461d0441e87511bb606c49088d0124f54c0688e8deea57f012c4b7527b90f237d2908c17300e249ea8bac04b000a0162745c31f051605cc038921086e31b8c8c08bc70dc64c041b8848f0926398e7688ddda266389a1b8d301052605cc5e380710246012c37180a30e8220f43a88371255a21e42528ddf0b72) (ReplayFast.packedGroup 6 0x28c39e884d0e564774002913500b23b3c20f8eec855300243ee800b0616048c37182a91d0244fc92586710dfa23fc05c80d91c3920b673b8ee50e22184c146471180f6028c39e884d0f1a1b943888b5f05ee06ac976824d04a20ab2004c7dd1b56002c03884a712de4b6c70380091cc6395a004c0710096028c39f884f0f0a1d7c253886f06161b8c372831f115a0544004823904a209541298d011059381e3ee8dab00e2002c4b792db094e398c72f496f894e25bc38a8e7292df25bc3ee8dab094e21bc142871524b2393c703841500e2012c051873f109e1f64253830b0cee19cc05492bf1b67133400691fc9b5705cc98d8dd8905b20b46d54d3388ba13324b7c86f0fba1b9472f8e771d760a3c03d82a1049e092c0b981ab04a24472437c00b10de053c43787dd001649c4747486f8fba002c747830b00e2012c743817312de3a6414980a30e7e1d04427883d0ebe1e143ec875110de34cc95692d31cd934ce24c8e871d3205cc1858e511d263afc74a496f8fba002c747849d06161b8c372886f0e2a39b4957896e8fbb1f74244848f091647749098bbf091e122c8ee8e1b09120c2c09186e30d3a1a443728677054249648c088791d72396c18d8deb11eb0c7c17d8b0a90df1b8c6d947dd801639140a78e45061601c4091804b0dc61b9469987dd255a4b448f0817301461d0441e875110de3afc5e68671063e39342dc486f9c8a1f74956830b23c2051c37186e51d8d1f7669981230dc621bc72282fd11ea0c2c038804b0dca479475a8e5723c20a3403d861324762d7c12887dca3cb391417e80710096028c39e884d0f1a23d418586e30dca34dc5e68ed5869a0aca002c0710096028c39f884f0fb20c2c0138005000600a4224911d1b82117412880929a6739141858ed5255a34cc8f0c6e31d6a39cc8c08da69a674ab4722830b028e1b8c37284a50ce234cc7634ed5894a3764371830b1c8a23d48c082fd016e02c4038804b0dca3b5475a8eb91a6248ec32b8251049639ca76ac30b1c8a129405b80b10dca3b54127824b0356094488e8e6b228f3afc732511d80e2012c0518741107a1df418591e503ee0bdc9764ed59c8a0c2c0a386e30dca19c475f8ec7a5722f3275fc6e311e523d60058e45061601c402586e31d0e3a6447a8173052601ec94880a31ca21d0441e87511d7e39fc749c1230dc616e4291850f1d253afe005830b0dc6129473fc8f31d2939169338e451cf7129c97f4e4582461b8c2538e4510df05cc0b8886e9c8b39ec25380711c8a395c38a82831cc639ca722ce7b050a0c2c37186e51c8a129c33986770542381c30f84271cfd39ee00580711d0e05cc253871525fe39b472892d71cc706c46804e0780e2393c93f92f89b4f3ae432b8d3091eb1b8c37292af17990a363718d371a6219a4697400b8616048c371800b052e0a342448da70cee477c75a84931c0e036c05c88ff0cde23d2703c6e31dbe3b4473185b49b4f1224247848b1da90a3600582970246381c14681731b4e483498b8dd8851b381c0058297255a0c2c09186e3051a483473d86771d6a387471480db1d8e02e447a86571c4d39ee24c8e28851b381c0058297255a0c2c0388123009644fc33b828d01461d0441e8751223a39ec75f9146a23b3aec75a80db1d8e447405c4ebf8dc61b9475f51478dc63a047398e770dfa036c47f80b8a27f1294253913f228e074433891758dc61b9418f86fd17a1451e25384991dc944fe24c8e769d7f0c7c5e888ad0dfa02e406d8ee49c3312a424e8ede9c0f002c14b81230dc6381c70c817302e2369c906886f9bb221bc6f34e198f26381c0058297061601c4091804b0dc60a340518741107a1d4470c92ff1cf63ad475f9181260a44763908eb89cf70a5c956830b02461b8c37286710b72393418f88ad26093936287804b0a46377c73d80e3025e041a338c6e30dca39f47799181063e19c476b4e1980e2012c703800b052e0a34051873f109e1f64956830b0dc6393470c8e0700160a5c956830b028e048c37186e5223a035c05c88ad11fe1bf495c511d80164ab418586e30dca38c437e8bd1063e3872726ce072612002a468c46311a1381e3c98e07094a3762703c00b255a129c968830b00e2012c37180a30e7e213c3ec8e071c3339cc75a91811d72195c230844c9c0f002c95684a725a201c402580a306161b8c3728e071a663864722c31f179938662528e7c9a674ab437186e50dfa2f44699831f23c137660b981751d7d002e0058793a41a388a388c79301450dee14491e680171b8c005837b09124acc992437b86f6002c3888871a6363afa388c37b00163aec06d8e57061601c4091804b0dc605d438892b305fa3ad4051873f109e1e143ec91811d721c8405c82951ce606c443847218dc601ec96688f48e230dec00581d189323aea005c37b0616048c371869d0d22002c24481d12566460443c831b0e22376439082fb16d219bc5b14dd98dc63b942cdd1331c61074637181d123be47cc77941d189124aca005c17300e2012c00584a525660bf40518741107a1d446ed800b06f6129409192b305fa1b8c2dc850f0afe4844980913310f23762005c37b0616048c37186e503a24acc0058e651cbe39ac37e80db17a223fc05c831f256d002e0b9807100960dec0e892b305fa028c3a1882f101a1cfc42787d90e7a)) (q (ReplayFast.packedGroup 6 0x1e3600080811b191d4e06d91fa8e83002403d86e5052a093c00f926d0d3a1a44189811f0272370a040c0011b3e124c6bc804f010119c63718b6116f6110c5a1444781b60e92185c009094e0a5433b41618dd2120c37186e5259637bc6d08463174a32841aa8b3c810300046bc8d911aea35a4147803308c60304005d24901090026005800924c205cc0b88dd910f2379a004c0811c0a4ad40044081a56a3762005d22f02c2002c93087411d3a1a74348831b06161b8c372831f0102396c6f58edb009e06c407182fb16322c4c37e86691dae07fc25285b90f02143c40787550219020634e869106360c2c18f878d01a6020472a82fb1bc911161b8867122ea3ad21b8c55925960bec7324081863e1b8c372888b111a2c2c58984450ab20dc432b844701c639ac77984a5036216e42879211021a1d4c417871b0f12003c11c8027010209440458dc08f1b00043728d791ada4c4c6cf47418016498434e869102c20c6c18580010dc635f47398e4f1bbe3a0402780e305f619ec25285b90a1e04343a9882f0efe087c71b81ad03ed1c56112862a8cf71b8c73e92e302bb1bf45b4400b80160574705400b80160a6c0b086e90dc61c54253867b0c3e1d0498285b900ee100c241878d1d724c6c7618db51d7a118c21188cc8f1b1b8c372831f115a22cc45384431d451d06005829b0d3a1a4418d86e90dc61d0406980b900ee120c3c68eb925de3aec4688db48f1b1b8c372831f111a22b445988a72596110c17d8e5a8e831a74348831b00021b8c3728d791ada361c89d88f48e2b002c14d869d0d220c6c00086e90dc635f47398e751c9e377c06982fb094e02e403b8899112a120c221889082c339c40b092610e2a1d043c68e7102c2389443c92611c621e4c5f092008f270c7c43c86e30dca195c9118bca8e431c84779478da2be04e4069869d0d220c4c08f80190ebf0aec05c474182c239c437486e70e2a1d0425284990ba245423a0ce7102c221e47138e2d0ab23894390d1751c611c5600086e30dca361c6c68d9f063e195c5e5887922751c4606982b724890c2e185828b0512395a185c30b1ce519be17b81d11d46048e2ac8eae8003048c8f680011c05167e25492fe86e30dc46fa415d9bfa19540ae459b85f6479a0c8d2db032239b2226c2bf01710dc632b8dde86170a3c727416185364992006c12b00a9002e24e92b2801305dc0bd8df102c23842000c123000202ec06180c50012002c7068e8f00ee053c153926280171e4c004c00d0616000406180bd018a002c00486e306e236d475a91f71b4d0dc600682330616000406180bd018a002c00486e30dca0c7c5e5918106e245d432b8ddd0ce10dc637191810dca0c2c006831f00162f2c32a8eda801b0c2c00080c3018a002c371800d261a3a1c73f8e98801b000405e8371000202f4062930b00164bec091830b0dc600344798e2a801b0c2c00080c3017a0314005849900131b8c3728e8f1d763b94983831f1796195c004400b8002030c18586eb0dce002c24e92b31d0e1134091800b093a4acc00080bb1c1a01dc05c82a505f9002e00080c5017a030c05d81231d1e36ec14d8077000b129c05c4001801600140a78005000212245df400580020c2c37186e5000a167c8ef800d0e220c7c5e58bd10cde166c77947118002167c37193248b3f00042cf82a5091219da2cfc0010fba167c91288708b3f0c2c005844f8dd61b9c17e844d872a074217ec69d0d220c4a154c1a10ba907469768b20800b0004371800523be003475a8493240244cc964400d80021f743718ee5092600268c08ed0800b00040028e7324b2124497e8e7c800b122438a4001801600040a78001054e1f74002926f1cf6397a002c86f000a0a0409180010dca0a9c1bb82f70fba01c402591e70f02203c3a280a302ea386433b400590de1f7400082a724e2048c372837705ee0dcc1bc804b1cee01ec94891f9049e397c12881ab05064862000c86f0fba002c185807100961b8c6d58001255a0644051873f109e1e143ec80050012074475d8eb523023ae43908657089e1134006845d0476094412a8db5019e02420e8c31f0dca1b8c5e64009800a1f746d58071009621bc0058001255a06440518743105e20343a0883d0ea20c2c09186e31d0239cc89f80090b7223cc33840099d020c2c2878e4d0b3e19c2002c7dd1b5601c4025886f00160004956819101461cfc427875f001207440028eba83a30a943ee830b00e20c7c0a880e124de3742004d2ad1cee001624e92fe80031f746d5886f061601c402586e300120bf4051873d0e7e1d04426884f107a1cac3c6875f0fb21df400280011d76395c75a91811d7248f42278613074244d475b400186160bf437186e5063e2f2c8ed8001249e39aa000c7dd1b5601c4185831f02a2000406e86e50dc62f44091804b23ce48f402a82f712de04a408f92f6800b1f746d580710096002417e80a30e7a2134395800b0616048c37180051d76074472b8e7323022e5c75c80a9055244d475b802f25ca0162154c0a30e7e213c3ec86990d22184c3158b5f086636ca002c7dd1b5601c4025800905fa028c3a0883d0ea20c2c0028e6b1bb6451a002c7dd1b5601c4025800905fa028c39e884d0f1a21bc18586e3105a0aa403d87110c26001469b896f8dc61b943348ed51795001643780710096) (q (ReplayFast.packedGroup 6 0x5cc071800d02a240a42ab80c3009601cc142807f019608f43c38785107a213c39787510e7e1c54051908b09121d0c083850f09b616c42ad85c9100242248438855084a1d9c02b802b02d91c563c2884f0e7e1e1c41e87510e4108f60398077047e08f40d782512412414a006c0c3063e01cc14287610ec620f4417872f0f1208fc001804b001a3e622c6c58f0b1a4b1c1af467b889e0a3c33d8f0b20123f3c0618177240a04ac7bf467b851e013c038874102e60a3c33d908e8d371c54227869a8e43030c0258285014616343a181068d371c5434d871500e205cc390907320de3c5c7ed8f49050a0c7c0258255047a1e1c41e8751254e1d0e09790888e4305cc038804f051e1c8478d908f1fc23d4418f81b101c602f4014823f0f0e1e1441e884f0e2e1d443be873f001e04340ff80a3073e143c309848908251c86147804f00e21c843a0c31f03621cf611f8787107a1df48f34721851e05cc33dc67b1fb91c5684290ad203642647948f63050601c40d880c304aa33ea34dcfff20123cfc802804f051e01bc12a92808cdf0544337823e8cf73c640619205025e4272338c5b50b6e13a42b7466fa5321d8a2cfc80f0f790e6e147804f02e64bac1cd91e68ae31bbc37b839487371df441e87b88657113c195439387361bc41c9444f87ea41e2195cb6317062ca42b8856d069a1a8c37b832b16250fd617d8fe4873321343ae4371a3ce08d48bb40819c4649dc0404239801e4a343c0416180420fd2040ce031d3a058404092ad0dd61a7434886e706e20e640c88215072a09d4751866f0b3e08e418a844e8cdf0c7c37186e51d0a3abc2ac8a0504a638f21ccd2c101010dc604082fd84320642146c17f017106460008d8482c33a7471386e70dd60bf41cc8081255a0dc4146819101aa4bcc21a8499042a09d426692450dd238c42428161041644d2222c10f01dd0646146808105fa1bac1b892ad042a09d4222925f0321111624584931dc9064604092ad1c3a0c7c37486e30dca120c0c888a91162110c452419181024ab417e8371042a05cc0c8922f0889113e0b08eb4888b111470f80bf1b49111670f891324750a3604082a505fa1b9c375839925fe12a433a820b05190c2e907823e85fb020410c83708103020470141d1808244ba040ce9d1d460204004869d0d22074475a831305fa193c61b42fd8dca2e6461d8355165508e60c1887882c31b9418f816083f3031c91d4123809e07e2040c0090dd61b94040807b0542092c12781b704fa048c065800501020a8492e412380120204150925d0dd601ec15086e50496093c0db827d06e20324002408196123a8c00480811c46113c37191330245074637586e7072905763a180a281033954004815d25ae05cc038804f0102074418582fd063e06c422282511d0a08e43c5880f0e8a3a9c2459238888b034492242fda5ae39b473b80c705f90c2e25486e30b72143c2da85bb0afe4b5c37586e90dca09e4241830b063e11147478dbb04aa282450284431401111624584451b5e031c9088db71b411116245831f01a2013c0b980710dca030423180a32422280439e825504b221346f08e390fc204e401f84b3082a01aa185d2d71cda36b473b80bf05fb122c96a41d1809e4b5c0b981d106160c7c0d884451dbe122c06880711d2a031c17e80a28617111473e41d18dd61ba437186e504f2120c0e8831f0cde0c2c7478edf04aa1564502466f9b7e11162ac844e86171b8c372846314022e9412a85591d290746371869d0d221b946d68e7d1cee15642318ba519420d541898b3c810300240ae92d701020324027817300e2387418f81b103a20bf639f884f0f0a08e4128924483a338a424580a3018e387a040c6e700121ba4371848301021bac13c86e30dca387418f8e2d0ab22e9450280831b49057696b817300e200046bc8d911afa360402780c709160c7c0d880a30e7e213c3c2823904a209541298d691aea01dc02183710196022a040c4a90bb216d2004c69d0d221a6c00480811c0a37ec0ae8e1725e237dc2bf86fd02fe0c6c6eb8e0f0a4e0bec2898b5c82bb02d495940819d3a3a8c004815d0102060c9368dc282bb0024040869d0d22074418d830b02b9058632b92bc82bb1b94338831f17621b947358df505f62c52040c69d0d22074418d830b001205bc05980ad0d321b9417e8233251649b4125824f04a2008c040815d044a18ac898415d80021b8c6bc8d6d1b3e44ec6cb82fb02b9020603886990d220204112862b02c10bf6337831f088a0bf2337ce811c9e377c17d867a83a30c2c00480b3015a1b940bf818d03a20dc421a866f002a093c38a466f816a029c34c869100d60454112862b08210bf637186e516262c2c32b923e83a300240c6817f06161bac37486e705fa1c549368483072e19bc0e847159c3a38b42ac91750e410c2e584800883a307440a6830a8ce3060c70e4371800235c2185c6e30dca2c4c585844316090a3609181d08013380c185800900f60a5400083711b0e3ad4982871525de0a321b8c07106161b94004807b052a092c128926d251608cc34e869102e64c143a9878d0e820c6c38a822502c23b6472d8edb2402185437e8d5c82c31ba424181610f2619c41b8828c8ce319c45c087d98cd22e1a3c9ce6b05f61e4a38ac6990d221c523c9c6e31dca4bec91f84631679) (ReplayFast.packedGroup 6 0x94404542af855e3c7a422c5c9034d1e3e24c8412855f2064006818120f206c414087ff04761e1c52492570f1e07dc17b884504460abc1bc882da1a2185441690d2908b06c4140823b0f0e48843ff8613018e02640278073108a04e47d78fe52196416c86680e1006e041c28987170a1e433c1cf849b0825211601e80c7017601ac21ec229087a432a41cd079106e09ae0d88f5904aa09aa002c2a7000920de8189079107220da41ec3a7085e0fca41bc0cb106e09441298f130086022a41cc819107120ee00f80e705e207ca3c2c37b240e1e1241cd079106f06c4135c28104d520ce929805490630e9c1f9482f835e00b411d8e4900a90eb614081af04d709ac11d43ab875a0eac352482d854e0dd2413c7750f0d209606c84ca90471e1c92b837a904344f4268458d82420c663668312801b41e4040800d05ee0c6483c8081001a0bdc2c690929033094492f458da01a06c4141837b0ef6292411f831f21690c668569009211e0a2c18f81b1047e1e1c92b81f686230c4434b831889bf05ec2c64371809e0dc2051c2810145002e037800a89bb137426f4817a2ce149a408c0732549203e0628e8a901b0a3c90848078dca461a400c06f1c811ffe1448e3480b3012c02c40558096015202dc04b00b5015e025805683ef013c0fb408580de021211dc073047505460388150889701d422541fb809e07ea0ffc04f03fd07f602781fc821b01340864107809a041a084c04d0211042e026810a820b0134082444980ea112211fc073047d1b6635386d88ffb211441b47f7908a1fda3d2c8450f491d6642287588ed321443b44717907a1c5a3fcc83d10451f5e41e87fc8eeb20f43ba435d909a0d72387c84d0e1d1f2e42687d68f931f2c3e447b38f961eca3cfc7cb0f3d1dc63e587708fdf206440b47e79032201a3efc8190ff11f7640c87ee8edf20643b747d59062209a3e7c83110411efe41887d48e3b215438e47bd8f7e20923dcc7bf10211ede3df87e68eef203c3bb4793905e20323c6c82f0ffd1c4e42787128f17213c3e7468590761a123c4c8390d091c764198684801f1c74007471b8e36003a38bc717001d1c4e389800e8e1f1c3c0074359863e05cc145835886f7013c1bd478581c6013490e46dd8d8a1b723c1c07b23251e0603d91948dc31a9c370477d8d4e454a3b1c6a722a91d7606a912a8ea303648a6445580fa1152049c0770125023e03b808e8c171aa430542f38d5a0bca22bc07d08ad093e03d824e848f01ec123424980f60922125c07b0495093603d824c865f1b9419745078d56141a2b5c6e30ad515b6371856c8adf1b8c2b745698dc615a2046c0770119022e03b808a812301dc04846118d521842306c6a90c19183e354860e8a1b1aac28645098d561422285c6ab0a150bc635682f085eb1ab417a42ef8d5a0bba36dc6a70db51b7e35386de866b1b9419a43318dca0cc2196c6e506591d0e03c911282b701e40ad415980f205620afc07902bd1cfe356916a8e5f0ebc8b2469b800236522cdc0011add0e8e0008d9a801b003485a40a38f0608ea006c00d0d361d448528743014640147a581631f3d028e0bf828500e6028c7bf8fff1e163cfc015804f0362030c12a823b0f0e1e1441e884f0e5e1df43c7875323ce0ab40948351023e00843ae40a380e605fc142831f0b3606c411f8787107a028c08f81290ec5028e1428073063e06c411f8785109e1cfc3c3883d0efa1cbc027817300421e0406180a3247a1224309878900560e8a3c4c61309123cd401483a28f033bfc0b18ef88ea342943a890928ef31cbc41e879105651d468188073050a1a6c006907903621d440948763107a1e1c11f831f20191d8e3978f1f1f5e1d4e06187de8ea305fc08f801301ce0cd43a9817f1c121d423aec04f00e61e1c3c2883d109e1cbc3be873f00b248f405184150c2612242064751819601dc04581a10ea20cfc13a4753819601dc18f808d0116068c0d0870b0af60cfc37c86ad0d56373c9478a848ea3032c03b808d0116068c0d082730e16448a34dc69b21491d160bf8139023d1a6e00690790d36424a36cc6c50db11a6e34d90308e873fec3a0cf4102c63e2a34dc1b100e60a14068817f02721a6c39e8f3f017e095411d8785109e1e3c156837903411cf67ac871582c63eba34dc0d122be4544922870b0cdf0cfc1ca423da45a1e12006c00d216a08f48049073211e3f840388173063e038c027828f03620bec11f866f0f0e1e1441e884f0ea21edc33d810d25d60d7c09483790b1e40b485780d10306068211ec23d0d361c548494721817e013c0d6825f22f207da38ac28500e606c438a8fcf1e6e0c7c11f8785109e1e3c12a80bf05611c5617d81b100e6013c14287151e7e0954696471585f606c4039804f050a0c7c39e469b9ffe166e7a481631f3108f611e9093201a06c4039804f050a0c7c11f8787107a1df42cd8fe48cf705cc02782fb254d08f601e80c920de3ffc7ed8073063e05cc33d80c7210e40a4844823d0d3604a48ff423d863e0324142823c8d37038c02687870f1620f440787510eca041c0a8850f0a26155c84585c922ad19ee837831f01920a14922823d04a209aa006c00d21690176027805d08261cac309884d0ef1017602a805d005e105497090e68cdf01c4337400d8d3619ec839906f1e2e3ffc7ed8073063e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a2426d2a310722012422c7ad1073210c36a483789b21582417c29f065237e2416c077019602e2413c6f708fd20362bb856e8fff0114046445988b2116c1d481a88f7703644224753830603641d24035817e119c01a800a89bf137c80d4741807a023239ec5ab09d215a22ebc18501ca05622e9c5d70dde174a38bc7630dc2069a38ac4e90ae616842b4471182fa05621d6c3a70a462232004c253075900160048753000a40c2387c74122bd17360168058876317b4352439181660682185c2710df108fe14c82c4800b3c7c806800500121cf43a0915f1071026e1d983b10d4901762bd847e8013424c806800900ba02f47ac800900ba001404d9031018a432c028818107120a6403b80bb0342069c2e685cf028219ec25e809104e20c2a04dc00900ba031404a809b20f2432c7d780e1005608fc85a435987220e3c37c423f8362013c18f823f0f0e494c92b871700b649441cf84150c26097624c840c80bb40340049079000a097402e432b89c2142a185cea31d421be212ec73d1e3e026c8188181071206c492f825104761e1c92b822506f6494417b882c82931eec1ac405da0f20014004809b20623c7c38a805d22be1d0439e405d836201747ac925f04a208ec3c390b506563f9202ecf291e0e0bec3c24009a12641e4002800900ba40340a4816f05320a240d8825d06163d0401480550e56485c92a837b047e0bdc18e8376889f1294209430b84ba05240b7829905120e24387425d8292097422780cd00ee05d414c8827208a129433d425d82de0a6414492dd0e5620dc1c49030829305240d88289061608ec12e8f588e1f20dc395884c82930524818467b831602e2227c8b120b505260c08389019a01dc14c867b10190176806800920f2001402e80cd01ae42d4227828903620c7c185823e80bb002483c805d02e60a240d88fbb005601543959255029208fa02ed07900120a240d8805d061608fc18f84df9ec6058c7dd430b851201cc02787871492494c92b92b100aa4b7c9288489005e00a420a86130b663d9a02ec00520f2002402e830a87eb0a6c162405d87ea40f403b8289036201cc027817f1f76038401580550e560d743878489073e02e414d805d21e6148c24a90f087eb0a240d88073009e0c7c11f878714924a5c929925725624b7402a92df24a2122401784150c2616cc832430b851206c41fa8fe9063e08fc3c3925325ba01547ea802906150fd614484df240a0bec85a430ba52e3cda004d079000a002480683f506163c7a33dc48901710c2e38a871106161c447ac818b053201dc05c867b02ea1294822467b83160a6414481b1009e19ea185cf59104e0a6414481b100e6013c185867b04a202d40c7823b0ffe1e1c524861324424ac44178fef092a450c7f8482f81c6041c86785132199209e0b88fd28e231c441c4915e901b0a240d88073009e490c6ff9257257620ba388c18105323f9414481b1009e05c47ac867b80e601dc92f80b904a2122492d4009800a00241fac0d301ae3c3a004d00d0e2a001483c8289036201cc02780090e22113c1fa8f291df20c7c03b823f0f0e292491092b10cf6122478380b9031a3cbc24a86771e610fd67ac844f051206c4039804f24be094411d8a49256242d403b8489017206c4144925f04a208ec3c39257007a023494b83f508f60a24112905b21a242fc2fd803b104d0fd61fa818d219e123486543f587ea0dea3a0c2bd24bd1c460049079051206c4039804f0e223ca477c831f02e601dc11f878714924884958867b09120a347834711a0f20a240d88073009e00143888f63063e05cc11f878714924884958867b09123cdc0bf813922be02e4431838f06611c4614481b124be094411d878724420af48af90b50cf63f9226fc17302e23fa2004d079000a002478f87110e81113e0b9903c8657488433d430ba4be3c3a004c005053602cc14481b100e6013c4b781a711e617240048f291e623cbc18f8173092a0c2a004c005053602cc0d385c900120a24039804f22be0c443888f631eda3dac79b831f089e0cac24a84df101923ce002829b00e623cc48987111e5223d479848f3800a43b47968f6911e60c7c8af82710622113c1988b1292df0ae47ac925f1e3d244e0398f631eda23d618f8173091e0c2a479cf2d24be3da2468c0bd00520152466c57d0df122c61c48299019a09bc16248ad8532063c2234891831e2242413c1af0476209c0e948a989c21412002c0052149229e0908021081500160029092914b0eac1f94819894a2062448c2a722b90016002900c911b1294205488ba202125487f487985960c82438c57d0a0d21be24c840a90ab0b9c3cc87c306f9132e24c84ca9043032c41048518152029c1b9484f80460fc2157c35d1b4509ae1d38412800b0abc0029079018609aa426c05500523d6241bc1b1242e4954417c1f7047e0bdc18e836c9033148c20942afa062001483c82af0ea73ebc09890cc887b494c02c42af855e010c06581b105023ebc3a9872b24aa213411d42afa0b6030c1408253105d001683c8005109e09aa006c2a70cf1001681882af20f220dc78f80c70196003403b803d087a088c40c812900d606043ff8435000910f60658129007a01ac063843c800b43ec30a800521f920e67d78fe5025a4332157c839055e213e05f8f58855f20e41579030909b) (ReplayFast.packedGroup 6 0x3c3e1be8f0b8f92217a784c79905d13c1e366809a9dff05c40b991b49df31a7c35181c69de70b6c776c33b065d3b960d68291024510f6259843d0fc53b7e01e80c900d53b6e245845f08920f143edc7d10fb53b668b4840c9daf129c2064ed585464c62768c3a908a93b3e2ac8150852705ec14992c49d8f05c4071810c9bff01340bc8dfe9d87032c0454ebf876e1a9275ec567230507fe14481fe852f0a5c13481bd04913aee2bb84510e793ae647a86d69d6f19745a34eb59966199452d4eaf996e199452e4ea38cba32ca74ec0d90ba93a6632e8c949d2b19744d24e879d0e1ec2749c65d1939377619b8ddc9d173a2c747c0f301f626ba745c94d01ea2b0a743c7e70ab93a168d281689d031b9419b86f89cff138473ec6cd0d4939ee38591708f1f1e3c21f4e778d9a149a43dc67d0cfe21ea73ac1811c0d39ce35886d08c7b178c31e4e7185b20bba1e9c3d307c600920b0c01302c139b61a9837e9cd701140494e65a0da41e432b90829cc71b0c72fc7090db5395e03b807b03da09ea722c1df05e9390684b8f5f04aa42a231ec63d231d249605880a500fa01dc72f4923833a04fa48dc83f2229242e0ce839c920b13042ec48ef80d2050a3c4c7890fba13e2465c7dd0f1123162a388c181ee228e174889f8f3e212c36a489d859203cc17448998af235d244bc8410f3249e244ac62d0c15224e26c84fa86ef01f403c857506ed223e26b852f09f521ee27d87ad85d2166e3cf87f086ef138c2b7430580ee01ec13d4031815e02b41bb88b9060a00c445c87ad0e12166a3d6c0ad0032049c0188e4d123d166e44f835512490c1618288a3069a223a018c07b1172166c05880af00fa01e433b80310f5a21ec3278651200921ee03c90168f5b22641aa891a806302b400c8127117200c42cd814d112621ec3d6489391fe0d5444a487b80fa1c542ba889306aa39b4482459b815a02bc1bbc3770b35218648b865f10e9166e03b80791c81137e485865b122d00c60568019024e395c45c80af0062137c1bb80ad0032049c72b88951aea047c477859a8f5b01dc03d831f1e9a058c7d0459b80ee166c817819d112e1d167de81631ec9166e03c901d112e06747fc44df9172225407f8e4f118900c60568019024e35d445c80af00f2166c1b68031111e0534451834d201500c600c80ad023e04a47228031060b0d1c731403181fe053435b82d100fa01dc036807b00f2137c1918f7d20063cf43d687b100621e943f38e4f1ff20c14460886122be0a2426c85431e12157446580bd00ae12442c991e28b3702b400c81271aea22e408f80af0b361c2c0ce85d50afe0ddc3a2889c90d7467c42c474580f205343a288e706aa3fe23a2c14d09b2157440487b324e6248a2cdc0ad0032049c6ba88b900ee01e4735859b112609922cdc07900321d1405681271aea05342cd8e6510f601e403d900100ee3cec19e82f50d5a077c435825506b2401a732c6b705a2053407f8e65003202b40938d7506aa3914736c53f11cd1c9e39383009cd722e40a680791fed21ee03c88e110f6053407d8f7a8e4f1c9c4254e658646467c3d64e6386aa232a72fc4d10905396e2c2855c9caf01f403c8e5189d215ba477c35511fd237e01480572552200244bc8df0a7e23ba449c8930a7e225a727c6b705a20d1c8da4e4d8d8a46a26e8c33f1ba1392637b839c9c8b01dc03c82649c83402c7aa81631f5509967d9901102c63d72082d203020907163cc826505d9070e0e181c50d4938f640188130b8138e606d84ce9c6f15dc6df4e358d721c02718c0d7030202e2716c0d71c57060c05c4e29a186106c86a4e27894e1042712c4990999388e0db82469c3f00fc0354e1d8c6a320270dc6631aad3866319862f18f5214e429883e9c2f13ac29083b30d49384647a910e9c1f49a42ae40098cae0022706c5590891382e38386f89bfb06046fe4e098cae112a703c07b053e02e2702c0c300a937f614c83749bf7013490f4df984aa06c494e4df7808e00926fac5e91be31b2c3524def815602a433b423d85020ab411e929c9bd7061407281269bcf12942084daf893e36ba6f2c6c723513786066808e9bbf466c3e24ddd86c20b6c1964ddb86aa475a6d6c19d0af236b26ecc4d70a5213ea6ebc5c10fde21726e8c2bd0739373e0ef82ee9b871c2437c4dc18af2142a6dfc4e90ad536ee1ee918e9b6f142c34f918e9b6b138c2824db3853e0dd26d7c3af081936b62ec85d5073a22b41cb43f78c8e1b6a1f6c3ed002e0fda6d5c5850b81369e2ba84e30a0d369626b87eb09f1368e271850a864b0d341924da183da0bba6cfc3e50a15366e36683149b2f0f7c6cac4e10a1136462c585330b8136361ef850c9b0f0cf46c2c1e705e9360638585d09afb01a40a24d7985920d4c1804d7589c2141a6b8c2d305e535be19e82f09adb0f943074d698f5a34b68cd83569a031b3408b831499f714b48ec4c37868a0cba5f0c5e5231d16fe40985be97631b3408b8526972f0f7c8c74b838bce00925b1c5850abd2d86034843e96bf46ec4024b3d8d060c9a590c29f06e52c662bb896e9627204c40a87eb108613ec33e86d4950b2a141744b0b8bce17940124a858cfe1b52502c4e30ad125be35486f892270cec37c48f5a5260dfa0b5c0fb02d523ce1658326916306dc124488d857a0e52431c07100de)) (q (ReplayFast.packedGroup 6 0x4b1e94386d4a58b14dc68152c18bce076430552bf8daa07248ec4cb58d621acc65a52bd8d921a925a0c65d168130de8e68147186d1c8e39186d290ab0d4c42a52bb81ee13ea95cc04707e532c632d8cb0a56f19a435c86fea38f0b2441a91c694ab082c52a52b581ee47da958c0f512a94abe42080f31e994aae3d68500a54f162c37f52a58d8e0c4a394c6330a6e1ca436a52a38f9e185a360c2c90d821c72573c53f15cd4a762f086690c2d283e32f8a0e9707184430583e917054a6694c929d0cc6338a94ec65f253328d432d8a388fbf1f7c35d84d70b161452948c6cb062d45ae8b58dd8a47f48fc887528d8f06421a945c07f02d92bc63d6888e93e34a2c4f8866315e14a2e32d865f13dd494635992508127010c0495289833a175275fc2c905cd0ed61da8ebea50314b429f8d02945749fc6a049e98cbe19744f44a29945228aa655c33705b60d841974a558d96421a515ca550cc619845154a5594aa19946554a298cba196c32f8a28956b27c43328ab4a4ff14fc93dc0fb23ed49de021808ca4b70b2492d5271855609d2937c53f23ed49b63308c2ca4d3125c2e852678cba2fea8fbc87b23ed49961a991e6a4c3328c69d86611949328e32e865b19452ff632d8bfca4bb4724368525b83920b9a92cc4f102ae15aa92ac07f04f9494631786d2a49f470427f51bd8b1646f2687cd3f0a52343a925c3af093e115a924c65b1a0538d63348e34a48b078c13a523f85924a0a91ec9150cb6242222dc57d08de125c28584e509c6116a489c6e5122548e61ab82e905922c3a8c3c33f230d48de8ec86d4a3bb477440f522fa3921b5a916c6351551489622d8497090d488e9118c6f0a9e2732911c5490a9a264290fc0b506e94876638854d1325134e2e084d30da133e62c58cf890731ac441c4dc3867e370a682c5490a6e34128b8d1711ac148661a38e10a4270d4c7085211830e0dca2dfc8030b7d483e32d8d56a41b0d1417f44c3898602e2705c6a71c15482695586d4a3631af41a987009eab17843598f5490f346c443c520586ae47249425203a3661c02900c3dd0c7947fe1dc918ea3fb0c548fdc18523f303940ad51f78daa439e42087990fd6439a8f9c3b90c1d47b606c84d0a3cf1e6c8d751e58c8e45327e7c63b1f9d44ee15e913aa3c70dac18a4267845e099c11651e18cd232028efc66919d533062c2858b198147763348af6a3b714cc2a48c4aa3b33d3442051d7804a0b8c8e5c4ed0d49471631a8f6aa3770e0c94986d299f7135c67d4c0b8cb6302a8dac0f52511416e82d81429b871a9c6e151a591e646c493c519f90a61b5232cc5e10cd219628cac34d1789464e2c585c0a30f0af413e51778982174267dc0fb19f545d631f860aa2e3196c6aa4cfb8d6a33ea7b1cf63221d45ae3f8879f235d459e16480fb2396443a8b2c3e91f7307bc3074fb59f563ee437e8fb4a2af03ec679515582fa02e28a9c1e30c1d45360f18610a28f14f429f8c7ca27f078c305513b83c609f27c5c0fb1f161402898d11318690a760de829d049d44be32d8d0ca25714f429f852918c9447629989a8a227196c61750fd82fa069a87dc2bf04f943ce32d8d3c99b7336432d8cdaa1e3196c67250ed95ee19a457f50e7a38213ea869c8430ed5434629e853f1555433e29f854112a542d6579865b15f510f6062843c9bb71af46ed40a380e6028a839c03920e53b6e1d08edaa15f13a45d850318d6a40c27e8c0331fa13b3e0ba8ece9cff1aac73f4e1d8c5e3872856c0db1c4938c614c8e3090230a2c4084ed789163b5a7f4c1891fd13b560c58ed4a1530d4c8db47bb83061eea400c0bd1001429603886e300ea48da84cc6e30dca057c01091eb016a116c0c380809caf0d0472b50938e0e3932847c04303e5422e25482a101711c963929114a10f0b6c189488f81ee223a842c64b0ec541ce27b80fc89f30b9c34184f8a0df47bc02a50658d460c5a82dc1450249414e0678090a08b063c2da41ff836207fa81ed03d1a9e198465b503d8cba196c65650318a5a135c28c47458e8a4072816c0fb1282150c4a950298af2141a6afc6bf0d6a1aec6af501793ae26941e189b29c331b34365840e954f2a9c07d8c5098f331f470c8c788217481c085500d835a0a3c0fb474181921d02805c4e30ad54026060848f0015401e35283ab200b17ac0125003874e21ba76bc3a108be1122702c61f1dad1e0e0de87828ceb00ac70241b5836a0842339c673016e19d2800c04501153ffe29785350a76337a7fdc041087601aa7fcc1a31cf606827aacf550da51dd639d877503a53fde2be850a9fe3136427c4fefa38a1bfa7f4c56702b53f963548e7a9fc3369c1f74fdd8aee120a7edc6cd06353f5634f850a9fa715f41954fd184be02127e7c5e3231d3eee2cb8fa18f721d5a7cfc7eb09f93e660d681f69f171fc43cf82ec9eff1ad436a4f7d8d3e183a7b6c28924a13dae42992849ed3097c91d4f67867e09f27b2c6b71d5646ba44fc89f06ad3d8e4208799235d3d5638e883e9ea3178c3054f4d8f320bb27a4c57d1ae93d06341867f0a290c2e23e830a9e7f13846cfc57d1b3d3cde35886fe9e6b4a1c36b4f31869a4732797c79905cd3cb63c5872c9cbf1b1c72f4f2981ee140242ac2c910a93c7e97482b09e370d1418d4f198f160f1278bc64b0dbd3c4e7c4812b1fa1) (q (ReplayFast.packedGroup 6 0x33046935389a71230f29d9c2db26714c863669320a76306046d953af85a637d282fc54d19213c4e82f8f5f04b2425a786cf131e194eb61ec93ab89ca142a9d4c67f0e05472e36491caa74f01e403d9172a74b425485382551eb94e8e85990c50dfa43229d0c18f065d4e76371939ca73f0d34191539d94a639f29cdc49b0b6d4e661a38a7899271a54649424b852a092a73ec4e91cf919c69b2840a8adb19c42b64247852a091a9cbc185024109360db824ca72b0b541785393830a039408f504b8dfa16f4825539181be041a9c7c29f049d4c5698a8080a71b0c5c189818b0241357e3cd82e69a2b357c68a51dba3b615ba9c5c4a5081935e635e8d78a7132f9c1a38b88a70f0d341bf538588a611fa2c6c58d06214dc685c90dd0dfa4382393c6b10e4e46fa983c6cb14a61a925cdd3711735410e9839042a7070c5c9c0c0e90d494dfe853905d04a6425285bd0b721ad4df636691caa61b182c35082ee94a70b749864a239446294c29e8a3ca64b06340a1530d85be00924c7c98f13161534627498f8a8e14fc4c7511b8d62446a87bd0a121ee0c7c8104fef8d623fba5cdcb9b06aa2cb267fc4af0b8933062c58cfe937733044dd530ba61a4c2c9928cdea6f339c417782d7004942de86d86fd216d434636684ed05be1a92646cc8d26f243429bdcbbd24f22b32614c11706212fde3518312954b2a945fb8c110a7a30a2552caa50a8614fc5f74c8d991a33dc29e8d4aa6f3150c29f8c76a6df46c49b78700a6ef0d3419049c5868e25d24ddccc30b1e333a4dcc9b9138a163c4dd5375939616044e15373971e0d5458e537186a64dbe1a68b16a6db30842c28c2890b31e9442c536b85be0c4a9b4c1830b6d4d8e0c0837291df045c47753618a7626ca629d36326c215142978c64936333cc4f2852f1a3924ae4d885430a8e24aa4d8ca1b0a9e24b24c9c9b10a86151c4c949b198a6153c4d849a98a86153c4d45367a6ce14b42a3892ea6cf28cc29d892c943b4d9c2a1852d14394d9e5198537143531869b385430a5a31829b3cc530a6e331a9b2c6c90c554d8e66589b50a72315a9b0c9970a5627029afca3d148e14bc49b535d8d624d6e35a8d1ea6b31ac435b8b86a6af18bc57b53558e0e379268ac6b91a294d4e05480a706e94d461d3840ea69f08bc70f82288c6318c46ad4f1b8d763c6a624c58f18914d360808fe6a32f075c1774c4989b6465a1e1c3c31891383e78587008dff1aec2c784db1c1e1bfa624c3c118914d2e26284bd017127364e6853b1a054d26299854d13794d1e2998cc4955f198455750058d921a942f4c5e920094d1696680249e371fcc88b84db0b1e145c38180ff1e354d0e2c78c36a6830f54285533f8d760404854933d94be145a61bc841107e200c88b8c370ab94cee54788a91519467e358919e9073385441c8858909b14cc42641d783ae079401253398d9a474a616c65f18592976331865b14b9471e35b91c6a66f151c29689baa63f4c7c3cb533587860f04623533382ba1e4c2cb5331859203dc1744dd79bae1c0a96bd2d70cbe196c52b532f8b0a162c67e4ddfa15246cc75f49b98b0a162c4dc44c39bbe0ba225dc4bb09854cb632586d8a65716042e053298136104a993c527094a16d23d6c0f70f59446e88d86d4a64b152c62b484d8d6a213271cce3901b602dc16253238c8a1b62306c1e70c194c8627586a4a63f468c2ae531d87a6463a6d9d1731b660cba578c0f715e14c6e2508456992713a49754ab58a8e4ad251cc5e30c1927e64fc86650cba27f24fccb450cbe27e2512ca250cca197451c4a259926197c51249e993d22ad27edc1171fb5008e00a802307dd396e020822a9be31aa42f18df0949f136472d4a27944e293a98cc1e90c214c5e1eb860ea61b4c3498553138a7e150c2a3898e947733b432f8a3aa61b15042a28c74a1a333842a48c5895d70b2435b82fe954b4c346044a9f953e2aac575853d15952a7e55290d10a922a7a552caa50a862b02986c54917d54c2e4e889970a7a26d28edc4a10b6d44ae986912b23b64c2a987c2e1065909160e3824501714c36989930f26194c4e6618cdf0a6e313a987c52d0a863172986cc750a563422985cccb0a62315a5bfc6b10d6e1acc5bf4ad78bce07643074acf959e2b8c2c08ad6959f162c2c28acea6130cbc198807b05c14c1e2a685330a922632821d0430a76153c62e5043931e14dc4dd503fa08616f481f42e185c20b8c0124b1f8d6e1ad458f5225a44a1212982c4852603033c2684249852a0922882c1e90c193abe6b1865f14c516fe2c085bf220928b6757865d0cbe28b28e0d1c10ab94bfe698865f14954bf66b0865f14c14bee31d86dea5f3197464f52f78cbe27fa97ac6cb04164bce2f1863f0c554bc626a850a9e1f3c3c38052ef8b1e3cda513c65f0cba289a976c62d1b6d4bae31584a708154b9e1ef863ca5cb197c528528d86c23774366928c9cc71904731477d8c821df2971c6cf25b749fc6b04f91834a3e428dec52923794b666ee83612519368e2ba8da2a2830ea48a052d79a9e198c52e522fa45e0bb24eac8410f322754331893393fa227449949d596ea22744ea4a4f994a199452752d58a6615246304a138cc6284a869d0d302cd33e62c28cf8a5a70d4c70a52d181e64992966c6cb0bd61a92965c58f0b0a3422964c58f1a05) (ReplayFast.packedGroup 6 0x48c3bd80f10e25003e01b86130de61a2c3478e9f082e3a947298e830812101c3ae84cd009e06b4141948308ba4f5c091877b23ea1c647e88db108e63a8438a80750742003c06e80df01c200946f18e01048a47a26f4ce9f01321aac6f44ded883e10947644de989ee31526b5c1ad189f0a0c09149d381f6313a013cd830132009c0948aa713a61aa43538eb11d3e1934309947f0c3e188c02280471d66394c6d88e3b1dca02f483749d39b06026435584f7083e3152013caa70d521aac013802b0072366441e8d88813301a404c8144813f11ec3ff4099813e0264034852302810e360bb9390813f01a420a8129154e027c7588d831d5a10cc015805b1d4a1cc42de878d0aa1027e27b8eb1085e3a7a04cc9d3082a04a42dd948b0b920e346f985510ff61f5c3c6874d0fc61cc4a3c8069082a04a429180991bd237b46b58055818a015204cd3910132027c96f84b91b1d37ce034948b0b920e342dd8415025213dc6c48ec90056031402d872b0e6a1d343db94790a4637a49c8809f09710e36a4585c9032a16ec034841502522a9c35486ab085e3664770802b00b61cac398874d0f1a1544a3d85a10a4637cc06f9391071a027c709843d02b611740b0548b8de61bb42e8842d0de61bb42e88aa7291613dc2198ecca9171bcc37685d10b7601a420a8129154e15443c6873108663b346cc803900b5520e37986ed23f306542d485d4a28f1bcc3768195031e175269fd1f91b6523d635b88f494471ab435386ab153e1aa451181cd19ce451c69f4aa7a9062a9aa44c5f91bbd521e0208830a8ff1aa43558830954f51fc35486ab154e521c31a8ce4954f1aa435586ad0a862a9c35680fb2459521e3558c54a90b14fc2a389cea90751e420186a7290a356c35486ad2906521c07d8aeea90f520c35680fb26ad5216a3f862f29061aa435680fb15e5520e35486ab290333943178ceaa8ff1a9c35586ad28fb33cc07d8afca8f351e4a3dc6ad01f62b52a3cc6ab19914dd607b89e4898f1bcc37684c7033617624e9c6a70d56444468e49b993724dd44e954778d960c6aa3ac17d24d549c61a3910906fa08cc938547384860cca427c015109d51c6321822ca5bb030c96e53e381a2068a9bed37d004912a625493e2a8df1b1c36d53a183124e82a36c2cd05d10a0602580c305020572a28d45125b9111627182db02ae11129fdc6ab0dc64fea99ec5851e6d1f6e35d933d0e05112e2b9815a878f0e8422587db078d023e01e808ea8d713845d847e9a316135c3f4546986aa0b44190517984be02fc8bc41fd851e07f25fbc69517ed519e05e8058a8cb12642085463841608a2a30c57d0a19517e7858e6c9d3b3a742e851959836465468f47758066097c3ba8fd0a8bb00741f8545b81c6041aa2cc50709ce0482a2bc55702b5515612a82810559514e303942ea8a34ba4156544f892e1332a26c42d2005512e0148056a887004ca21544985a20c8aa23c18902b151160c68124847b06bc129823ca88700841f842b385020aca820c6c71e2d40fe81f9040a8834a5c13481c6a87f178c31d860aa72f03949cb543d893e0ebc20951758bc645d2181c04d009e0c0aa1dcedf044d50e607b8f08a4d3168c9348568a86f045c0a1543586260c5c1178365058619ea78fc0c31e3e0162a01c2cb280550ce24584b4a57f4afc30854318a9a48daa17c04703e51b6638386d8a85b1b1436f542b8d42182aa14c209017120e62998838a84f079c17943b78d3e15ac2b783b726354d9e35186970a4d4d7e9b3935ea75f1ab49d7542586ce0e4a42dc7cf10b536962968da5237d508e0d181a10af60d6238dc3a100761c6a905c18124154b0e02592c2a8431b84268541f818e0ac425a87b70f2950760bc851327210e960c783a4a83703947f4438d82e2041a1c3c38d070e1be222ac0cf092e11cc046801708a95026a0487c2a01715d48055419a0fa0bec85c541786ae50562cd8dd8a827030c02c486b8d7621ac70a54118ede059aa07d1b306ad5036854940b9e164e1aa04c7ab2809501e07d91aea80b0b2c19154038a9a4f9aa00c7ab06414b1e29f92c6a7ff03ec28053fd85961c729fdc5750df14fe6046827c9b4b369442053f78682470a11cc1ad0472403289dc33f227545de2bd91769fa302fc7e850ad886642b29cac339272936b638391a886e31c2c6d64237846e0dc2816c0f52059015620d802f00ad000e02a800302450b0616082b90171223e2bc85d88f5b223c16587aca7eb078c7a853f381e60d5a6e7c3411b9d4fc68c792c107a54fbe07d8356a7db47449f5d19d06ad23d647a86d2a7d30b2c9f3c0f311454f9626c80f5234f13ec8d391d0a7c70a6c71644c389864e1a9f0c06927bf045c0a0510585be0b742f183fd07a6441452953dd9ac2197465d412b9f663c8c0958fe690a7214c73953db84fa09ec15c824ea7b316148db53d780ee01f424253d580f201f42b753d39b5e097423f53d182364f3e9c58526a79b046c18b537d94a64df29e5c10f062d4f261039210a78f0f948c753c58ec2488476353c38bc64bae365820b25d5023e064808ea78317941ec918ea77f179c0ec820305ba071a9dec6a10d260c529ddc5e703b2080c0e353b9862e0c5410383729a2b1ac468a4a1d8cbe28729dbc4d909fd255e1a68956a76b063c1b952cb8bce076c3054cc1a596)))) (q (q (ReplayFast.packedGroup 6 0x1342509c65b1425270e07d8c12935333342a389c2931b263429b89a8931b263429d8547189526364c5852d13194af62f192bc85d70b2c17554fb8c8e397aa7cc22704230a8c10854f78d2e46a2a7ac36129e70b6c68054f185a220d2a18c6b1286104d6026804b026953be2a691bea9db1f249c34897912e46faa00c651280153ae8a0862aa9d30d3470a54e798a2151c4c85335a66a31541df8c94a9cb0b0c1ce54e38bba1afc342542381ae508aa70c6a922ca4e72a6fc3dd0c2147568e688570f56200c8ea54dd82b2057c0c485689c13124c704439181520e42a6dc64128dd53663858e809e5b034473a423d863e08f21e4c5fb00b63cb41e44e0d89223832a6bc20326715356103836518514ebe08b86cd0416474c890831718521a7434786a106ce101c9939307033a017c0a141d78af2141c35184e509ce075a9a2c2d3275e4d12a69c6610cba354aa68cb0b03da183aa67c09b081d474e364820b23a630a408b93b30d461a7434786a10a4e2144252818f080e02e4983829900be3d3c1134d4b8b0a38f42ae4c799982352a318cc790c6218d43198d4c8c6318c46aa54cd8d0e1a4473d54cb83e21cfa9f8c3611956039418a537989c213949755319a7e24b0458583d32631478e08982db23c54a3e1a09378a3f30f9c7fb4fff8dae04cc3ad88489ea71bc437b91f89e9f00fc0a04f458d6234da6d0c3411b4138ae07a80f31591332e07a80f3157d330e7ff8ccb0a8e1534661494fa51e253a70ec07d094238aa129ce1d1ea63d141298f4e99973ffc6658d08a99313040d44ccb9ffe1504665533782fa056a88ecc9f0cc234a27bac5811a3d3c16692932f1a6d26b619b8396933f267c4f2412b825626b47ba81311e0926b6097812d1df9267e4cf93371359267e29f911c9337266c4cf853f134d531e8b785b6a98b1a543518314a9870cdc0ac52a58e12397c952821b0729452e0be81a281b7036c8a554c185924f9a280c0fb239e1402a5fc3d907d64de293ac6e524ea0dcaa5ec3db28c12e5e3498b96a687136c9a151b3a36646daa5dc65f14811c9e1aa82d1020214ec3934da587723692a1cc2c92872210488a524d831e16da0f5c1eb05dd470e377847f249a12128a0c6a10d260c4a848c1e322e9415e246817b06b9415623a914092af255c4b2835306aa259a11cc0df05f608e270ece1d2122096482b4e1d84be095482a433d867a470a704c3a11c1131e663c8e1d191152e6017841b262552de1d380248eef06b4016931303a61ddc39951ef8172007420648d991b200b48f754b58766183a5cac3a71729498e06d9262a9670a94313821108260bdc2878ec68c530bec0fb46258c4a18a435243359dda1e0c19a54b18f6e4c2aa57d235261552762de848d2939498e14d9262a95b070c12754ab81ae0a329c0c0e7270147be8f78058851701cc14592429bef0eac6fb5389831a0482989c0c500b14c2e06384b89ad3159c8c04bdb9ad250125cac42f1c092c96985898f931e4c4c2a78549135927166098b9d27ca308a4c3cb7918620d1c5ed45218a422c941aa8b948a430d4c1a68b0e8383147429081c092cb255c4e28986836b06d4118495792ae25925cdcb9b27112e4e8878b7896472c8c1aa8b92a9330ceca4c54a9982203ec54d4a2f8cc228baa53cb5f136d52965298d9aa94704540a049eb823a39da493c92701e603d44f54927925a03ec49354a182fe0482a4fc74f1492204246fc0bd11bd52760628425097248d402b549b85160abaa3fc04528fd5266199818706594ac60ca85d292b306542ea45638312158c8f5495792ae25625afc0fb2561156e26c8b5f0ab52c361a6835316194fd62da856d0171468607581589e972d4c5de83471825075e0eb82f2923f10b48c748e989be23a44304911841608ba474c62d11d2078c30883dd11a923a6467891f0c5a18cc9fa891091c3079c8ba48d591aa197448b48dd91ba14b429f88e891bb237429988e09e73135c29684fa916701f403d807906620cd437b86a30add08d688791a12211020e11a807d00ee01ec03c80831e963ce4221814d1165525e2be83e527ad52561ef832aa92715e46c6545fa8be42a2a47c07d00ee120a48fd48f123d15b637180b1015a01f403c856ca91f02c400e862d291e50b4209549180ee01ec378827a9e2f1b0c78b548f8d8618b436f44c38596130aa46c6c70dbd522e16d93a6a90701ec03c82db0665223619f888ca8f701ec03c833b066121d643a8917046a22e2a3ccdaf04ba120a7eac57d07ca3f546b65447804213bc40694470ad14dd619d92a904864c3a954c02502ae4c222d1c4510b4615a27dcc3eb1f7147a613d80cd011941be2f381db1ad9383e1a68e0f270d03c616780f105d13cbe1a69409270d3b8695488009d1b2bf49ba8cf2804f106c0134e1383ea089a700c62f13b937ce9ab8af29bd306046cd4aa7903a3cbc34085fe932703140618e8c91b74c44315410981be04220d9c1ad03660b9a46cc1ad03f5091635b8eab1d7d037623980cf289d026632d8992801f003c07a80f30d561ab4564400f801e026400786ab01f626ca04cc6ad12a1009e766804728fd003e013809900be51fc5538eb10d4e0264013806500be37a4354864d044608741128e3b0c26003c74f80370d521aac35684f7198a236c55e88d90776072c7298e830506) (ReplayFast.packedGroup 6 0x2ae42018cb5133625e45fc853f17f525e631686d3107e445c4bc8f311931266e5d0853f174d25e653e8f311575229655c862d2a5a25e44528bf919522e824bccbfb175e2e9a452c62d24fe54b231ec8270b5642a42d685a10afe0cec1908da7280a13a437b93d506820cfc37a88a5259618f44bc83fb13352e3635082df2639266e08b86cd273a4ee47a7942a92f325e44cd8ab9151f151c82f4979957232d436a884110921e643f78c53171a25e49f98a8e8c7b1bac31e8df105be0f4a629cbaf0b822e9a5d7cbaf2a963262452d03d104f16ac85485a11b4e0d04378951d18a515066a3854119e516ae85485ab0b4215fc19d83211b4e13a437b93d506820cfc37891b31c9a045c4138e51075e2294350845729c2314e85a95470cb633b496d8d44914b36bc08b86f11c9a1b3427486eb23ce37c41a29547241e196c64191c51ac1209e2d685ab0b421b3427486f50dd6159c8d0815918a6026c009938b0bc6479c452885109a2209c81e51b3868242a42d08da7280a1bc4a6d8e4d164a46caa6dc33f215216840d28da706421bc4aa494db164a40d2aa4c6f70676511c85485ab081954ee1e08500975f29f4aa58aba9573325c55c80fb175d32a658d8c99995249fc64c552d951e29f455d8ab9069a214a9f5c6f7076e183a8f3c6f50dd6189418d51b3934a2adc7158c9523ee32ea854c32109d20cec37b8dbf0bae39da4e1c9c3237e52a25c4c65b17bd2d2624a953c967713a487e81a70b5a15aa58dd50b237d2c5e9f59504960b03ec4bd4a698c8e44fa382cbbd24fe2f9a1fbc0fb01e625a2190cda706820cec19f832107ee2e643828817977203ec543470597ca499454343f7864242a419d833f0dee369ca02834107ee30ec40b835517f22a3c38280fb0afe46cc1ab4817a152547419d86f72152424475d944708190fde37b833b21520c841a383f70e0a15fc6d3945f19ea03ec8f3470589d236fc2b481470bae48c4293915903920ebc24f916d0c1e10bc30543f786420d1c37b940506820fdc55d945f0afe39b46df87c3028e54b21fbc33b068242a419086f709d2511c1fb857f0ad2547440b43f7a8be2bfa190c34114ea0cfc19d8341280a369c8548a690de20c84583927f07ee2c5a190c33f06760d04a028da7215229a4378832116a649fc1fb8b8886430cfc5958da7069a0b2c27486f7098603ec797837f028e1f0c3e0856b0f56445c2bf8b4f064219443824a69aa762d2458d8b3b14d22c1407d84c2aa771bdc3788b6f288e1c542d085d10982205a854cda706820cec19f86f721511e6e16483470f360ba2a08c7c306fd2edea038bb6a15342a4907d20f1ac542a689884e9215215fc6df81470bae149c36486c52a76504432d8afb0cb655243cb883f1d7e17e49428d60aa931ea4aa48bdeaa772d445bb8b1514ea2df45c280fb2a7542a6854885f0f9239b4aa65241a4821d52aa4d2072a9142a6854954d96ee196c5c0554596420a74188540f8cb627829e4c9e1197f196c4eb4c058dee35d25d7cab9175e30142618cbea73b1b3427493d5273a294ca5283b727920c5aa02cda72809205e2748dbf0bae205aa02d545280a1bc41fbc6c507ed501632e833b2a9a2f7caa7865d08ba0cfca028cf3187203ec2618d64a80b0cfc676853f280a15fc2d08c271a9203eca078f30aa9f553caa9865d24f633b2aa9c65d1ac155461dc8500aa9f1974aa6c34115f5552e1a6919eaa9349cc53a4a2b95e6339493d8d54930f28ac67445218a42261aaa2c6f1068219846d395450b42551e5798ce51a7a49fc7268d54a8232f646178af31aae339490380fb28221ec2aa2c45d280b13a437b924b0ad1481e1a694049edb5124190945b240e3db2a6ed4dd0add550e075815eaa83136c2c78514aa7f44bc68b4b5d8d6e1ac45ae53f1998234e21b6c0b5016e02c41708a5306d91f7e29587de9bf30b7c9f84629850637e2147c28f0c514a9e35d92a6a88f114ca235455817e5152140c073050149a62b9926899271a7c64955378d1654daa87c70b2a1d53362bd94cc83d70d040f553418afa4d022d1c5730b45512e05e944aa8cf00a4a33520b8532482aa0ec12d283928162ba8a04a7b7129c3719181177e020204fc0cf013d4e162bc850ca7070b7c9c152cd867e4f6a73ec6b50e51324e2778c9298931aec624483b802620ea636c5772709314e3718e7c931b263462949058af62412634c2dd2599316e62d8c6d0b1631a2a9ecfbb2721400e3979003090554ee3179204836b06d411747ff81961ffaa2dc17128b554e602283a908ea0fc27b4c0bf1ed10e2e1c2838b0df1458e2b3916285430a8445850658d2a4192a9bc6930d421a64a6755358af613041ee847eaa671c5c82d5531a70e4a4ca77552f8b16517a7ffc1011ffd54b63d59448a50f4a1c7bf552b84d610faa63c183298d54a61f08508aa4f15d499355258c8e1b7a0e3c20d038d548e7858702aa4304840749028aa3f090c8b953198c924c62a8ec3dd229b19248a6551b8c92537aa8cc1e31fa9545e1058310aa2b480484889e8aa271aa489155118af6244a9a6c53b26991c9607a87251e71543e2bc9288aa1b4454a85d293270d54260a6834d23a9491619f82bd2489541e10891070659541607d8166aa07053469b5501829a34e2a7fcd5b0cd23582a7ec57708a60f5c242449d893a)) (q (ReplayFast.packedGroup 6 0x1bac1288c1f00622ae4154817f26ce45643a286d90f0e13043aa4787829a40b47bd46d98d8a1b6404d84330c8209723a2c9670a8e151450b8745171500c6849833f06760d041908005183e09440188787142e2a6ca5491d10ed6466c9f747878a862e2c5468757829a03ec58b40318b321bc48bb8757022e044419d875700624c6481e47858866247a3abc6f10dee17448ac8755886610b48c7903c8e8b10cc36c471ba65a2fb231ed32d1715166619f8c3b067e0c8460f85990afe18f434184d9029a1c6c2af833f0de2393460885990afe1d1419387b310be3cdc3278c0c8e8b1954606471b86820cfc54886f11c9a30442cc857f10121f9c3d9885d11e63cdc3288c0c8c7b16641a086f11c9a15fc19f863d18222a4435882cb029a157440288090ffa1ecc4798653181918f62cc8341067e15fc54c814d0c791bee0a684d9263e0d5a310c14d09b2188231ec55d01f634b440246219d0e51222ccc33b067e2e622adc14d23a907060a6899a82eb09dc071c1e3207900162ad80e31ea61bc437b80050ba217642d3819b02ea0cfc19d832123d6045c0a081c10b311676a6282a320c9070608b86f11c9a0bdc19d832123d604a419f86f700c2005c1d783a707f6101c23f9545011a081c15b827703c6088c318908d20423fcc3c290a080c3045c19d833f03823d3c030803d2716083c188920b0c7916660cd8373017230a403d88e9043a43da0e0c0af14a607022adc8991f660fde1a0833b102d05d6071800506760c841a0833f04a2424c0ba42a794ca03ec5834281951603ec5de427394f203ec5a941ff808e181c41e41758de23d4c1b786f70ba215fc8f5817504e62c0c53d8a17173a0b2435b81ff233d09ce58a945f15162f9c1648e110d6e0a04451417582ea09cc1a38e11203a5034a80427382ea09cc5b4814d20210a0607d88991e9509ceaa5834d16ce053480e417582ea2cbc5968a670d62467c16581ff914603ec44c937282eb404485c8355029a308a002c33b0642038c7a991eb20220014853814704e20992002c0e30de21bdc1fb89590baa3a740a381290b760c84287833b067e09cc2ad82810932460487f8fed1cea05d4a2d909d0eaa1d5c8fa87b906de0bdc1b982a3054e4224002888b220207fc334859c8ab7045c1b742819fce143c094817128b61d5c3dc859921b909ce07186f70de20fdc2ea81290b760c84287833f04a2156c22a826d04e60a040b986210df61e1c38d909f0e8a3f7a3c3d0691fae1d162ac84911f76516a38dc1290a1e06bc40887872442516c7f346fba13a419c7f681af293e516a310c50f0272433414281731e46012c06190dd00e215642489332850343d4877909b02ea1564248859710161e4c910828128b63cac8af8fea8b33156424885968ab7051c132450183aa078401243f78b9240d20e0c6cd24365292084c0af06e5038e44c80e30a4604220a5cccb135603ec4a441098676038c2d4833f021221440d0903482130cec19080e30b5247ac2d383410296143c19f86f70dea1bac3788251021217647fc80bb01a2032c06b874507ee3e047bb8fa703820a147cd82fb24823b1a1fbc391069a0fdc0798b0487ef2a4c49f93e515210e462ad83f71279070637a86eb1f023ddc7d38fc51e023ccc0b9804d050a00a45fd8fc3072240244008fcd0e7648840e083af29650e4622e846b1da23f02084c321226640d2071c34102960c84287833b067e1bdc3788251157217442ea82a9072202d40bf81810a02166403881091fd61d1402680e328b611541368273013e1884877909b20c643a40d7871a82130cfc19d814b15721bc437b85d10baa0e4415480b502fe06041288341064214042cc936712ae0bdc366831b259e04248818fc902c63dbc22a826d21fe427c32b894e82130c8428786fd1f9a3fd40b180df02123dcc3a7845504da485488090a3063e3b3a2ccd367203e407437e895720461b34967831a8a031bdc37885d505520604280901f203a3e0437d86fd01e603d42ad8e0f1521140637b86f10baa0aa40bf818102de143c280814d19963ef41a68a931c9a25f2280c55b1f7a3ddc28080e3172205441a993c48ab703cc07a8a7e8a0316647e4414b8b760c84287834106760cfc37b86eb0de22ebc0a58ab90ba21754154816f02fe06049b391590a0203cc5d089c51f023ef47bb8fc90ab62f442ccc55923023f0a2adc347029a3b1c7d085988a03272c4ba814d203a259473f8985136d052e81a8321067616a48f5857f175e0d0419f86f70dea1bac12883910b923fe41b980bb01a2032c06b8501117a25d45e880f31336052c44c8fc51e021d147998fa7177a00a4142855b17f711b4245800a9337059c3b587672336468c8e045018b9222644cd8fc51e664fb466b850108da0ee40d48ca0975f0c841a0833b15c6255454593e511322b32154ce9d05512e8627091371b8126165af8984950b0dfc3e187c50f32210c5424abb95c64f944aa4985a39e224a4bec97d1842304450b93e5130925f63588abb12fa25ec4b384d901f6469a55dc0f3113e47dc5c74ab98dee1bd437586f11d3a17540be8ff894fb4e64545499b81e6529a413d19b104d25e6413834d114b4ea49cf4827a9520d5c54d463d964209da2d5d22d15f90c8619085ab208216ac85485a10afe0cec6d3940506820cfc413863d114a) (q (ReplayFast.packedGroup 6 0x425418f8eb882bf057c076802109e9164655186350c662b6c8488adc84ef301419083410b22164c13b814a8b270d040028273180a16442c9823b067e2a444a29531159909de1a0800504e630142c88593064208ec367833f219e03d449f82771575164e56080f5129516469f080608abb2b6429f8abe80632b341a680310ab50186139806106823014535832114da0014537823b029a14fc26c8d4b14f113d6366954323d647ec05a818723ce1032234c65d15651166008945c84e71bdc6ba8005067e09cc03086cf01e603ec58e897b08b24f845524459847609cc0028321067e03ec6048c0708d213d40a684591c7a157a27ac67d067e05341658c0d108a19541934469867e09cc07d823b0642301c0a68005181211a442086cf06820cfc4e144699006157422cc585182509ce03086f71aea03ec5a882730dee35d407d80f327c226ca1fbc34d027d0e0674c8cec84e703ec13942898bc6183a13bc5852a9509ce139823b0dee35d458d8cf484e71bdc6ba823b000a0c8413b89d30a86333c0a682730dee35d4002823b0d9e0d3464642778d9e001437b8d75064208ec29f8549189a05347978c8c84e750241bf423b8dee35d41fb41c186760d0454341b19b562a2a030c6f71aea0cec1a08817067e01841a081b101f62a620d8c33f00c203e66028c0e813f2a64079898280c30d1c708834705a21adc28786f704a235d403087ab221251241bf8e4f0f8a1f04096945b0f4a1d3c17f8a49051206c411d86530e3a13d4190814d19a501861a3941080632b042c28abe800b0c84287834106760cfc12885bb000a00c4030909304e609dc1a384591132027c07c809f0a1e22641c086b7068e070437d87a30f8621040a68aeb06fa1b4c91881f5055618b40e4822887030d1c1c08ae3029a51243d5941087030d1c2dd80f9a8221eaca2482d10d6e3bfc0a68ccb1c1e517c5a48e4e813f22641a386f10dee0dbc7468f5323d61d145808ae111062b2c35e80f9029a188427b92730afe164c2c890190f661eac2e8912d013e217c3e1901b1e7a4dbc1c08469017e0a1c00547458e8a03ec67b47458e8a3cba22cc273006209dc1a382d121260c841a0875508b20ba43cb87a92892130ca80445996022b840a692730f621dbc22c475584e600c413b834705a20c8437886f721260d0435b879b10161d5457f93871c1e204472787c50afe03fc3d285d122b20bfc20187850c2a4d5c577480b868e23d23aac50f000a00c413982770f361d5435b834705a20d04405854f0c6a22249c38e4f0f861f143d587a51eda0bfa444caf521222be2405c03104e609dc3cd834115511d561a08633155109de44c803104e60cec1a09093067e018413b888906421d54405488997ce4994544480b867e018419d836f04ee3eaa3aac6b706a629f47a58bd1059213648d787390f2e1e74316871d0fba176c2f884ff23fe148213bc33b0682226440b427380620d040308321212609cc19d8b1484e709cc13b889914ea03ec5a5814d1e5d09de1a684c314da29dc0a691d10d621d9c88b87a90e020c943288afa84e72da453c93ed113209ca0e0c2d10f321eac1749449029a226437d41758b5227aa08ec07704ed018644c81c10de239340ba803106420d0419f8061023a15fc9c387c30f821e643d591171e6225e43a2c14d0ea904760ba803100c20d3408e8f530de239340e0811706420d0437b85d11d3a2ec48ac84eb09321d143aa814d1e5e2bf23aaccd501f62b823a2c6b127c20974707813f0cce23a405c862d041e4d9209fc37f25264a12030c33f067604747a981c106820c848f5811702ea1bdc37d814d027e1d540a088890e8a4d9c2d387bb101602e403083af074e11fcaa28741056e09dc11190148df7335c07d8ae283830d0419081750df60702444c8e711fe1d5c44448a58cba2ada37dc17500621bec3788e4d0afe0c841a08810901704740cd833f06763d4c2d386f11c9a18b447480b90e8a1a8403083a707f6101c8c786308df70cec08e8f53022e0cfc9b3874488b3474457041c195fe0b2c174879d0ede202a08ec175000a0c841a0833f0dee1bc4400889908b2229408e857f0382272c4db86fb12a907060e085471a721d5c58041c1959a070466b48a58682222e5af94a701e62b3222cc341006205d4400889908b23a34452857f069a222a45cc14d0295229619f86f70de2047222cc17500620d0419f832110021bdc37888110afe04762ea82a9023a1162408c4c3069a2044570888ba8164732408c34d029a47443b391170f522292405d1d11a6d20063788e4c8ffb2f7c32e8bac82eb0cec45c81748db32c2c36c4793823603ba140c28105d906a604481a882eb1bdc37881750b5204742ea8459a6ce37a20bac8990de21bdc19f81750552169c19d832123d60d0437a86eb04a20e447bd87931dfa012c3fe85d91f623fe406288510196035c7d58f331f4a05cc142802917f611647d747fd86760d041c885c91f111e4e1a0833b07223e2437b86f50dd603447fc417586760cfc37b8f53022e1d543a293670f0e169c3dd80b90282018400b83af074e11fc15b9545011a05d23c3c117027d1d5637b86f10336176406a94368e8b340499c82a306e51b6673f83a714a500c644c80308b333d1439c4031867e303c00285990dee1bc42ea85d106420d0419d833f0dea) (ReplayFast.packedGroup 6 0x1b2c550862a954749d404d92ea9543100433b4a9b92220af496b4a95a7064e32546c3451bad2a261b380b88df7355c2bf85850df642bc69441e583ca35c2541c58b0a663fba53fc50522f929f6280946294f7339493f8af2909b2f64686884d1a5113ae275900494f3067ca724a7792ca31ea537d4451fcd29ae0ce839294cf16841e34a65a4262fc252ccc5b0b0a163c62e489f8a8e227a527c65b190d29261aa91170f5229248db486b820221aa524c57f2892051c8054a2f857a50ec8c3490b8e16242a50bc70b0b424a224f5c2c71a01274e26a9028909b053442649cb9d0a15824e2c4e12009270e8868506935747e4012444d856e11324cfc0a9054a01ac115499b815245224cbc0ab016a0682235c99708d6118c22f8f5688d742fc2358f58932f3d6c86584672181264655589410a762a824c2cc7d132214ec62f497d932a153463949798d3e4de23afc2c30ebd0246066809092eb4e5c18a496785aa373a4b2c65b190525562f885f70f11253e3cf94e2904731ec1e1c66314410c7e62b83c318f909de18f827686530ca48f544138a4a1b2c2094629904618a24a4d381024124fe29d8ffe927b07b4986489f81ee227a479c8f305dd247e2c590dc91ff03cc39c48f38d46142a473c2c915e123361a3837e917b030c90448b5a8323f9a3a1c4e30e85224e90480c3026d22261f2857d1b6d220e32283df0db61bbc6db487d8d8a5492422c0f51e71017602e8740904f01e48aa459b959e166c56c48178dda1bcc2e848118de21752400c5070dd218923f6c8011e921fb2405c00504f920067a883f28fdb3d441f847b1a7162ec23d2c33b06591e8e35a8b5c8f3744342854785a6424df23acccc3133d1d5e27884ef00491d560c081a68e8b17640c185d08e3b191ca37471b8a9e14dc4df4705a222351c68e852919e51bee69e8d0d0b16355a33ec203044d19561a08e44894714b49b044578946115a31ec15709e203ba085c17705f6042c147462180f6422a2d6c02d0879166e576858f15a1164e9648d408b2316142c08c668abb1aac46644f5a21e44648d84465a7164562230d0490b7a41321e7c5ad1b7d0f1e2748526869718c4193c64d21bd028e12a80a2864738ac07d895086430f3c636431f8a1e410c63a8535132d0baea7f8d6484ef410c4e08c650a96342211dc6970d4218aa0d8c483200211fa07cc0f9195e199452c40f98cc628ba01dc1c924f1001600280070642200413b833b00762f5437b80f90eae349a01dc3211002001c69a8801000e0cec01d814d17c500ee13b81b101f613cc003832110020ceca82876b0ece466c3f691a30f5208ec527870505d600ec479423ba7de2f3a0d8c0070642200419d8c0519aa2eec0a6833b000e200411d8bbb036209da11dc005067e309c190833f04ee001c19d86f1047630845c886dd180e0c7c60e871b0a7a54ea18fc23b06420cfc378833b000e308436e8c07172209dc9918bed0a7a55448f2423b800e0cfc61c86f1067e08ec36e8c0e84770cfc13b833b0de20c7c29e823b0eae18f211dc4f3000e00141908341067e094450b814d047646e44138804863f09dc0038341067e094418f8801029a285a18fc6f11c9a13cca5488930fe21dc4a8242af8b36224a13bc6f11c9a0d040038afc84e706248f5423ba6da30f201dc4d9112646e441b84ff0a7a160c32a84650bfa00ec1e341b19e5e33da07ccd7519bd00c6270803080c349741ab40318a1606c4a3540078dee35d40188061000e03e41ab879d0ede08ec19091d124de0d5c3cc87c3270e335a07cc23b0062018419f926f01f108ee002833f184e00c4030800706ae1e5c3d48005064208ec0a68d248477481c6a441c19fa248cc9234007867600145e981c1067630140308031000e14fc5dc41c1980a0cec0188061067e49bc5c741b1874e4e2a0b9c8a92079001e00380bf870648243e1867f1e11001e19d80bf000e48dc3588be4800f2a1414285f903621b5433f82e90f3a1dbc3f7816702da218c2e085c502e612342368f69000e1dd20d8c84110921da43cc87ef02da51b42e2846d0ee902fe54282850676094436b922f108221243b487ef02ce05b42e085c502e600cc05f848d08da22d4005403180c20014190834106761bdc0188a83150206c46ba8a7e836314fc58981b080630d040028ae903820c841a0833f0d9e01840188a93047609cc2bf881115c509ce270946b14da0d1c72788f51c220dfc07f862d0a921f142938aa310861b245cb8add24a22b6a11dc32106820cfc0188a93000a157458d8ae280630704002832106820cfc030814d23a21dac3b387710ede1fb48d1881b0f8e057c0188a910476161454e423b8b82157c2e1854908c24cea018c14d270e0dfc1c1834706960d24018857f0b82152411d4031806251ac53c423b8abe170c03a84610916031c43e82ae83830c841a0833f00c20cec0e0893d129224fc0a681670ede1f1c9c3895483830704002832106820cfc030823b152a2b648e8876f0f8e4e1c576423b86420d0419f806104762a4ca988ae2847715340a691d10ed61d9c3b888430eb2468c3d4881b0daa1b5c09a81370b82171433e867f084e03142c385830ac20c8c193807508c2526a0afc53f1125018613b806106760c840af80050d9e0d046028273153e0cfc11d901104ca05341368a930b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369c4e484db029a17cc4f3820b0dfe2b7428d45158ab600ec27e86fb12e20b2c105935d0c5a2b3c4d98da71392279c26d86cb0fb6163c35085148ab713f437d83fd0e16082c365803b0c6a18b455c8ad919162e7c3978aef18d6163c2ad83c3068a223227ec20b0d9600ec31a84fd18c6306c56589bf01e61fd42a38cc91b4e33f49f68bc50cc62914568834506fe1f0c2fc8f4c8feb26fc9ae884c89fb00ec31a83fd12aa13f429d93c88a37163c26d820b0fea215c381834528ee03fc28d45f18b1e3cc227ec03b0c6a0ff44aa935d09fa369c2f8884d130517c601d83fd26ba18d47bf8841107e212442587990eb61f242f88a5f12f303cc4bc4a5f84161b2c4b889c905b63c6c4f344fd8c6a25549ae84fd19f63dfc4d98849109603cc3ad87c912f348dc904837f026e073c0e682851e3d25563168acb19f631544bc9028914703dc36a9237114621042fd86831f3d20e678d8afe8be71e6416592790be620d22f8c9d30be113f64c18c0f09ae03dc35a8f7f10821fac27e92368bef3dfc42087eb0bed17c693c85f327f90ff601d862f07fa350c68986b50a6617c44ee884d117917c601d862f07fa350c6898839186622f401d862f0d9e18c429986b512aa33ac6be81930be22f7465587430a0a204e330917a8be314cc35a86cf0c6200ec31782cb1aba162c2e088130cc217c441a917d09aa14124aac4d701f625546ec8bdd0fe232ac486c771028e541241cc03b0c5e0ff46a186cf0c62344c03485330d6a18d441c48bda6ae4fdc3318a5a907304a4486890f11790ff601d863507fa31cc1058c63191618b441c484d81e62bc21feca5f0b4a0ff468389cf0d6a213437d833d17a64fa4574484d939e309c88a884b0f920dfc1a28ab287fb00ec52f83fd137e213453ecad527ee198c522484d81e617e4a188d1e87fb0ff4105803b14be169436588e90c5a1ad442686fb067a4f245558aff0b16375c331834513e64dac15e8a7c95571ad49f4883917c9213601d8a5f0b4a2aac42692870b162bfa555c6b50c6a0b94555809f15e317e491b4aab8d6a3dfc90492871092212c2c487ef0f9217141bf82850cc61984a0f484d909a2aaa55dcac90e4a2542552c2db06c247f46554a5f8d9623a4316820b07fa01a455c8911045a2aec2808a5f228a051252fc8e90d96082c3168069154a1a84200943492ab0b2c4aa45f78bee462a28ac6b10d9618ac333851514be3cda567c4d712a9227e6648ad5137e227c5e244fd8bf613f22d2c5a51a0e14ec4e745a58a9a14cc4df420f8cb6345a01dc6cf0076083c2d286311236226452bcce513ae03d42a38fb2923718b408b8069286e06740cd81951236081c18893b3253e08ba48dc8e907fe02e22d2c20f0076246c63d844f13ae153c44c86cf0b49246e201820e889f1b3408b8a6711d24eba107cd571a1a083c4eb853b089e34a448d86b50fe65502227c9d70e4a113a107c03b041e1b3c31883f9185e34346ab8a571a52163ca848bd9159e4e545794acf80761b3c107863114ae355c1fc8c2f1a5234342c7950917b233ec6728ae30d2a40a252bc6cf1a1a113c279852d0b4b28ac9fb8a570cbe353a107c5a51a1a083c4eb853b0d6a1bec5ec93e9067a2bca2d2c20f13ae30bc686911510961f241bf83451aae543452a8bd8841f2b3c01d870b033a26b45ec862d041e1b2c68688e91aae169463d820b0a6e2ae43978aef1a5205343ed8add0dfd2bbe2b98c9329b916960ce870b120a16946568d290b1e156c332834514ae0cfc1cb4acf985e1b2c6868d57159631ec1058537159e34a42c787db2a120b6c5ec4acf9a1a2b2c10588e90c5a1b8c6498acf15e633ec227cda719c90fe6474862d033a01a40a1811315de447c5b085d3089e0fe41354aef86ca0aec5354ae380d223a431691e315c6081c101911f16c20f84576d10d20512b8e117908705560d141be8f0b23992b860cf82c3072526b61b089ac8b4b15cc2ec85d50b4a447a107c365041e2aec1c94add8cce08ea56cc19d1af92b4616d831b272e3bb2567c6cb04162ae435681e526891f6e2c784db06260c5c1a280ff0fb52aee3658aba95970ff410586cb11d218b40348911045a2ae42808145228a2aee14c829b29d52ae616f93ca90731b2c41c8a830cce0d14a754aa58c5a01a448882bb04162a92559c20b06221b2c189936b0c5a23a41fe840314a6048403180b3014e24441168501058928461a6911a8f8b30b4508403b807634f237dc36114a900ee01d939515e600ec16d87c506c232ac0a38d570df6275c07990d329dd1bee68086fb1a1a14cc94347c580761f146a686b30d9e18c46178ab313ae06942a69034956729ec20a8907121204a40348ab3117b482436a8f231092212c45e92df0fde1f2439585c50b820dfc1429056956714cc68686cd1aea045c27091e32a4d1f161058a55068a0d846178d5706fe20e43e28d0d10864ecca7789d6909b1cfc9fb83390d5a0b6c37288e90d96082c18b883b0136465a01dcd3d0d9e00ec3188a9b109900ee01d8bd91a7a30bc54d884d18f6152458d8d56909b29ec81e88a91b6a213254dd3f725ad00ee3168bd91a7a2a6c63d85491aae46fc96b884127ee0af43cc8af30076518a54dc62d17b234f454d8069067a355c4eb8af30d62500a555c20b0d960b4c189831710a2062c0d39034954b) (ReplayFast.packedGroup 6 0x178c51c83fd27824baa3f4c3dd114916ae57d914d112d043e01d810f129216ac31987e9142600ec08783dd05a62662509c03b021e25242d586330fd24534169810f113f2bec44bc65f13e51fa61698aa88b570b4c57b43fda5ea18b4365820b094e2efc474910506250fe63328cbc821f0ff41fc8673021e0b9453f8cf519da477c664853b22363fbc1a2857f1c563ed21fecab5021d0fe6087812914fe4d74172803b0d5223a431685e304164bd49ed84a70cee2894163910505b616ac44f83fd2229043e4a48a7f00761fa40878ceb0c66315455e8380821f043c67d8d1e821f00ec54d8633021e14b46318d17157a3a4a087ca9b112e18b401d8abd0c664d744748a2d2632078c89f8acf14260fe408782ab277a0d14568920918692af6a1e9534912f18cc631889719052aae32e8c46912f00ec316865f112e288254dcd13007618b4527889783c6369430847e9929229fc3f48cdd19ea33b48ef8a9a8fd3252401d862d15561fa444b86331576078c5674aab9aba358c3198c8b1d5e1974a8e8cbc912f29fc888894926ba00ec474862d0fd22aac55e8a2d2632043c44b913f068a4ef244bcad11a2e225c6a24ad18cd2446a55ec03b0d5223a431694df2a3a0f749608b8d263207a48c7810f0d3e1a643498315062e081c55e84bb030e03ba55ed43d26521204055808a955718cc6398c63190619a454147e994fe44449ae803b0c5a344c6a1858b149e078c30883b90fd1252653f803b0d5223a436585e304164bd49ed8def1612129c05c8bbf05362aac4a48310955718b4365820b0bc623a455c8229135326a44cf4a9b9506332253fc03b155629fc51c8ad10c662a6c55e8a2d27ee266254dcc8315524fdc54d4ad195ee4fdc5274abd8d9a23a453e93190236299a53fc03b14fe078c55e4acba4961c5253fc03b14fe28e4316861107722b2c3198ad9159e151c5684ad98d662b3c36a88410fd63ca4568cc5529be0e02567c9e1132a1974a6f89a4959733ac55a89dc957b29fc55e8a3b0a8e2aea555c03b1556442c01d8a7f1556078c5568abd94764ad455dc9e10cbe24d2555c03b0c5a2aaca6f8a7f155a2aec9fb8a2c957700ec3168aab29be2aec4ccc999156d2aee555803b0c5a537c53f838123ee03dc559c9a50cba2782556d48519ba15344d94443956e2bec2218ade955700ec53f8a3905a61b3c59286731556265462a8aa91916320c07b91e11f992aae3198d4315ee49fc6754a7fa7c200ec53f81e31472293c3198aa399062a6e32f8a2094ff4f8408b803b0c5a182c2328a398d52178c97a840727b6434453f499f83d2076401245ab853628e42d5899e94ff23a43169175258207a40124a7da30254d252fc62d0c21293e6ac865f14b528d605480b7099d28963658b09177e2524a3b48958bc62252184c3090281284e034823092f30f7c4bc49ef944e14fc51249b78d9a4f424d4c3a7231d0b4e16994269333197457d47b189c21ec24bec6cd09c21a924bcc62d231e1a7c284495591d218b44a3c61107ae2e0a232c5e508c9250605580b5034d023e735808f087d246e4548ca2917b19744d048a3a332434244bc58b1bad215e2b986f8909b27bc51a927f1499164e2c98d2290734b5463846a58d561a94374850690270ee48c547f5a68e33623efc36906d602e23edc313062e0da433d47c58afa141c37fc57d221a0f9c286456f8b6e06242b745f78d3e141a2f9cc5f0a5a31422f8c5470a8625022d5c0471cb5156e31a8a4e8a37146c4a2853b1579146e2968547128d14564d4852d0a7626da27ecaad0c6a2bd2227cc590c6a33a2204c9db0c6a26621fec1c925050f0e50987c483af46fc3ef884880771b3c01d81d7078618c41fe862f0d9e1024317891b13ba2ad445e43fd878600ec0eb86cf0c6218bc36783fd081333ac454881287fb18bc6a1927f11790f0e0eb803b0c6a0ff42278403191626541e1889918a90f0e35886350d9e151c45183c287fb0ff40eb803b0c6a1b3c37d833d0806322c5cf85ab081225f42fc88968813082c474862d29aa4ce4614823b06ce10246f780b887fb075c01d863511d20ff420184fc87fb1b3c0eb803b0c6a0ff464586b10a2a265442683c28a2b23a48e944fda3a625f21fec40303ad079632d8cec83af00ec31786cf07fa4d740f286311a26075c1fc88bd0c5e277429d870b01e64fa491b8bdd039a0d844468a5a83af00ec31781e5117a00ec0f2862f1866344c0eb89dd222a212c3e488490eb614ec9ae863512f1075e01d81e50c5e30cc68986cf0c620ff447484fd19d6075c9ab851b17ba14546978d5d0b1e2b8c34a866114fd146e3178d1326ba1b3c28a8d2f09b617cc42b85f11ab914566da881289fb079401d862f1a2614b42fb41e5807613f453e84fd03ca0cf485a41e58a2a14ec0f284fd04161b2c1fe851b0dfe369c2ad911515be2a1c41f82db10711bfe1698313062e062ca90455b9532543457f451b83ca13f454d8aba8a2b079427e803b12a24fdc331893483cb13f41fe803b0c6a1b3c0f28ad9078716ac9fb83c283cb082c3658ab911d218b456585ab0d5a0b4c0f28313062e17a40898aa289fb00ec1fe935d0c6a0b9427e86fb0a2a318c5e28ad9137e03cc1ab879d0ede227c6d391d119f9145601d935d0a2a14ec42645158ab613f437d803b26ba18b44b885150946)) (q (ReplayFast.packedGroup 6 0x33941ee838089ff0b241dc800701f6501c95587970f3a445c3d087dd09fe136458383dd137e44c449e862f0cb6356249ecd4d127a483a583d24b159e1c5464f865d1a61222631680070c7a2d8401d85f9170222241ee8eb6960b1c2c94a45f9800e17e49008a1e9457151c9e445f9800e100c2fc8a190cb633b467d8d16937f1c2c0ce89048bf31b3c2fc8a2a8947128c6648547137d2c0e1ee8b60943f424451649ff800e18f450f89ff160622a4900943d23212c0e50f800713fe0f7c541800693ff287c003862d13fe2c0c88594de960727fc4cc4b01828e05a24ffca1f000e2c04a8e89fe96032c0456cc3810a7e2b62580c03b15f32bbc7b180fb07012bbe5a3865d1701287e0038a7b143d27fe01d89fe911300ec5bb862f16f918f65778af90c5a2224577800715f218b4a6f84c10c7a00ec88589ff93fe33b49718d4493ff28ec972865f01f614fc7b189fe95f318f45164af1a4fe2d42577c63d25ad2bae0ce814495cf2d5429d895c95cb2d6c29d896295c70cfc15e890a95b3329c32e8d4494f752f481e45f9807617e250fca1f14f6196c676853f1a892866672852d1a1922f6574853f159118f650c8ad9000e1304a5e80072a3a287c31e88bd0c5e29ea56ec3df22992b6650c8007207a44d48a64ad197723d2c1a69372959f0e042968ac5993a197468b4a65867636ca50cca65000e52f450c4aab85922c52532d091000e2994260903c94cb001c20190912222287e01d86cf216a28ac2fcc5f90cb648fc5c04a19a12240f24fec2831e3d27ee01283d10f35164e67c85928c7b18f43178ae50a7e2b0a4e2c6b70d662dca4aac01503aa4fe20a9c33b0042004c98793090482054c05c411985c613b408c815301dd1fd694087f49293338c93f8d3a8b571acc2d5493d86a646c4334861515d62bea31ecae7158918ce171863c87fb0ff44fd865b13f90ff632f866316e9023e829808e800f1b3c316800707fa18c450f8341127916ae35a86b716ad0ff6003862d07fa18cc53b894903c616ac3084949954618ce00386330c6a35341fe862d1432078c30883e505a50ff6003862d143e299453b894918aa078c89f86110772001c4e282c914ee297c2968547132a0ff44aa8c63153704442324a65943e001c01d862d0c6a18cc6a68af716fa33ac0f182c90a8618441dc8a5f81f64aaa50fcaa3143318cc0038a4e938b00ec59b48bd99d649fc6a14007917a424400349078cba2cc2003c00714ed12c62588a190cba287a258c65f0cca31121b8ca6518fd001e0038635096222f41b88537212222646864371917a424445e8007096218d401d8371118b30bc44acb772426355a1b8c03b16ee4d64474833f06e2195444a437186e2275a460d50317c922f6516862d000e4b5c2f193c6896312c4848862d0962001c333c5e3278e28b22adc54f0a92273a258c63500762ddc69e92d70ab630bc1288907121212b62a4910f10961f2442487ef0d6e0dfc1a783512412171425884ad2475156e31a80071aae18d42a4803b16ee1adc2ad89d7224e20fc3338bd912ce2256a608af28ccf445c1aa93d9149234a22adc635057a152401d8b770d6e195457986d50592210441f87990f42496c474862d046208a402f81f5040a443417f834509fb15c428344f98d562712204c6b7298222f2003c0072122102451d444f8daa21043f587990bc6463c7a883b9039213e2204c4090a862a8a204c4090392001c01d910b247e4bdc5c04409912a001a0ebcff115bd001e003803b14ee18d42048d571a1a33945bb92d7159e2ddc53b833f057a075c69e865515e650e448589d6881318d404cc5370a863312003caab0ab62a6c00392d700762ddc0ef910f107e1e844b3803b16ee1ac43168bd905a20d5488d82ff0cce07d411d917f243230ba003c0070132113c27e8409118a00ec4608b78918b00ec31a8b3911831adc16488c48133001c460809914bd2306358800700762a6c4604007800e156e2ad8d56800f001c555ca9b14fe29da003d2d71536001c5558acfa42630ba555c03b16ed001e00382bd121629ee53d8d3c953718d453b4a7f8a86339252fd4e7135f153c2a189ae91832bcc5bb8ce513ae0b244604a39932e174a509c0ab0589284614d822e8f63009458593208b570f941fec3fd05a73a8c6ac41d989da26da087c3df0af24bb201dc03b021e0b4c1ef87b103b20f7c2d542d383b2043c01d862d05a6252451c93c1278525e65438aff14222a624a4caa90c662bda3d8c1e714bd07660ec803b12f2043a0ecc10f007607641f2894907fb18cc53f41d99426076408783fd0c66320c6318c8b0cd214ec7f7858f1b4631aa1feca1326ba07641fe803b0c5a32042a787b09427043c01d8d9714252a0e8a68a2c942725243198a13190529fe5558c829427043c01d8f3f155525260ec83fd021e00ec6ac8c810a9e284c0ec83fd1aba1ac401d862d0f6303cc95f41d987fa043c01d88e90c5a1ec40ec83df1292279c4f089dd137e19a454189cf144b370430884e509ce267a4a4c3df00d22f843c741d987fa1ec41fe9351129218cc6458c830cd2318c087803b11d2297c0f481d9221a2a0c6e08c7292930ff4087803b1ab22524509c3e51d4525261fe803b14be078c52747b1821e00ec6cb810f007618b43d889dd0c6626523d8d3c10f610ff6087803b0c5a) (q (ReplayFast.packedGroup 6 0x1adc36888410f322a6404f91ae878733d427a8cea86e3197c51d8abb266227ca16cc2d923622bfa104c67321c105ce32f8a1481eb444c32d80f511c2183207ac65b160603d44708813222503d60b9929902e602fc1e180f50cb60dc44f880070d6e1b4441f87a105920c0c44c865f10da12b45264173800e1adc36888410f3205cc32d8ac31d1646ba0b9c0bf000e1adc368884b0f9221043cc911301ea196c0b990b509c21aac00280070d9e3afc0e48b4916ba47e444c806b034a064481c83830aba193415594910d92082413a8b2903862d5ca564173881211a207ac173017f02fc07a844f169e25843928b58889f03d468b80bf01ea113c47085ab19da278400386d1107e1fcc3ce444f81ea2bec05f85df169e2ad44b040f5800e24bc47085ab0da221043f5844f01ea02fc59b8b5116b61f64422895e8fb317843ec8e7c9267196c599492f889e02fc5ad8b510e4a33ec49d466ba20e089a227c44f0cd624ba17cc4d70d6e0be2497d10f107e1fcc32f8abb0f3a2912335c5df0cd6224e1a08d848cd724cc2efc44f017e0c8c7d9444f817e26cc3358cc885af19240f394de81eb001c360954d089e03d432e865b0cbe26744de951d125d03d62278893017e177c66480f50c92079ca6f8a2d1cae0b5c6d040f58d6e4b5c1a081df01ea18f22efc44f221e21043cc85df26622b522efc44f017e3322227d10f10821fac05f844f0cd626cc9e486490bbd24ce44988c591c2204e32d860c8bbf204c89c444f918a135c33589330c861adc4a891c70bbe113c4eb4933800e27744a882c91ea9231644980bf1366443c41f87a102022b246bc8cf491272cac003889321be18fc462866b07f9231632d897e9127306c05f8b1f000e1b4441f87f3108e1f3c449897b1302135c17cc5e11eaa186417c9030912702fc58f80070da220fc3f981012062303a335d34d024a05fc81a40bf800e02fc33586c18c92437a336cad3113a26f2335ca7b017d199e886851984863be21fec65b182d0cd626a8506852709d413e9107287502fe1498b2b0cce16ac00386d1017e19b414988410a32197441f8a7516fa17841fe89f90afa0f94978883527fa0b1c16689630bde16ac00386d110961f24424875b10821e643b48eb901e60e0c1a282ed026e0aac3ba81c900a205941138147066a2c5228cc5ab000e1b44424875b108e1f3c420879915f62dec4b080f327ce0bb44bb81370d0218640e482ab00a2384a149c2930af219ac05f866d0cce16ac00386d110821e6444980070da2197428c8a4f0bc225445c886c08a331b4441f87f310821e6444e88c507ca2b54080851909aa3fda462c8410f32227455b489395f624cc462923f03923f5433289a28d8320fc97886c08e5319745f4466d817e19ac0f38fd5145919ae05f92d6864f196c4ae40bf817e0a4e0d29034817f2e0c19386670b56001c36888490eb620fc3f98b8b171a02fc2f08b37165629d45ad896311361ca475c93e927ce03cc7a0866b052619b409988930b3e37fa05fc1e314e6257c59380f327d219749f38137017e2c445a182c700a20aac19d906f2a0e089a5c6c579000e1b444208799171a0b245c78f55113a19749788b9187ca26925c7cb5513b92e3654c921315fd2e2e57d8b8116aa27824d1cb5513452e0e19389d583c60d0472b94bf03d70d0473889d50c1e1a840f548f38af252fc1a088f2864f199c00386cf064d2dce9d5840e93ff19244ff493d8c9224f216bc64905ad054e00c815288cb178c2324b698d765502013c415004d0ca60c383288b5316a49584b678c8a2e5a5afc577288d2d76272934084730a0c8bc404f809e08e25abc6e523ad0f2601683c896ab1adca604027884e009a459c8b325512d2e0619450958f190c88249d59cae534249fd47b26e9199e4708667000e437c7d9863f1d16196c56348c5800e275436b4667918a4b5c31f8666918b238484888c515f62d2c7b18961127e2dd25a9c0f312b9231632d88c4969703cc9e44b2984621874113497795f63d8c9048b2892d725ac2a3854312ed25ae4bd854f17d525a64b4852d0a8e25aa4b4c9690a762eca104c209056e089a5a4c08721f524fe003865b170224fc61a4b399cda2d12598c089165f09f413d82b7049d2cb63ac90de91c3195447092d6963b0d4c75c4b1b849608a249fceb906a624fc68f4b178a86153c4d94b1383c60af41184b0799ca2c0e93d8af2939b4d244e64af983c628b2087c2bd1459001e003810e95671bc413a4a2b8cba300a003c00709fd27fe2608b02800f001c474862d127b079c16b82f28c5f355c3178d5c911301a42fc460d9a9e35346ab84f58cd213d216cd0ed15f50b5e35082d705b20f4c306426f84de37823f4ce0113ad1f762ae903c8f3b0404818479796a2151c4b1463d8daa482442082ab0ed24a2c13e45f9a0b6062c0a144ff8caa4b5a087c63d09fe17e400389ff1be6043c57d8af715922544191854715fe19cc3348fcc8c7b13fc2fc80071be62bec31e862d0fd22d822fcc0070bf213fca8a45f9a16a13fe4ff800709fe15e4087850d07b640f227fc5f9000e13fc675862f19ca28eca8e838089ff13fc00387970f3a0c8c7b185471456547455d479d80762ad44b1479789fe00ec57c8547156513fe4ff80070bf218f43168b61111213fc31680070c7a2d842fc8ceb0c5e) (ReplayFast.packedGroup 6 0xbe612281c905f10f0e35b80070da621043cc83c30b13501c1c043c3800e0c0400583c32926153632e84df958a14dc62343c38d6e1b4c4208799048a07241e1865d280e32442998c8e878719741e184ad87be3df428443c38786152429b8c9a878731042998c4285f33f54367951b2255040e664853718a9002e17c889706020be40059091000e040c56442f98602002c19382f924f628ea181d20115790be693d90910785040e35b86d3107e1fcc42387cf15aa0be457b400b8602002c20488a480170c04003824503923f54005854d0bc245d4169400b864e001c180824503923f5400382450d6e1b4c4208799235e00dc41f87a105920c0c42587c910921fbc3b4865f0cba2b1465381030b8246ec1bf857f0b1216041a785c5193e031c805800b16010c060038301095a137c32d8ad30a5a2b0a26fc6b70da621043cc940721e1026604c85f2895b0c0432d8b0686030c0432d903d1a1a52f429b8a7686034b5c32d8301064e42d42bc86b7000e1b4c41f87a1059209142a681c92052143481e84df0ca60f9c234823517b10c0696b90b50d6e0c9c00386d3108220fc3d082c9060609443b4903d297a29dc25690f282070d4408183008a9b274c8e344b18cb612c4681854918bd12c629b84b0895b218c25644b198de4b4c63f4327a2260c9c4498172864f001c19381fa889f41bc37f8d9e864f0c9c0b94409a92e0ff61f28d9f15ae1bfa193d11303c60c9a0f5c3b903d50c9e7ea8a2a85270d1449f41fb95321adc36988410f32501c60740f5933e45d204fc09f03f603d44b0853b0a9e151c2a68b59166a2d3c5b688a90af22d14a4a866116e903d60fd89e103f6027c003854701ea303447a835319e103d6149809f0a9a153c0fd86b7000e0c9c369884b0f920ff407a8e6d190d03d62bc86b7000e1b4c42587c91152525407a86611cda354a1fec6b7000e1b4c420879918e222744548afb194a289c330844f1a750c9e0fd8bf3184a22a42bc8c01292a49b2149c09f0a7607ec35b800718321b4c42587c91cda346a0fdc09f03f61e5c0fd8293064e0ff479f865d12b50ff60fd8ae5013d0c9e0fd8327052707ec04f8797013e15342a781fb05262b9479f83fd0af2525448343fd9e7e197459f4293813e153c0fd8293126622a416bc65b16810a4e32d8ae683f70ff414981fb0d6e027c00382d70da620fc88b84090cbe24ac49c91b10cd2100c4984409852607ec04f86cf0cbe4d7a16bc2d707fb0a4c0fd86b7013e001c2a383fd0da620fc88b84090cbe12c2204c547081112c64958a3f236219a42018a36881314ec32f8a3287fb027c2a3829303f6283a149c1fb05262aea16bc1fb0cbe24a2149c1fb013e14ec2a7854d05260b5c2bc83fd1e7e525425843fd813e07ec29d865f14890b5ea5d8f3f144d0a4e04f854f03f60a4c04f853b225d0a4e41188a9145107ee35b800703f60d0414982d703da0ff4369884110961eac3e49271081113d658b8994881310244b843fd8526260a16bccbf052707ec16b8293013e151c00383fd08121adc369884b0f9223d47368f4a881307b439f43fd83da027c4b5865d2a362fe216bc007013e0b5c35b86d310961f2414985471cda196c67442d78526027c2a38c0a85270a4c0fd834105ae07b472b88f285af027c2a78a770d6e001c16b86d310961f2432e8e6d07fa22a465843fd85ae1adc00386d310961f24736809f0a76196c68842d7813e153c0fd82d703da3f54227872885af027c2a78a770cba0b5c4548bfc85af027c29d83fc8527027c0fd8293131e197454782d708110a4e04f854d0a9e14ec0fd8007052613d40f68fd5089e197462144f58d6e1b4c42587c909ea39b463b44f592364922149c09f0a9a153c29d8c1505262fba227c1ed07be07aa149c8a924cd07ee04f800703f60a4c22784f5128a197432d85f1128654744a644f58d6e1b4c4208799280e26ca227c6b7000e1b4c42085791132143432d844f29260f9432e899d0a6e2622227c7990d9e19b429b865d130a52f44d0429383f61adc04f80070da621043cc82931366501c27a4293889e15f474a41fb813e001c0fd82930a8e1adc369884b0f9216ac7368acc8b571adc2d542938a8e1adc2d58a9083f707ec04f854f0a761adc00386cf0da621043cc829311322b7444e89908527001c44c86b70da621043cc865b0cd907ee04f854d0a8e1adc00381fb0b562b020fdc09f0a9a1adc00386d310821e640fd82930afa197444e8ab083f715340fd857d194516ae16488fe89eb14fc4a54469a21a1a8c333824303ea48343d2444f8a1a35d4821865b07be2732204c54d0a8e336a1b8c1db0c1d0a4e2a6854f0a7636346ba8c5c83f735d42a6853b249102fe1eb8c6c813f027c5c0809f017e4bda0e9cb1516fa2e1c1a68e34817f001c05f809f06e20014128954d0bde078c84886c105260aac86f905d044a086c791907d005a06b40e98773242e07ec80686b30e450dc6595809f813e0dc40038b1d1ac50dc604f8c3481eb2ce465c409f813e03d49098eae81eb05cc04fc0f5112603d405f809f000e1adc36888410f320dc400386b70da221043cc865f0cba10244f9409f813e03d405f81e3000a113c35b863d06470c8c71589b2889f001c35b80f50da2027c05f9091107e445c420879905b21974204d1af1e7e03cc4d2409f800e)))) (q (q (ReplayFast.packedGroup 6 0x16fe6708ccd0b7e335a33cc4a70cf10efe8f48274877b0efc1de8ce68cd71d043354667a90233ca1dec3bd078232ba1dfc3bf0782325a317c667126916ae3178d6485eb16ac17a4541955a15023f4c7e913c9215e00592fc908b15ec70548358dc6215a411c661168d204e05b8a1281a7034c13e48078d8610423ecc0b3014e0b123d0c9e30cba269a2b6cb5f0aee15b4012479d85d643923cbd2a11a551dce1ca821306211cfe20080b88dff16bc37f4729842e437a393c64b1cbd1c9617591028e47476c2b546ff8cda43722a0c54113c91b2665d86611aa91b063318d548cdb330463c93f10b023482333c66313ad194e5bf86d289ff361c27f463d87b2183a0ecc02103b1101620280b88c67275c1e089b289d7472c27580248c1b24ac51e8545126d17e601083f28be7119430741239dca048c14190b08be32f646ab89d716ee1c9c68645e98dde141a2efccab06c217169cb83108b571954193c1e725ad09de193827686730ce46414327a0860c9a2d4c57d090916264c6834a8a9b08c431182268a974d4417744b198c23464677852b190911a62fc83968007030c14182ad0f22494c92b80028787296462d859118ed0d46a7c839485df0bbc1a8842708323c721a8cf250836431a1a7c70b14f10c9e193854b0a622702193c9d10a72342211cc1ad0472313a180c301064d0ce68f08c8a866b12bc65d43279a0e35242c78f0486034cbc7ba8f0485f30bac10442efa1b23c8421090c085b3157451642d58c961b8212bc6cd022e299a0fdc64907be28920f8cb0b14a639fa0f5d29d17fd077e2a785371379074e321943c827f0b6c5af8a52813f37d42f493068017002c5c0800b03ba027c0fd813e813f002c97b800b03e2077c0ee81eb013e001c0e98b5114ea095c59b41d39d6e48041ee84c116fe53242d486d300fe210441f8b5114ea2cac3b4911701f605ac39c81d3028e0b1c53242578a8649ea0f8c25703ba002c97b834103e23ada12bc00b03be2d445ad8cfb14e907ae005813f03d607740fdd2f7068207c20f5c00b16de002c53a800b15e2077e00581dd25ee546409f41dd8016553209fceb70017077c0ee800b0d6e001c0f5813f0da6210442587ab0f9207ec1e18bdf1ac6442412b929a83f71adc00386d310961f241e188cd141107ae0ef81dd00161adc0038afb03d6091436981c910823f543cc9407147507ae0ee8a2c83bf4b5c0eec6b7001607741a0813f12ce001c369884b0f9221043d58bdf03be49c20eec1dd00161adc0038afb059207aca8c81fb0e7107ae0058afb0592077435b80070e7207ac0fdc0fb19d907ae57d8d4f000e09142be82c90d6e1b4c42085f5066a20d20eec00b0d6e04fc00386d31082077481e87ab0682212c3e481ed24e22f7c4b381dd8d6e001c36988410f32002c57d858903ba04fc0058afb0af22264814850d207a524c1f58007048a072435b86d3059220fc3d08d17122e320c234853724322f7a0eec00700162bec35b86d310821e642c4903d0016001c57d8245039212b40ee8d9507d60f6400286b7027e001c36988410f56002c57d82450392212c3e492710ed20dfc8dd8345055609f403f8169028e4c245ef41dd996e351435b80070da621243f792d519fe320a09fcc35001707ac0058007027e3aba005c1dd001600140fd81f1000e002c0f581fb03ba3cfc35b86d3107e445c16a82ef21220b62177c6b70da621043cc940685ab33d409fc353027d07ee35b81eb000e1b4c41f911710821eac16a865b241e07ec5ec42d585aa259c35b80070da621043cc940721690b560ee800b1e9243c20fdd1090ca246c20f5c173001607740f58005222607c60f682ef03e21a8498b41f183da395c177928f0d4245920f5c00b03ba001c8898f3f03f50776516800b0d6e001c0028a2b0da6210442587ab0f9240f40ee81ed24e2197439f8bac83bb1adc00386d310821e6400581dd1132162445241dd83ba2b6432e8ca703ba002c32e8549207a365c62341dd9456443c42587c90cba0dfc1a98cbc80171adc00383270da6210442587ab0f92002c0ee81eb03e20be420482d50606287216ac409068207b49388967177214b45e241f98cb628620f8c0070d9e07c4204912b11ba24f20f8c1f10cb61fd20f8c6b70da620fc88b94bd096107ae516800b03ba40f472b893d0a99077618081eb03e2077400586ad0d6e0c9c00386d310821fac516857b0606197c51d8861154629148c683b92432282c372833905aa1cfca6586f9100e470c0a38deb088207e4319845322510c0696b81eb83ba002c19383010d6e001c0f54301864e196c44a41f98d6e001c3698841100628ec41b92fe83e307740058327000e231418085ab0d6e1b4c42487ef10821da432f85df03e2170443192191d7248242e2848d10d20d441a781f883e3197c5208a0709ae07c22efd219140516ae193800b118a0f0e0f3873e86031adc0f5c6d310961f2442087eb0f560d040f6927112ce2ee45e281ed03d507c635b81f0846b0f5c1f4802483d707ac8c541f1846a194ca7841dd80160be41808fd5292e15f41f281dd03e21e6a180c32700160be44ea83010cbe197490c8a00860346b400542f989fe002e180800b05f20f0c2048ac90a5a2b521e1c8a505f3002c18086b7000e1b4c4208799013e09140e483c31faa0be44ff94070205) (ReplayFast.packedGroup 6 0x208e10586cb0726545c9b594a09003004400e83f327ad1ff637186ab09c62d7c63489aa8d3717bc89845a786e653121cec2bd067e0d3c385857b098222341ce85d10e8a0d942d3869a8b4715ec9ea85a301711a6e70e882d22b5047603d811c8cdf007c16e8203271919ae79288d11ebd17fe1dc85fe8877002c003843a8c7b0f6c9c2443b887617ae2f7920e8877196c0f385eb250a21043cc85ef15f610ecaa6940719da15f43588d45297a35d468b92d50b16134a21dcafb14ba4a14420879915c610ea30ccadf15922ba429f8daa8c130c8c6e545eb8bde079c2f545fd8782245a2f5c007095a0f8c0e482451045176e1658aaa8b731cb402d4343800a0d0a2adc0fb05da17f492741c5838a05b226fc06928e112b61298af28877278444e8b8087c7092481e41c78bd6071a1e9cb6711050bf693a80b50dca0dbc105800d05fa1822027c6ab100100de01b804e8793178c54d43b788420f2218dc17d20150a762a186d084b34e842db42538cc22ada125c70b2511092650f8022847b24ac518410f8d262ae4585408f8d9a046c27693268047008c047823d095a043a11ec023047a023c25680230cd618f42ad89290cba487211ec08f00462264124810f89be197456285371905023e011808f07be2a0a047c23d011e001c01186a90496096465e82d3145a32d4367870d0dae212c3e4883f222e211c3e7810f04a615d448942598d9e1c3436b883f222e28b4169800527f632f4129ccb70cd2329c99e8c9e849708f400386d710921fbc32e8c8319fe351211ec023047a09261ef8f7d1b8108f611e8cbd047a008c44c82d3196e17843348ac51cfa311a11ec87b0cd6008c04780070dae20fc42587c90fe62264354865d186a2b149c38bdf16d21b9416d88951a6107ae6828838821f08f408781eb270e2e9c5d492a6847b30049c38baa83d74e1c11e410f8cba07aa011c10f00462b3a11ecba30cba2f0a048c4db27f9008e087809100462ab2048c10f03ce001c0118249021e28b401184f5229a28b4335948305b61b94003810f004613d456580050d9a1aa41f183bf048624641e987850d624a14276811b0bb6211c18d87cf03ea186416940238cd628b4011838105a6453400386b30da621043f5879903ce26641dc80fb249d008e002893d0c1e182c011809127be1d04597410f83ce001c1c086d1133102469d9821d27bd023e14e84ad0122023c556808f01220a743248069162627ba048c091053a079c003810f0c9208c412c87411ecd024614e864900d22c4c516408f853a12b4087829d0d3619ac048836706c20d941a28007047a023c19f827504fa01ec9c7911f002a02340cf85d30afe3dac48c408f83ce19ac14e809106ca0d9c11e8361000e47c4324808f04a508f6385819d1216252c37b8b050baa23ec25f80790b724fac1db843b0c15024614e84ad047a0af40484249870226642a383230ffa48144f3409183ce19ac14e823d1272001c048824904961924129cf13125d08f6385866f03ce19ac535870b053a0de400386490462023c11483950f060cdc305861104a64ef421c89270bae3ccc7d48fa31f8e3e0c7ca8fbf018208f234dc10f0d35092638582db1bba09243c1801f062226b40bf858c92731c2c0ce83970dee2c144a1843915d524be4938fb68d371c2c3358a2d067e24e413a827d0e821a6c4b7892f0ae2183c2f3938e84b31924114808f0f0609624a5c19d11dd251627083d9136e1b661f586d88c7b51ac08b938b08ca18f249cc70b067e24e214ec10f0539171616d833706c237743c185c484b342848358f711f96096449349438c1e184410d9140853b19ac14e89358c7e518a0e3c2dd038d0a763358935145a0cfc13a827d0e82089c14e836107261ffca9b860e92770d849c749339266089a49ac9350cd624ec516833f04ea09f414e8741044d24ee16d833706c232ac946827d1a020e4c065914a926b24d4335860f0d421a4c2f3893b145a0cfc13a829d271e0c4a49ec11708c924ee385833712730d841ca49358e1624bc5164933872604e41884931831a402a21dc19d087524be19f827d0ffe0e720a7c2bd029d21ee32e8d6283af075c56446d181f621ec87386d0887710ec0a2466b801628b48c3924521220af4335471b8e36318c29d899491a33b844684127828a05040bf8126925719945314929988e1524653491b993e1994525491993ce151c67a44f589ea2c5c2a38c54906b1c2c41a49178a863fc2483c535232523fe0bc953c86530eac0dd431b86360ca407743b1a932056a0ddc1bb076109be021826e91f7447c2ec48f59a1e339a479c66119290bce1798a6091c3011459748dd9e1a18ba46bd34b22b522ee155925490a30854428806a90ef1294a9543bd842a0c4218fc3bd063d020e48c88bb10ee235c04188fa9023213c1d585ec8cab1bdc40842f38cca32ea0f3c65525ae079c179485190a20c4a2e2c5c5065d233690893b50ad5040e081852d0a86318a179cd7105e50e661cc8150918b2f643318a0a90c321845868b22912b36bc502938b1c2e379a0c5d3931b66062c1974375865a0dd40c3c32d030e45ca42bc4a313610c9e2a28cf285eb34f43318a5085e70bd41a0832705ea215c17986f129ed215e27f82f50682215a449c94123d921b605b921e90d333d48ef8cec90c32f5c615834716e1)) (q (ReplayFast.packedGroup 6 0x16b2127ce8d1f11065e07c81050bbe08bc3168323049e03e40cb800284770de4188939704760ad4191838f85ee3e5c7d58f7b07363e7215ac70b111a0c442ef8247003e0b742c69389071e195211dc70b111a0c440ba897a820b03e404e8003040e080c2dd841506f208ec033821902ea447c05c8489020a0d8419182b39f4a3ec4063930b0fca1c7c15a82b304a21e047ce423b84161c9c08283611daa04ac11d838580760c6e191824f9f6625a428a92050a3508ee74689df136a25cc4ec89531382135c165894f06ad065e3938e8d1f661c9c4d841058e16223496b40f9813a000c2bc9029270a1a5427383e10cde27ea04ec0030e4e0414001809d00ce1c9c0cb857d02b20af410f80f8832f1aac03189c304060c342834159a30a0c1a04ec003013a1b2c10588950c8619bc15e82bb045a07cc009938d154208ea04ec0030e4e0274082c75901d30c8c7d9409d81d2177c04e80030d560c3415e8727020a0d9c1c28389032e1dfc4bb88830aea056400f8938832f141c2be8148820b1c9c18888fb032e05fc0cf81050442141c2be83e2832f246428340e9813a086c001872701d21d6486f8fb300763a32074c09d0426000c39380e919560d8419b8943272e1a546559475135a3c34377850b07b60f8c4f240e9813a0af407483891daa2372074c09d0426086c001872701d2369c082c19f007640e2074c2bb0e4e49ac8b794ab063653140cf850507c502760018727082a03a408281970eb23c8c853836106ca0de404e8fb3061e00ac337941325d2093a0cbc0030e4e041411780e906c20d9c3168da7032d0c3634a8916832f0d148f5885d0b5e0c048098f6b11810416074836100061c9c20a83791daa065c3ac809d9e46429c0618105025602743bc92de860f1bbc724419781d2065c1b08ed51b4e25da0cfc6730b5e067a0cbc0e9061a0c1c355916f265103a6001872701d2065c3ac90b9214e3f9c0bb81059fce3c8c17b812b1f6619d406f8104833f0c043ce4197800603a4a6284fc82930f8c36440e98ae20e4c3938415272e05fc09080e90e4616bc0a4875921ba42e48538f2320223ecc0bd89b90b36030c1428071005603dc96189bb092212342df41498ae20e4c0bf94588007052438580031ba24b5a001c4470416065c1b08367029246ac0cf8389269e000c76f806b1ff61c42001c19706ce0d940a4819f01720e2422386cb0cde082c30991ab06f2089c411825107224194814812b131a3c8c853800320f90e461b083670e164e5c09080e924d240a44c690111f6622e41c848238712067c9a7836106ce256c0f994530e23004c090871120ca37044c68264888f46ac223883a81f30f8c07c458981561042223c197029246ac0cf8389088e19349a744478292067c8d5844700d601049c28588888f080c0cb8149071246ac1a5864d131a08c42bc882303c2270a0cbc1490e1646ac0cb8393072e0aec37b85d90baa111c0c69517107719343189038832f05240cb883b0d96082ca8b936b024120ee0a4819715c246ac41d806b00260484a6290290b1120ee0a48197235620ec1a5864d0c622634758857906b120ee385888d0ae220ec188897b844e048400f801303e520ee1018823869619344c68231285e14323bfc83b0241093e83e90a705063c8c11380c3055a0944711908f274905268d5827702920d2a0fec03b0f4d052636586fb0cde05241b281fd049e42520fec14906ce082c83e837905ee0dec92b8791206a49ac0d180cb214e51547ae4149841641f4365866f0df6184c1bc82f72172545c41181fd272e0af4123877f2022052484a43c38b5e19cc19c83c321c925de2d78f0d137240da4bac64729191c962d7872486e30dc449d8dc0838f090c0e3458d8e160e5c0cb858c8093012430746039616180c59849718d520f5c1f4860112d7294c012878521321e4a392c66d0e49255600a81ef01124b321b8c5e706e124ee34f8fb92219169e37185771b8516762ce85a692531b34494485b8b16216a1a7c70b067e0af4922888d069e255449d496783c61aa49228a2f255a39ea4b1d2451bf2093a3c9c2df0f2525864ae82f38e4e2af4179495d8d5225723b9ccab06c20cdc9cb877292bf0bac3398fcc8e3b1c2c38e82f307ca4e124aec6cb158e082c2f192f527b62a5242dc6bb256e216c94e495b80863b0a49acfd5049124be229892e8cef4bd42538935057619da49ac20b0bc61b2c354863f25ea4f6c9c189a912692536322948c929754dc9a8918e82e705cc61a463b8d8e18ec36d8fcf1ea21b9c2f186a704164e0c1d3899e92870b6c4ba832e927350bc285404980922c2a498caf501f633a2497c4ef18da15dc9cd8568925746740b645c5a5b21b342e2492985be4f32483c2db06c20cdc952427984f209f40db893a90bb24a442e87ef1a8e27946b289071a3924a633689291ac9246637b89189253345438149198dde24642b8431ba98e0c6a48cc39722de1d7a392c6730e49245e34f86a3152923ee9cb893111051e26325942c87e321c41f885088d7f14ac26b86bf0f11121639790030909220e2ba8882866b351c19a8c888387070c1df48958c862442441c4e30e4521ee1059290907347ec0a047fd85ba535a04fc6ab0dc6138c3fe91f905b6027a3c9c4ed0f2505d60cb94248213082c08b8c29276644840ba810923a5) (q (ReplayFast.packedGroup 6 0x244c2bb83390676544c0f181591faa4244323804900661804350951d05f244ac2f98117022a34fa0acd091006618042f2951d02b215ec9e94159a12200cc30085e52a3a056415ac6f727a5056602486472a3a42440f383390aba03be7468b2512bd012601985e72a3a078c8488159000a0c14024860301de076400540ef8bce49149c7888c8093078c0ac8005060a00cc2f386930d421a7ca8e9091009244ec15e92450112090458580ef12c60d42024c159000a078c18280330bca179ca8e90910016012413e808903b22c2a024c1e3000a0c14112821b12520094044804882b34244a8e80330bca103a077cedf043a2ae4005833f111a37444859245105e45440774033aa3a078c84883390d52183c01980b101b700149a840b18df211f413e40338d520ce40f1860f06160adc1a58317016202d41ab830f069e08946b686472a3a079c22e825100661bdc00284832256036c15a8f5d1e4604a446840338d520ce40f1860f06160af432382b706960c5c05880b506ae0afc0d38489061e0d3c10d822507ae4594a8e909108ba1be423c815926a20c640058d6505d642dc9b88f611e4e418487290bd209600cc212843c8633294c18c435786721aa446b827122450c5e0f1860f07ae5474848840c861f078c30783d72a3a4244206821b057a078c30783d722ca54741b6830f06ae386418b4357857a21b2187c21b057a21b48b281e30c1e0f5c15e836d016a0ce4354830f270645a49dd824316410d3ea8e81e30c1e0f5c702434baa3a42446d743398d321b8c375909103c644fc339860f029e020482a82fd84fa08940c8414f8d3a1a44372814f24ea0dbc17e927c8637078c59743118f921dc41c188bb02d90c362be879a860703cc495889c85ff3a2c21d8e8c84032e6c21d8520837f08040df837485e72e1421d8b7685df155c2d742d9a2560d2a15ad37111163eca159c0070f4d093e130838284771aa43d84229847608a4644824f07c6311c330866518f6078c510424f8452322412783450566315407d82b50da213d40818f6519162cdc35889eb0e710ad6114800719110ace4b2840918f509de43c8356849f259463d88cf1546113c1148c89000e2a8c4b28c7b0d52233c62a8ab501f61b444ca8f6502062cdc49e916519161ac40fe92050e720ce45cf82c70dca1e140ed81fa845329dc0fac975166e09dc0fa86c325f507d615582ad17ea079c55481f50452191c8a742298afe322c377870718e6162c2c28c6318d613a46d7856883eb322c1a982c9049e377c0fa81c90c8e08a2156c6470ec509de55181e3166e09dca1f83390ce60af4855427783ce2aa464586bd17ea0d4c42a8f0f039250fc19c425d8dba13842f4424f8d7a0bfc42c91b6849b191c37042358f321fac11a4247a81653a211dc1e7155108de3f587990ab508d617486832575087e0f7893e842b07bc0ed8024841b032c93b41fb8dca31a4106851883e7011c47040f98cda10ec07c85931a2107a612e82ee83571cbca32935108fd012611a8048832f187c71341758916117c4074159894a4e2c8b692f2820b1f2c76b40f98b261e5a074c02107e1028e6f3841128ca28e2049d3b11dd9018e00985f8805f000c35480630bbe0c34049802f03f6028c1c289608047546c01140a3aa3a0d3a017c02f29f61924596803b0eb2257417c402f8c9210542ef85ef05ee13cc1ef92e7229a028c0ba803b01d24204863909706f61dec90b878b0e5600bc10f806702b2142a017c22f1e4a00bca3383cd1ebe117413740a3849a2c6a049c0630bbe024c01d831b0006024c33b81050146162470f40a380c6024c01d80030d520c340518677020a03e411785790d520d6481c40f98c0e3702051c00329f6018c049803b0146177c1c240a384ee437c31f83fd0046132411186071b4e3c8c71483c28127000c04994fb014626347468fb2812753ec13b94fb0cee0be2031c0030406082c0498219042a065c03180672a36008c0d580f9069e0bca07cc20b01f106ae1ef81590f35065e10e82150432082ca7d8edf227617143c18197131a437c9bf803b13ea291c50689370f5a28f20cbd13b29f603a497e4175a9f64bf2074c023013b0f9430840938416000c04e8649162603a40ba803b1f6e53ec324803b165a1c2c1058207124e0c0c01182130ee6388c0498e4082eb258407cd4fb0eb20be2074c003013a1924589820b04060f7c074810503d21e6c37786f705b103a61ef81fb1b46082ca7d819e813b000ca7d809d131a03a204ec20b0406000c04e857901f204140f489c2820b3f5401140f980060274051c57912ce1c7204ec20b29f609dc1fe8da70dfe00ec3948022800705d4001809d01f204140cb836506ce447c03380b901460e2403380b9223e12942e940a38912177c2dd8727082a0e141bc8e8d1f2e3e947d88283018e028c12882ad29621e52051cfa51f62031c7cb836506f20bdc92f8f3303e608a41598e2303563e743148237014507ce14182f704461c847c94175832e04142ef80f9013a1c2c001872706f222340ba822506460c449cb8bf71b963edc1c78247003e31a409093890b5602d48a18fb482eb018c385888d062205d4090801f03e610dc11441978006027407c810504760d9c0cb875f09120e241b2911f0b761c9c20a824f00760c8c77e8fb11f6e08847c983e308ba) (ReplayFast.packedGroup 6 0x3d1c014808c80fb01f46b4907e80fb01fc7a38441019241ec076803d20fa16f4246807d1f2e0334014874108ba11d483b803909ee105c04a84b30fc648843e887d7283a0f141e685551fb20e7c21d849f0bae104c52987da812b032483d907d00fe3d1c22080ed0e8211d483b84171f2e00e422e925f0b7a12340a380cd012e0254063902720e2039413492971fb241b48288513035e23fc26e89ca81db3c540628158819301fc7a384410052394c72a8473019241fc07685650e82414c78a8159018641c4813835904e244f487e40ed80fe11547a340c98ace115203fd027088201fc18e907f019235a47fe407f80fe10d4154918080ff03d424f807f20fa3e5c83d81631ffa05f40728fd901da0c3c83f8ebd0ace53242da430f8182123428981b081db0ebc24f872f22da03b47f483c702b503b61d7849f22da1cbc0768d690a4d03d61d7807d1f2e394c72a843100820c3c3978daf1e92058c4188ffd01ea178c00f80eb09d50c663a8907e81cb05f4a0d915f22a203942258d80855339547298029289e11c41d7849f22da1cbc220831920fe0f1c71b84d1063a409c0728185227a173c09c94c305510c7678a80bd02b10c667cb85670229048623980dd086610d478a80c3024241c20acd07d20f23e5c78a802b019a0564a4e907a82b341f478a8029092e0c6426784971f2e00ac06680291ca6395422e847308e211bc7a39077083e015c395872d02c61ed43a68719204e3ff4a0e882721fa3f6413f837906b20e1c2eb907120ea0c740ac817b06b61bf48414319a0fa3c5492584c108de0adc83b4317885241f2187c3a91fc2460a0e9c4af045106c60378f97019a00a406f81791bf609fc4139026805f00a401783a703a6010421883f307de4d4439790910af606c20e9d07b005e0e9c0e9872f20f20c3c78a80c51f2e00ac2dd80cd096e20cc3f1430f88ba118c1f780451e8d074e83d8f15018a3e5c01585bb019a00a420a842f00ae4204395873511d21d343db81d30972122424780b91422420a0e9d07d1f2e074c83f85d3283a05fc7ec41d38306409a0bac055246a05d2017d0271f2e41dc83d907d082e13dc2dd80cd03a60c3c0178fd920ee41ec83e84171f2e13dc3978c4b20f2144c22f907f187e171c23f430f861e41dc83e8f9709ee03344d9402f9f2e41dc83e84f7019a3954813817f045a457c09c8865005d08b683b907b20fa105c7cb84f70b7603340e9cf1500aa08b439a843f0f6e05d40e99078861f10dc5b0430b8d2e36b215fc41f20f90ade20f8228856b16bc2ab80cd1e2a015439587cb1dae41e42509369264a16da137c50f0a26102c252907e845b033402a87350f6e1cc43c6855102ea143c11642558b7a409c83f84a50b6108b63979078825b015422f83a11e321cb2092c49923d900be0f3802f02490486137822c819b04848138129005239540668edf086e41f47cb812d1fb205fc0f3803d1dbe01dc3a0808b297a457c8a887172a3a0bfc1ce802e826338c4117412182423f6483e812d1f2d04860988129204e05fc09080191caa049401481e7005e0682098d02702fe095483b812900520ad408f80131f2e41f409892291e290ad615a8f97204e05fc09480291ca6395493581a12126226419e8e8d00764204110942307c50ad612a9077025200a40668ffb08624d3a150c42520f909e6247848d210612a483f425583ce3d1c1dc9027025200a40648ffd02fa068c9c283231f2d04560b18ffc8193058c7cb4029857e032405280ab005202a48138e2d20e209e478a82b5022a095446f411584f2033678a907d02623e5a064c11508da41ea05dc431045100a608a907b20fe00a402cc5bd20f900a608a907b20fe123401480bb20f20ebc1508f470192033478a9071050e016484187e308ae494c23a830a854341fc150811520f6123415b907101ae409a15bc2b500b21f8c92994668177045483d848d01761f8c92982b5056e3d1ca3382a0861752e483b40bb856a045483d80bb0966118c7a380cd261641c2014c029057f3d1c15bc0cb204d016615a8115261641ea014c11520f641fc24682b5017601bc0148fd9009a05e41ae87470fc21ee4259845d08c641e48c185570b2e144c83e4029822a41ec83f848d056a02ec05580a9014a409c06894ab1e2a41c401494af00b10956128825f04aa4144458906c856b045483d907d084a0a8678a827981a2409a0acc8df1fa2094412a9051054241b208ac0d9204d043e6ea8dd30df103be1a28a5481b709e41ca40b1800e091204ec1e30491012601d8f6a806700cc02481e32a3a424406d861080931aa419c81e30066184402483e9227e1a8404e92cb2a3a424412885ef0df2544c5a4830508f211f44a38b2f016201ac07781d926a103be0f381a52a0e0c8c7c28f8d1f0e3bec7c784270eed02c60f180330c221aa419c86f908fa02c42bb83052a2601241f4913f0d261174128810f0db603ba087c129000e002c08782190cd503be0f1809d2122251c89f951d057d012619f82bd016100cea8e81e32122079c19c86a90c8e00cc0248115067e44ec37c95130aba0c14044857716160adc1e480ee822b424401986010bca547408a857727a5045684880330c021794a8e82b5022a078c0ac8fd5009200cc2f386472a3a424419c9513060a180c15fc3c9056f44ac39241158d52))))) (q (q (q (ReplayFast.packedGroup 6 0xb440038afb15fe39cc1aa88412802207a03ecaff00fa2ba457d8059150e001c36b8841112e212c3e488490fde1da42bb90b51592220435893871532255409f807f068a4b1c8c9857f15aa36fc680808b828e0c8c0b3407f800e1b5c41f911715f61b8c85a8e1523ba2b542748df080fb2bec5438007112e15dc85a86e30d5239ec54c83f715fd01760f189e880b301644f4805d15e6016404e405d84a6016685a8afb112e22042274057895602fa02ac03b14e901366f98afc80870534939403983024f8a017c42f26a100a6230904e802f02a414d88da8013005c83c9027005e00a483b842d20f6022c06680091e2a00bc20a8f97005600a483b842d20f6031402b87350f6e005ca199078805300bc20a8f9700123c5401580cd0b723e5c83e84f7019a002478a801720f20e84017802b082a04b483d843321020edc82880290f160f1422e846724ee3d1a017c0091e2a00bc83b82bf007200bc83b8009204e005c83c8f97019a00a483e8d9509ee262c0a08525008611742338f47009a117c265907a809b11746d68c57041a0f8a021c039019a00bc6ca8f9720ee41f427b898b0012050408894a3002e41e4021907f09220e8478a802b078a1f343e584491c1a155c0ad8ffc808700e4017907700123c547cb80cd0a4614740a0907d0a1213dc20f898a8073409c021907b009a00e418c404d805e41dc00482bf1e2900e67cb80091e2a00ac066805b002e41e4248804d0072102c010802f20ee0e84813872b0f9611247068557266e3ff2026c04320f600a403e4043802e41e4017907700123c54066841b00aa05d4395872d0b761f2c0218ed70b2241fa01cc02f20ee002478a801720f2033424c84a520f641fc20d805502ea318c3958581020900be0048f15074e00bc287944d081641ec24484a520fe41f42128058805f00e483d801720f200bc5ca90830926002478a907d084a013483f80598b7a0232026c00900b2013481380290306148c0a081a280b300e483d80091e2a0a84631404d807241ec00b9079005e2e5484184930b76002478a82a1011900e60148499099a00a40268f47289a005c7cb847900723f641d6851f0ad2025201cc029009a3d1c24c801720f200bc5ca9083092600e403f907e8073002478a80bd1f2e06c408a402f80123c540149081005e41ec01c8fd9009a3d1c18b8f9701be420447480091e2a0334a25872b0e9a041c1c6817920ea41fc456822e809b11ec7124039a26a126484088e9074e3e5c0048f150056409c00b907900ea0334014817f075a0c5c146907f04fe124401c907502f601349319071018648aa026c6710bc629da01cc499210223a40048131204d00be8408f9700123c54015801720f2033424580c5084e015c39a87b7005e3f641d684b900b241fa017c0cd00123c5484084271f2e00ac06280570e561d3492984ab11d2409c014939128b605e47fe907f094a00bc4134009809a41ec83e80092102108c02e4009a0fa00e421883a7204e00a4020806b02723f641378f9701be005c83c804d20f6122c03a80cd172a088c112908320a241c414380c71bf600240bc817720da41fc83a84a51ce9017605d8039a0fa013483d801720f23e5c066907700720e8420b845f09ee0f1476d87d30aae1e3402e84372102001c2aa85530b76143c12a405d9f2e41dc01c801720f20e84026907b08be41f427b8417078a1f343a68edb0aae409c0668097131630fc09c84811fb2507483f8183094a01742da4097a0ee005c83c804d20f641f420b8f97007213dc76d855708be3654a30938504aa310a026c4350932409c7298e55009a513489a804103a204e404b883108ca18fc84092c111d213ac3a89366812f3d2444c8824809b10d424c9027002e3e5c0268fd902fe04e48a888a71dbe1c547a38095a3f60452026cf9720fa41dc27b84350932409c00b8e531caa02541119051009a3d1c3a0925f03ce5184410826d067e0cec1a187bb032e41fc7328513198d01367cb80df009a005c83c83a10072409c03a80c90e261d3c04b40c9802e41e41d084671f2e13dc01c80e10796037c81380cd039603f4064874881c33e5c0709026812b3e5c83e907709ee005c83c83a1007210d424c902700524204a10841d012a3d1c23383c501c31f34064c74d012f507418c40958e8251840038c56811b409c00b90791f2e033401580c502ea015c83b87350f6e12cc045c45d08c61ffc7a3407f8ea2409a03ec4991a65010e77382ef1dad00f62b785ae805f02cc83d8f15018a012c014813120ea05dc1178279178e0a2c836401780fe3d1c021803d002e41fc83e8f97019a00a4046847308ea518483d9077082e16f427b807d0aa2143c289802f1fb24544813407d8b7a123420b803d0052023422e8f970ff61f5c3a687e3283a12cc7ec80c7204e1c3c8384043802e41fc03f8f47088205640768096802f01fc7a380291ca6395404a847308ea11dc83d9077002e010c81381831ff20504291822d0569010e04a807f1e8e005c83e847520ee11cc83d841708ee00a47298e55204e060c7fc80690451005e7cb807f1e8e025423a907708e641eca30845d00fa3ff4070802901163e5c83e84f70072105c0668017007a010c78a905100aa1cb43c5874b079a41cc0e6892d1436050426f8818812b025400b931a812f048483d409580fe) (ReplayFast.packedGroup 6 0x1b34276811b0a4e062484c83ff085a10c42178df904e6158c533856702460d949fa813f02aa181435490d082ab007c0b0942f010e3f7209fc0190ebe08c2098c60512d5023e3c986cd09da046c29381891132369c047412382360b7c6cd410785fe04066e58dcd0df103fe0c1915c819306e40db83b1231102a60f380a9055a42d2054c7091c9a46a407f8107024604c4054914f0c9608a466486471a1a0f042ee82c90d5e03243318cfd0cc229142d38c9c81531c248a7864b024602a4083862d1cc639340aa8de7020204fa0aac1070e12453c325822902620b240aa8709229e191c6ab864b0152041c3168e631c9a379c0808d3d10b6353a0aac5dd07821afa098c709229e46ac323954c8247048c38491a90d2a1422054c1230e1246a434a85090e12453c3258647024603fc72681311f5a08a40548633078214e4664413181fe3eca091c7090245018e0319442820f1c248a786471cc635743848e4d1cc646a4357914f020e192c0988d431a26296c114858b0a622a3444641318cc63532083c70923521a540838dc10247453c7318e4d0c964d42083ce6319d6048c07f87092352398c8a78e4d2356041ca668a4e820f3ad4353833f106a32cc3308d1316fa3534697864503ea14ac083412383ce398c57b4101833a1c248a78e4d2356175437b8307044a11a207fc0ff0e1246a434b8d6f1cc62bdc07d8e6301fe33ac38491a90d2a03fc731887105a503fe3848e4d0202421407f91a90d2a398c0988cc882031c248a780ff0c5a46a434a8101024621c409fccdd19ea216c67641238e12393473191a90d2a03fc8a7864b0c8e048c098d3510a11048e64a866119c9040638491a90d2e35bc34a9029020103fe07d80ff0e1246a434b8d6f15fd03fe07f84f30e1246a434b8d6f02030c8c384914f0c8e2b8c96b40ff8e1246a434b8d6f01fe03ec3848e4d15a903fe07d81230e1246a434b8d6f1c9a46ac57485290b1603fc4a8810114de437207fc58b0a52135c091870923521abc8a780ff0a2e1fdc40a85c081ff03fc0a08dd705f6087483e4123824603ec09891ab16a104c638491a90d2a46ac4388aee824746ac38491a90d2e35bc53a410581f629c2081c1e90451030608180c12a7e102456240c18a6e030408182290c7a40f446a81051459040e091852d19da196c091852d020607e46714123820607e468b41038206030409189ff159d03068888131027e4984a5e80c0826304fc49a813103c6289a09fc5490a66318ca5e8ac4826352f420480c183d6196c060412d8452152406041238b4a128c09194930e35048e09189d70a763432091c65b281e14ec68b40c583ce03f2060d2c5045101363f481e701e6013205ec0bd018a030477b40bd9e2202f47a14121a4f22f4a031c01f00321f1403140e99b4e1d0c074815a822b00ec3694107855e46ba082c3df06e1008e8ba802281fb015457e403f807e214207ad42d2a6503b61ef894481cb06b409140e1882a183206fc3110fe103364358683267d032626c88cb276d031e0e489348067078c0198248817f0a7466e40bb841628ba04ac2bd023a0cfc1bc89071956377437d836104820e542b88393230e1c2c065817d0176068ca7a8933017e0f8c0038089012a12ec0638321127d031e0348838812b53d437d8cab22560b6486f8095043a20e205fc1290ce60944175819f20c242ac85e8157050a2d2c793806900be087416c8b0b0c1502ee0be87430a0d017602e808708a21f7a054c9d70a8a339204ecd65069a30e204bc45d07c502366ed896c80ff1aa495e407d8df21a3c196405d86762034351951f0ead016621c81b4806b05342e08169106e160c2c3837f07060d24131803480ab227c02a8aff000e4a1441f911700ba2b7c99e92ef15d22b54002805900f9015657d864f00a901f657f805d05660d14040807d0886015203ec07d216a1aa403f91230e1625e202cc44100ab2bfc358807d150e017456f80591592053441b88051012210c3d986d324e6015203ecafb00fa016445e80070dae21243f7805d0c322bfa03ec0070dca0164564805d15be136485a86a9110201f400582db112e0cec57f86b1250a21049a18c370fd62b542bf86cd114a46d44a8811722b2460404d90d100fe08548f981d680fb42d435486e5066e1c2c89188a480bb42d403e805d049101fe85a80591592150c45e9535045101f602c8ac900fa150c45e85470a5a08a44a88ad5137e095c005407d800e2bec2bb90b50d52220403e807f29b22ba457f8e73107e197c88b89f3012a29d40548ad5011a05541e7408d9d760cdc354857729b2023404e80971b7e02e4160857f010e46dc13e8345043d02a673988490fde464a04ec33704820d8c198408d8aee1aa474094d902ae023405480b704820ae4559821507ae02fc49783fb09a102360ab8095066e1aa42bb94d90dc6023404b893f042a0e2c4178274812f15dc1eb80bf08a624bca7e84bb0e7a4c0204ac6a90aee536437182db195637741b0815702aa090c046893f04760f5c497408d83de02248c3407fa16a01f457d85770d521b3c440800b112e244c3868aff00fe05541b58ef280ff0cec16d807f0f4a090c120934b017e22cc1f481a880ff0b6c0038afb0aee1b8c354834506d2214c8ee934b0afe178c6f880bf24b245943ab821503f501f6543807d14ea)) (q (ReplayFast.packedGroup 6 0x47da0c4cbb7054d05f621d89c50daa1b3c333853f1a79054e2a1815282f315ec40084c1291d05d60f3805482d7423c799416980aa1b44672416388761b3c02a82f316aa275a0b0c9af244622640ef415b895a48fc0ad415d800e0f8c0e4824502b70b5c5ba4159806e194a090c12115d1024e19d899b1282209c0d3809306d60cba01ac03710961f2442487ef1082200c3f587990ed234dc9bd815915d22a7454588850a7e00d47f84159a4f20a020abc3d92969055649d81db038d04562bd83391fc900de01d9285006e4d6c08a4037806e00e401d928514c6055401d92851c35055601b8f3f006e00e401d9285047a00ec94283f882a7152466e4037822a1acc01d92851aba00ec36b928519ea150c2018c8a8027004c01b414f80264b0a0a4c01302b904fe009924280e301c475441318ae6285a097c86d2499046e93f8cd281ef079c55740ed99a2036e07d859881a7292c3318d288193196c69840bd8192102405e40c98da621043cc927900ea2ed205ec0070da621043cc9279179619745d2409583c6008a03ac0fb05da3d14755407381ee08d2038c00f1b9501be30f864c8007079c001406da82a0bb202ec5450451015e2a582288027004c02b805d250a248202ec0070025015e91e81e710821da443f89150cbe21cc038806f02d6238ca8c8056800700e4001404583c60252009c0c9118e01140098872808b079c43f891d0cc601144ba8908808b226c431876f0f8e1dac8cd824f1d7d004e009891d00e201d4037804500ba23f4481806d11ca20dc404877102d6221c1a0830b05e101b6022805d1206004c47e807100ea01bc2bc8d7511da136c4e5405d808a240400988f7123a1c1c02e88290fce20ac3d986a7019201c403a883711c615e448980bc80bb48f448a807500e61964848890e808b0324009891d00da01c403a806f03ce017447e88c9110e218c3b587670ede272c8cd91a301a61f1c26a84d909b6157c19d88e511da15fc36280390a4e22848fd83031d7e0e0c43381c905563654088827d074e0114027405d80e201d4431876723462d8c47b80139242245400980c900ba02f60388073116e0c94463405d802601d403987af0faa196c32c890f00ba21fc05e88b680bb247402e8908817b242448e807100e650fc0e491a48027004c02b891480bb07b4a1f40578cba234a009c01309e213bc06d401381da015c19d80c900da01c4037801f00260084171815711664e846d9805d1e75015e076857f123a15dc05e833b1c16240448a886301b61dc432d881b1212015c2e140ed8aee49642b4845301b72474036807500e62454431876d0cb61f544848659042a50fc48740d380e201cc3d480d3118623f419288aa81a71ea48d1807100ea01cc5b18561167a22fa064c0a9123902f684c90a481770d94544408f85da03f2040cd9511520f7c81e404f804a0b84a39403f8192009201cc4e10d9a04bc0408031025e01fc0278d950d9a13843558403065100c60478031009e01fc09786cd09c21aac01c803f1cfe0ecc0dd403f8d9a1b9401f81908073023c018889901761b9c6e8888d0072064205dc04f00fe04bc36684e10d560ca4027800509c2142c7e986ef0179023e02781e1011e082c494408f811e02ec2be812f09f2226449240bd9ba20af410680da811f138434c812f0d9a1a92018c12f28d6129405e8031080e023c371931511324112047c4e10d56189499c4031a8d612943558031081a1ba478340818d321a92027cd95011e3d24040946b094a045c03f812f000a1384427944308b20e9c012938b009e01140208fdb04fa38c409e4081810202f645480bb80fe40f2047c8a900fe04bc366800509c21aac6ba811b1b2a25f437483e1010e0c1427c81308103034c05d8081011e3f4c1f193dc810302040698613025e226404782f709c21aac6ba86e90afa37d40d283e30fda0114020820b09920cd405e904720923c44812902b08522362040c07f000a138407686e90a160bf409f9539010249d4584814e827f0af413e8edf032103b6069800500fe023c1828149025e39fc30e86cd09c21aac7e991f91252401a069c07f011e19347a484e101a6142c37480ec81a701fc047812f027e18c4069413f8d9a1aac4088e7e81a7001427086e90746142c02080d281db01fc09786cd000a13843558e7f013604c203fcadd09c201fc1f5850b011e1bbc2be803327b901fe00281e3060a04bc19c8e7f0bca138403f81d903e1023e04786e70db9023e09f808f025e00142708e7f00fe181418280ec827f35d4047812f0d9a001427086ab0dde1ba42be86db1cfe0eac30d81318bda06ec00a81c2825f1a840979153025e3f4c81e412f825e0b7416f813100ee00941ea869d0db240f2098cf49207a0b7416d8005063504be16e82db000a07ca091c2e701f9034e76f80d300d5046e1e88d94811f0cac3778e4c810f1b3408d84310246023c27685270f26008400983ff085a04bc35586ed0de605848b18483010e3b0c09e85d90261021e37987930042458c2418189023600643668087017204fc1398a6721fa04f478693c8827f0da40a94131834a2372097c4030f26426445181238862048c9f081e705be1e4c84c84ed00fe046c1ee83e307be4104746867305d6257c7818f79025e1e82091c0210026006400f86a90261023e047833d0f26) (q (ReplayFast.packedGroup 6 0x9c7338e5907da51fc0ff8b9508ba36a471980771cd1009e20d804b004e3a7c35581fe8097011c2128415005a005c35486a7045619347238613084a106c20a8d6b0ef61c6476586a90d560fb422e8fd128fe36f2023c0171d0500b60078ea50096005c0078d831326011c11886a90d4e193420a862d002e3a0c71d807104c2173439a87b7005a005c74186a91e3e02841438285096a1e9ca6940718d521a9c3268e3b002e3a0c20a85cd0e6a1edc01686a90d4e1ab407e8d55039a3c7c05086610969012e02382171d62001c35381b8808f011c3118eb0808f005c7418047050e189c75940478096003c0238415040a082c3568017132618b43548ea5046201c43fc87bd0f221cd4158931328ce0944015816a80e310543098639087618da023c6a90d5608a403884271d9220c431383ed28fe011c771845d1b7201dc721404b801e1aa4355804b045201c46c483ed28fe20c4313845d1ace011c6ce8d7300ef0a1c0e0404b9b2623a400786f30dda1a9c35584030802215c3828745098e50a2007c00f0c5a029c025400f801e029c219804b802e08c2007c083014e005c37986a90dda1a9c052864d0c26003c6bf8d730096362424c861f0c4636746bb8d6b01ae08e43bd8d671dce01dc06780dd099a362c22e8e091af60a7c73a83a50ba9012e6b98d93002e35fc11486f30d521bd435386ab07da11ec22e880104fa359c057825f1fa212f426280e10e76451c92b80b91ad60a8c6bb400f814e08a424c800f1c8e107c71f92e10a1e070a007c6a90d4e029400b864d0c26188c30f84990106012c06192e128fe143c007810f1b91030e11480830d521a9c052864d0c26187c311804b083e041c72c8d6b242e1cac07c404b8932012c00b8e911dd63984061828701ca08e43bd92571b7a3b9c06780dd28fe13347698ecb08ba38242498e79027e05bc70340a59b3202947744107802e35fc20f8e888107041c041410f9b8e08e47994107802e029c2a640f98d4e1aac96e854f064d035e00b86f509a213245a480cf015e3a4473082391b7902be11486ab02a6288a052c4990de61bd4376822901ae4b84287800f021d020e04180a701f23664774913501ae19cc00b8d991d2e392c7608eef1dea030c016828502f612540a74083814e005c37986a90d1e1bd435386ab0d1a126c08380a5015a02bc9ea811d274e4fd40bc83e30105041e08387530b92005c37a86ed072a266a083ce2f01f31aa435384330c99029e0538e9f008e02ce35486ab085a20c2053c0170de61aa437a86ed0d4e1aac0538eb102023aa427b866719ca33cc488843a814f360c2198107045101ee35486a7086601ba00bc017035e02cc03d82290226029c25392e101f2362203dc07b1d4a005c0d780a7094e4b8408981c70451029e05380170d521a9c31881138226089475841138166360a053c0b3014e1a2c343862b035e005c05986f30d521a9c3558219042636746cc8d73000e044c24283ed063e3622089c007016606bc00b872f1b161aa4353947f052e36246bd85fb0cae3542059c017045202cc083c41f1d5102ce00b86f3035e02cc242947f1d3d02ce00b86a90d560fb474f8017045202cc856841b1d4902ce35486ab002e0fb4059822881f310746c940b38166035e214841f1d9902ce76584211dd101ee10c8225002e06bc345868709325194959862a80e3108420c8d8e802f1bd400b88e900e206ec1824071802e01ec37a868f274e21d4737404d80d2013202dc7f511e9005e71080b3009a04a400b8415035e1a1c34786f50d4e1aac0348643043608846c180091c7606b4016805b0e56485c06b8e9b06260a3c6f18deb1d5201c41978ad10a5a2e6a06bcdfd05ee3e6433982911d6502ce026819d03261a1c1c48129002e10540d786f30d1e1a3474d84371b06086c1108313001238ec0d6802d00b61cac90b828f1bc637ac39185af03963ab2053c2251b05013635586ad0c11005e71080a701ae3ac40598007002e10040538eb10de61aa437a86ed0d4e013200bc68b0d0e1d7c05c9311002e06da059c6870d1e06040bf8315020d01360268100814f06bc03480a70166129437986a70d1a100424f84a70ad203e433682eb1de103e606080071dd102ce05a80ab016e12fc39f8877102d029e09d86870d1e029c26380b301f21f6411f9311035103e605380690de61bb42268195264a2562059c0a7098e04ec35486ed0d4e02cc2268195120a1b22059c68b0d0e1a3c37a86a70fb20b1411f83f526222f1c00b81b4814f029c22686a925ad029e09d81af0de61a1c34786a70d1a02cc05391e302263ac418a803b031e23343368eac814f029c059813b035e1bcc35486a70d1a050c0c08e2d104e15ac07c8184828704ec03481af1112050a0c2c6a90d1e1bd43538e9b1d5a4e8410041439d361aa434786f50d4e050c0c2832f040104ee034813b05761bcc05a81d1223e2c120e8c1af08021bcc346943d094a15a41808eac82770b0c15d86f50dda1d7c0c983970cf604ea0e5c6a90d4e03e20e3c4191d3d041e37986a90dea1bb435386ab0d5a041a0e1c00f1b8906ee1108eb0837319cc1758eb2836f1a1c34786f50d4e0a6414a829b036b0c4c1968b9b05d63b120d8cd4f0cd2355a0d7c50f00e106a6189800a8347080474d419f818e09120cbc94915f506460f380550646) (ReplayFast.packedGroup 6 0x28a4016c43b09fe08a4021802d00a6152469e405387c6072421d815a809f488c0b1404d96f22d544ed402d89fe010c01682290876054c583404b88762dac8b38cdc805b10ec0218d3d045200b4026804b0029013601686cf08760bcc27182290a9246fc41f91170afa29245ae8d7523f2013c0268d0a809f44bc026cbd905263852025c549237e012642487ef1b55010e385833f008e10ec27f800700862de416486b7048a1ce40e4893100de0f8a021c00f000e1c2c19f8047087613fc0258049224a20d400a804d250a3d9442087990f56010c8148188809b003c023833f009620d400a857b1cf64264385804908762c3c0a68e02809710ec0ae4047887613fc579404184b651a200ad2ff002a015402087071a69010600a8d3500aa011c02480412239011e03280151a6a01040f38adf008e1df4697404780aa4d540238d3706de1ae46948b65179a176c2ee834729da424c342885f19fa42e428887028083093402a401f878208a200ac0531392010400f8037002a012c4208d29046e334a025c01f002a334c01d804100aa49ec03a8543039208a453e83e2803f01540268041002a334c025927b0a8627fc114401583ce015400f843b006e00ec420801507c607245578799103a0b9c34085ff2709005600a88f90f890056027801f08760b7400d85ef002a034a027cbcd003e10ec01b80471a6e542c60f401f803e013ca8c804f00aa0f8c0f781db11f22bb2027c4091235007e069804d11e244743e282dd006e212c0238c1d002a2f24a768d36802b1f1400f801516ba090c0279499297a03a2029c05503ce014c114806100e201dca5e83e30392524c0268adb255e00da03bc06100822ad4669407180ca01840298d370452079c094843b006e210442587690f9201c49c38a8100f652f40a58abf02ce05b42a3814700ed01ee07b807180c210ec029803710821e641148ab501e60bb40e483e3297a334a029c05300c301c469a4053808203cc7a2854f00c2019491b8a8524121b545aa93e927ce07241428841107e212416682cf012e1da43f9875b026a04dc099877500a605dc0b281510ec21d9491392210b3e0524086835f0b2a3d02030c54f1e8a0104079843b0c6a00dc030884110921da43cc86631e9a1d6c07881c9039e025c09b813300a605b40b3808502e20e6439b4077808e079c5498f450daa212c3e4837f068a4824909826314da3bcc4f6407180ca015402093551a6e4b445b2405580aa34940f38adf179a0b2c0238c1f1a6e4e1c1a6824709861f0c6af8cfd01f61eac0e4834319a64ddc6ca823304b63d24525911d07d60efa02ac0551a6101960238c1e80ab01540f38adf008e307c03283531a6d01961bf865b0cba1f0c6948c9f0f32501c2048cd280ab2d9497f80551a6a0194820822880cb23e402a8d3500ca18ec0648d2880cb015469a841504a2011c69286c71a6e0b6c6978d310ce619a481d81a51336250444980930252478c41690db00ca3d8425788d11e4d015669286cf03ce4bfc023870d0dca0cec07e927f1a62334c2ae92f8808f011c97f4049801e5442023c04700920154385836111190126064807700f60154024857f015234d469b804700762f2403892052a1e03cc4e3407b815234d402a811507c6072469b86b1008e00ec05e405580aa3492024c047015234d469b8049068a0154692870b1119015602a85bb0602011c0548d35007634dc02a86b119fa14cc2694077815205d469a4055815234d40f38055008e01dc03d803901a602a469a8d370d62011c01d80c7017901ee054811b1a6901c60548d35008e00ec0388bc880ef011c3668aa480e30b2c076406fa24a40a2023c0a9008e34d4026c43b1a51011e05480471a69012e1f181c901622d92023c04116ca001c164819f01b6334a020c1e715bd00b621d8d56802f0bdc005400f802e01340074017801e012c75280171d0600b4759804104523aa4354868f0dea1a9c355804709323a7c20e8eb10446087471d8009035e5194397912b0c263a84258890b0472195c6d88e6f1c4204e40ca882d1e5a21ec92f82410345012e1148ea9082e011c74f40419d521a9c35581af131900b6020802d001e01a475486a70d561502016c041001e012c758806f1d4a00b4754406f81aa1272025c0410452003c0238e9f08321d747524047801e1aa435594868083003c35486ab00823a94023822900961064a438e9e8097011c35486a700de3ac2023c00f008e10dc7584047802e0104474800f0de61a1c34786f50d121bb435385d90e8a17440688621112203fc1ca8e9b00fa0a94189800717350106007843500f6003c0238e9f008202ca023ceb104521074754402d801e2e5421b8e9f0057105c1144027820a2d32007c6a70d5a03f400b800f1b06264c0138229008e00b43548227045e0724316864300120a0c015812925be1cac39992170e3e0ac4360824503ee05648e481b280571a9c35680fd0de61aa437a86ed0d56040401589fd0cc63a3a013c047005a005c35486a7082a009c6bb804b1b1201c41158d730c9a184c11c947f1acd01c620a86a90d56009c0258d89074e4ae2025c00f004e363c20b8d92804f003c013804b1bda3b72025c027082a1aa435583ed001e00b472e80470de60e9ca3f92b928f236e472186130471009e20a8047005a1aa4355841b084e)))) (q (q (ReplayFast.packedGroup 6 0xf9c19d857d04f6090ca4189c2806b0d141be869a803715f452e800f0876006c2be8a5d001e0cec21d9483006a2d746d18ff7244a139c044803e806b2974007833b0876520c13e82750112090c186401b85b60cec00d82690666061c3a18ff6803716a422d8486801f196c0ba843b006e210452e800f007200d2007c65b1a2e10ec2f580370036196c42487ef109629745ef94ed0d360cfc0078d911a89006e0ba843b006e21043cc883f002a2e2493c804d0bea006a026c04d0876297401c820e809b10ec01b8841002a1fac02582290bfa0792025c65b297a05d421d8037108200d63f58799004f156c676401d8ad2005200dc6b5012100664778011804e004401b883f222e006416d8d01068a006c8e6857f28d600ec0ce81e704ae00540cd884b0f9221043f5837f181e007411483ff009605ca00ec5fd0a861b4454b401b804e004400c82db1a020d140ce8257006e212c3e488410fd60dfc00d88990452005461885fd181d006e9f0802680330674084819b032a045c2ce8e77094a0064614820727c247ba00cc117033a06542ce8e770b8e172c0f3834324ea0132008c027006e21043cc81170d9a00ec367808100221ff4890887b0416100c16382df05b630a411481812416054c00c805f21be4c9c111856d07c5006610581e7044e07240914011804e024c00880191282006c00e86e505b6012c06580d101b2019400282510d9a00ec0949339004a140402a821700e611ac335402596920f8a00ec01913361b3c01381e7010200dc42487ef10821e6408b86cd26c60c54163801d002a00940e4812105ce00d49f08a9f1b55009600c802713364d8c08b94c5012600141f18b49034e060c5d8401d8032266c00e936301260014013802507c62d242bb8b3a804b1b3408b8315077a0c2200ec01913364d8c614802680371ff40134019804e1ff4049801903c20af41f18089101500660cc80270022045c00c8021294a02ec1ff81d88033009c008802503260664a6a84048023009c00d8011003200749f08ed88127079c0408027006e21043b480930afe42bc00a8099109a026c2c28ae919ba03ec0e2409b930e2bd204cc03710821fac33180990b0a27dc51f80fb02bd026601b88410fd61e64574855b19b9024e013808101264f8411440938076054c79a80bf15d1020601381170d9a51ac270818301264c9a013c027033a0772013c0990102009a04cc43b03ce2bcc21d81e7013249fc67240998876009c5b58ae919ba03eca038f650f3e212c201817c812f14ac11440938aea35d2046c14d002901fe07d8bda80fb06ac81e407b80fa01ec03f909119d617844a68cf3000e00dc359884710d24a8a045c4410cb101fe03e807b06761b9411481e700fe424467585e1011a33cc0038037108233d443487690f4e39f41a28cc91de653cc045408d908a3a6203fc07b008a01fc84886c705b61b9443e8070810b0c8c7c8407f99ba0cec3728cf3006e424441f8cf510d21c341c09117267a2c6400a407b83c62b7403f807b02ae103a03ecd4f19da01f4041c243277d01f6a41893b1b3e01ec03f807d07a60b6c37286c700e101f603f8d17290635840f380fd049200dc06081c903de21243f7807d01e627845768d45265600542ba8445275a009203ed1d9006d01eea4182db0dca05546f8400386761b942f7865b000621146a2807b19da52f401c82291a2e483c29886bb0b1603bc6eb407b8cb60cec3728003108a3514483869b1e2e08a40f383c10a7a2bec7c580fb27fe01de0e480de8007196c2f79171000601dc67640038bde520c8b880370cb60cec16d80391a2e000c9079343002a111404f40038bde4f240f380fd01e60cec2f7948322e2196c01c8d1705b600dc9079343002a138c35a81e701fa030437287dd246e072413a800314aa2d24120870d06d6168a03bc037108217bc11b81e72169014e2bd805280eb2bfc4f38b871a3e239c67a400f801e20d2039c00f076901c600794ce80df003c30d4065801e228a030c00f0f0901560078df680a7003c73d404f801e026a026c00f0df100f6252803c8097520c3ef94f2808f078c0234049804e10240238af9004d011e0138935004e001c8ba804302b2211c3e7886916fe33b467585e10c2d010e00382290083150c0f386cf0da203f2016c5770029009e21d8027002e2dda013c229008e00b401380410c5e10ec4d7843b0092210403992988083009c21d822902c2009c023804108760132020c00f009615e402180150876009c0168047237e210441f87990f561fcc0278ebf113253640208c490b1e0232020ca4300822f02027c7990876003c2bc94d916a648e2025c43b004e010c00a92231a7a10ec02488490fde36ac6ab404389fe10ec0138043009d01268df8b9280872264021843b004e17c2021c00f0aea5362013c0431b4e010c21d8229004e054c0988098804f011c01386b708761b544208799280e3392013c4ff0876011c5a6802723ed010e114843b008e014c02189870d62054c025801500921b52021c43b00a613fc0168043008e08a42bd824b0afe29fc007843b00aa24c40138ddb29b22312029c0530e160674447950f00c24c0ca87818d124501867a4804280ab1b3c02a4053808615f46ba805280ab3d8c1794053887600b4096843b0f46005436a82f510921fbc9958d0c8087) (ReplayFast.packedGroup 6 0x410400040078002005401c800705aa0694819403b8002192c3c4877d0dbe453c43b8695287a1bbc00e40398002001c01ac64b0f1201a478b952b015602d4031400780021df400090d5006a3a9c6d780391e420adc03d90c121b216cc9a880b5094a1b1472686ef01360264a2b84ed022203ac00340398002000c86a803500be00e433c90db00764d44860808921b2191c01b403b800200e433c90db10fa20c401b90c08073000405b84110b6621f4860867321b600de008801f10d100d68198015000206944cb87072126201c8d44003800600fc9a88b728067005454c4031a26a142a016c2d50001009e013802d006233d400a8c0f19ba54bc5a840318002009c12682d50efa143c67288f30af606aa016c00126aa000466e8027208201e400a85bb0a1e40d467a894126d2247a007c1e7001d009e0f2800119ca21f46644025a1260002011c77d0001003e00a8323001d006e32580008033191c0004017a60a132200ac0a90001003e0d28f88801700046ae8c331a26162c12380950d762f745be86c728de1bc44a183452a460dfa003c04f00de4f3a002c5350a5e3372001c0010dde453c000864b0002191c001850909ca00fc00240038afa140c22c9443109e000ca5b40058002192c320840e800754a428480010a0e1bbc8d48001007e1b0c9a840018006027c0038003018a003c00c8001000a008c0a6804b00fd0016005800f00710006000800b000a0ce4007802d12de005401c8022802b019400c804b0e1a01fc0358014801f002c848833900a6547401d80428003005c007865f003200d40188027004a008c01b80010066079c07e80491bb201dc03640018032009c007865f0062000400d81e701fa01248b54025802e009c01a801903ce03f40249416802f003c32f80350062005c01c8023004a012c35d80410e0219440f380fd009209da020d40b006500ee013807300310006483800f008a000201cc003018a027c00c804d05b60b940038041004a017477987a5046600e401a803b00aa009a01dc4d7000e003c48687f1105613ec04b92012a6a022c023403981060ceca4582db0dca01842f18673007253cc01d808480c34594030405d8066010400c834506fe009417287c30f821e643f59117011e0ba492781c90cfe0ee43808289007101360208033004a006c84883530d7a46bc01c9202807700fc0f3803b009a019c02e8fb280cf002c04e803f03ce00ec0268005010e019c05681192632000a033c0a10256019c0d08f888143062c073811e810f002c002948b001e00048a68087263100fe7a480a104ba00fa050c25d1e7e001a04fc409000d026604c90ca813b002c05480168137019400e4099a1ae156480740958a6a162c1a980cc81274d4c43684d0802b051c00a4091883608a2046c3bb0451022620e822881031094114407b885208a203cc531045101ce29e8228802b15ac00a406b8b420052032c4e90029016e0de805a80c7523407a405b840606fa02ac0fb237901463c781028003196c0008d54809b00044f2404b80020272024c00128f9011e0008d5a8087000417c40418002455a01fc0010d9100ee0008e8c8073000417540378002458201ac0011a3900ce0008c388063000453040278002351a012c0011ac9008e0008be2803700045c24019800233ca00bc001000e04548b8400f80023582005c00125f9001e00093dc800745c4000c007000610240008a2c80074b5c000c00101c60f8a000c007001e52f4018800103c6075400580030f8a01e41bb9483115e0234808400b800e52f411480030a6e23ac3e24001802e001c0078037108e1efc01d94bd045215f4000850d077210aa000c0070afa0064a47800b001e52f401880510002157424282710cfa1f1200cc00716ba003ca5e803110dd005e003800f297a00c4060400b8036001c00780190416524400b83e707aa294c00594bd006215f43e280630bee4a44113809f23f6510406082648037001c00780190416524400b83e707aa294c3788025297a00c403592910272030481a4019800e15f4a5e800f006206aa00bc007001e52f4018857d0e5e11fc5ae886e802306c46a6400b8812001e00380110016025401182288017004400380950085001e003800314ad001e0088007012a078c01980270492524400587fd127a44fc4b8915280170044003909103c6092404a80330dde06aa003c01b0016005c00381e7000601041148019018205a200dc003002e00440ba81e715c6065c93f90f2802f004400d8229002e008e0f190910492008c08a815310d20822011ccf50022005c0139091004621a40fe40238022005c607802700060d3403d8bb880370044001809519c9005e0018ce480233abc003928510821e6451d81750022072407d82ec8023001c51d801102ea008c14e822880234a6400b80110069005e07d8174802328a42a182290072005c03480030d9e016c0088144802f150c114852d0072000c4df801716ee01a4001801b1a1900e60c885470c5d00d68fb8174804f0254023401b822e004409e400fa97a0122001c0030bde40f2001c00302ea10ec01b88410fd61e6432d80268007003c52e843b003600d41ea804b0072000c207403594ba003c21d803705b6212c3e482ab007e09a46ee80350f4900fe52e800f087600ec01b884102ea006c1dc8aa70392)) (q (ReplayFast.packedGroup 5 0x4c0118029207e021c00680210012185481d4021809a016c108401d80320054016809b000a004c817400b802a006c01684ab006a008c0058d42800b00740028345002a006c023869700c61bc400c84ab006a00b40118021065a441c218826b045e099c021402185de01b403c80850b0214d486e401d800a005425584310075001600a801b008e1a5403186ef005a008ca1e8005007a0072002c01500360064255803500c61bbc011943d08fe011c33986950a160d14016800105de00841a281e700ea4e8c80b800500aa0d4c5ad402183ce4dc403a401580464d440099035003212ac0098023005610446f380870ba6005200cc02300ba00e4035808b0dce006401080270056104403880b7016a005416d804e804f008401180390032000486180030822129c01b90e0804301bc011802f0033004c3c3803f0116003a009c01900ae00640098082802b129c25290c5274616f46a44013803201fc00c808700a2005400d800103ce00840a0805904460874004805f21723ecc7f3905d116a004c013808d0209017e00c8015003600ac24c80068043005400d80230272008202cc1290032021c028801500360504111821d001201648618fe320b242cc0d6810b012e009a02cc025002a008c01740578116020a028c0150036010601180028033005400d80230032015c8f64019803204a400a801b0046001c02880d10272088c10e8009008241747f381ad0822143c012810b013e42e2020c0150046006c003804100af00942084041802a006c015802300a208740048223003204e402f80d10002027c001883d081a3eb48598fe320b20e7c009401980320094020405180a23c8c04885b32185014601580810b663c7200cc0150036008c208401580ca0104037802300ca025400c8057006a513400a805080af049402b401980d2025401180630dde01f4000c0010032011c030802300ca1a4c04c918f1b76016401a807b001d018600c8023012a252a02cca35013a0162005c00b13b9008603080670116023c20780158042049a005c0150015027e00a875481270054049409d802a38e2000c9750001026e00a812e813329a4000405b802a016a04ad42d0001023e00a80a281174d5400040898f120002043c01510d9021600a8860810700544a0407f802a265a03dc3d3000101e600a895680ef0054568406fa91a0002036c015232901ae6f2800080cf393400040658dc20002031d14f00010186383800080bb1b1c0004055802a306a029c015181d013e00a8372809b00541b7404b802a30ba024c0151655011e36f8000808b00546134043802a204a020c015034900d601a80008073) (q (ReplayFast.packedGroup 4 0x1600180131af90006001801b008e1a5403186ef011200140038023000200c466440018006006c023869700c61bc401c802d01120014003800103ce002466e800b001a438c24d809b04b201dc85d400d80a633d45a88ac929123392005c58b19e90026001801b008e1a542f480628007008c001806b0dde022c0028007226a12646d780168007001400380090126004c001800b008200340088353205d00466a4807319e9003600090b906a6483a005c0012a990026002800700460022001c005000e008c0018009804a5192001c0490046000c02280010096079c008400580320014012800900163524022835316dd002e00c8005011200fc00081e70016355c5c38cf5001a2bfa005c0050112006401f800103ce002c024804b002300cc029800d859201cc00f8a5e80170064004800106a65532004c0050112006400080230012002c043800d0b660044870802b2191002e004800501120004011800b0b6619cc00890f9005643aa005c009000a009425580130002129481f8d3c80130014044800903a600fc03386ef003212ac0098023205e021c6d785b308fe325499a80732185002600280250cb63512002c015005a00140228019002a12ac01a802d000a35245b781e715d24b444e740058032005400d84ab000a002c00e80630de2) (ReplayFast.packedGroup 0 0x3005a001400084f3001d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34284 : (runProg 6 (evenMask 217) (s34284,get4 s34284 0) p34284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h46 h54 h56 h64 h74 h78 h84 h92 h99 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34284 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R (R Z7333 u28 28) u92 92),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),Z5224,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 Z1797 99),(R Z5604 u117 117),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2589,(R (R Z6254 u28 28) u92 92),Z2589,Z2589⟩⟩,⟨⟨Z259,(R (R Z4304 u56 56) u120 120),(R (R Z7595 u28 28) u92 92),Z259⟩,⟨(R u7 Z1132 7),Z5332,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),(R (R Z5699 u56 56) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2946 57),Z6492,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z503,(R (R Z4663 u56 56) u120 120),(R Z7839 u108 108),Z503⟩,⟨(R Z1364 u28 28),(R Z5417 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5795 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6744 u74 74) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4833,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2402,Z5988,Z2402,Z2402⟩,⟨Z3505,(R (R Z7064 u74 74) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R Z7393 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1009 84),(R (R Z5255 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1834,Z5630,Z1834,Z1834⟩,⟨(R u99 Z2647 99),(R (R (R Z6310 u16 16) u28 28) u92 92),(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4367 u127 127),(R Z7683 u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z5354,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5731 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R (R Z6546 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5435,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u99 Z2232 99),(R Z5816 u127 127),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3328,(R (R Z6843 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R Z805 u78 78),Z4853,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u1 Z1666 1),Z5532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2428,Z6036,Z2428,Z2428⟩,⟨Z3572,(R (R Z7114 u74 74) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R (R Z7457 u16 16) u108 108),(R u65 Z65 65)⟩,⟨Z1051,Z5278,Z1051,Z1051⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u84 Z2701 84),Z6380,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4432,(R (R Z7743 u28 28) u92 92),(R u7 Z338 7)⟩,⟨Z1222,Z5375,Z1222,Z1222⟩,⟨Z2067,Z5753,Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z6594,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),Z4787,(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,⟨(R u126 Z1544 126),Z5458,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2255,(R Z5842 u127 127),Z2255,Z2255⟩,⟨Z3385,(R Z6940 u16 16),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z4874,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1726,Z5553,Z1726,Z1726⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6100,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3614,(R (R Z7148 u74 74) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z182,Z3922,(R (R Z7530 u28 28) u92 92),Z182⟩,⟨(R u54 Z1089 54),(R (R Z5310 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1927 54),(R Z5676 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6434 u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),Z5395,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2112 121),(R Z5773 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6682,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z651,(R Z4809 u117 117),Z651,Z651⟩,⟨Z1580,Z5483,Z1580,Z1580⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z5869 u56 56) u117 117) u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3445,(R (R Z7000 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z902 84),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1753,(R (R Z5583 u117 117) u127 127),Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6192,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,Z7242,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7347,(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5231 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1808 99),Z5610,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2607 u118 118),Z6270,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨Z292,(R Z4312 u127 127),(R Z7619 u108 108),Z292⟩,⟨(R u7 Z1141 7),Z5338,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R (R Z5705 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2950 121),Z6502,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z517,(R (R Z4683 u56 56) u120 120),Z517,Z517⟩,⟨Z1381,Z5422,Z1381,Z1381⟩,⟨(R (R Z2186 u74 74) u108 108),Z5800,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u126 Z3303 126),Z6770,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4838,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5508 u127 127),Z1640,Z1640⟩,⟨Z2406,Z5998,Z2406,Z2406⟩,⟨Z3522,(R (R (R (R Z7072 u16 16) u28 28) u74 74) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R Z7417 u16 16),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5262,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1838,Z5636,Z1838,Z1838⟩,⟨(R u99 Z2659 99),(R Z6332 u16 16),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z321 71),Z4389,(R (R Z7695 u28 28) u92 92),(R u71 Z321 71)⟩,⟨Z1177,(R (R Z5360 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2023 71),(R Z5737 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4771,Z546,Z546⟩,⟨Z1487,(R Z5439 u117 117),Z1487,Z1487⟩,⟨Z2243,(R (R Z5825 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3341,Z6850,Z3341,Z3341⟩⟩,⟨⟨(R Z810 u78 78),Z4859,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1692 65),Z5537,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2434,Z6050,Z2434,Z2434⟩,⟨Z3589,(R Z7126 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3863,(R Z7481 u16 16),(R Z87 u74 74)⟩,⟨(R Z1072 u117 117),(R Z5288 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1893,Z5661,Z1893,Z1893⟩,⟨(R u84 Z2708 84),Z6392,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4467 u127 127),(R (R Z7747 u28 28) u92 92),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5379 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),(R (R Z5758 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3058 121),Z6610,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u14 Z602 14),Z4791,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1555,(R Z5463 u127 127),Z1555,Z1555⟩,⟨Z2259,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2259,Z2259⟩,⟨Z3412,Z6965,Z3412,Z3412⟩⟩,⟨⟨Z864,(R (R Z4880 u56 56) u120 120),Z864,Z864⟩,⟨Z1736,Z5560,Z1736,Z1736⟩,⟨Z2489,(R Z6126 u74 74),Z2489,Z2489⟩,⟨Z3619,(R (R Z7167 u74 74) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4197,(R Z7561 u108 108),(R u84 Z187 84)⟩,⟨Z1105,Z5316,Z1105,Z1105⟩,⟨(R u54 Z1934 54),Z5680,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2836,Z6446,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z428 65),Z4596,(R Z7772 u108 108),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5400 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),(R Z5778 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3198 126),(R Z6694 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),Z4816,(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1590,(R Z5487 u127 127),Z1590,Z1590⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3452,Z7022,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z906 84),Z5197,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,Z5587,Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3707,Z7259,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R (R (R Z7358 u28 28) u92 92) u108 108),(R u65 Z20 65)⟩,⟨(R Z969 u67 67),Z5241,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5615,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2612 u118 118),Z6284,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R Z297 u78 78),Z4328,Z7641,(R Z297 u78 78)⟩,⟨(R u7 Z1148 7),Z5342,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z6518 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z523,(R (R Z4700 u56 56) u120 120),Z523,Z523⟩,⟨(R Z1388 u92 92),Z5426,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2190,(R Z5806 u127 127),Z2190,Z2190⟩,⟨Z3318,(R Z6788 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z754,Z4843,Z754,Z754⟩,⟨Z1652,Z5513,Z1652,Z1652⟩,⟨Z2415,Z6012,Z2415,Z2415⟩,⟨Z3547,(R (R Z7081 u16 16) u74 74),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R (R (R Z7447 u16 16) u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5267 u127 127),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u99 Z1848 99),(R Z5642 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2669,(R Z6348 u16 16),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z326 71),(R Z4405 u117 117),(R Z7729 u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5366,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2048,(R Z5742 u127 127),Z2048,Z2048⟩,⟨(R u57 Z3019 57),(R (R Z6562 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z561,Z4779,Z561,Z561⟩,⟨Z1497,Z5443,Z1497,Z1497⟩,⟨Z2247,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2247,Z2247⟩,⟨Z3355,Z6873,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R Z4864 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5541 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2449,(R (R Z6062 u28 28) u92 92),Z2449,Z2449⟩,⟨Z3595,(R (R (R Z7132 u28 28) u74 74) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7491 u28 28) u92 92),Z141⟩,⟨Z1076,(R (R Z5295 u56 56) u120 120),Z1076,Z1076⟩,⟨Z1899,Z5666,Z1899,Z1899⟩,⟨(R u54 Z2723 54),Z6408,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z365 71),Z4524,(R (R Z7757 u28 28) u92 92),(R u71 Z365 71)⟩,⟨(R u57 Z1248 57),Z5383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z5762,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6656,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4796 u56 56) u120 120),Z625,Z625⟩,⟨Z1559,(R (R Z5470 u56 56) u120 120),Z1559,Z1559⟩,⟨Z2264,(R Z5858 u117 117),Z2264,Z2264⟩,⟨Z3425,Z6986,Z3425,Z3425⟩⟩,⟨⟨(R Z885 u20 20),Z4887,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,(R Z5565 u127 127),Z1740,Z1740⟩,⟨(R Z2501 u108 108),(R Z6152 u74 74),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3635,(R (R (R Z7192 u16 16) u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R (R Z7578 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5321,Z1116,Z1116⟩,⟨Z1952,(R Z5689 u117 117),Z1952,Z1952⟩,⟨(R Z2848 u56 56),(R (R Z6456 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u14 Z446 14),Z4628,Z7784,(R u14 Z446 14)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z5404 u117 117),(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R u121 Z2128 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z6706,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4823 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),(R Z5493 u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2347,(R Z5972 u16 16),Z2347,Z2347⟩,⟨Z3458,(R Z7032 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z910,(R Z5204 u117 117),Z910,Z910⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨(R u54 Z2561 54),Z6224,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3715,Z7282,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,Z7362,(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z5247,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1830,(R Z5621 u117 117),Z1830,Z1830⟩,⟨(R Z2637 u35 35),(R Z6296 u16 16),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4356 u117 117),Z7654,(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5349 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5716 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2958 121),Z6532,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z532,(R Z4716 u117 117),Z532,Z532⟩,⟨(R Z1392 u92 92),(R Z5430 u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2213 u35 35),(R Z5812 u117 117),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3322,Z6823,Z3322,Z3322⟩⟩,⟨⟨Z801,(R Z4848 u127 127),Z801,Z801⟩,⟨Z1656,(R (R Z5518 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2424,Z6022,Z2424,Z2424⟩,⟨Z3564,(R Z7101 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R (R (R Z7451 u16 16) u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z1044,(R Z5273 u117 117),Z1044,Z1044⟩,⟨Z1857,(R (R Z5650 u56 56) u120 120),Z1857,Z1857⟩,⟨(R (R Z2691 u20 20) u56 56),Z6360,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4412 u56 56) u120 120),(R (R (R Z7737 u28 28) u92 92) u108 108),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1210,Z5371,Z1210,Z1210⟩,⟨(R Z2055 u56 56),(R (R Z5749 u117 117) u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),Z6580,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z577,(R Z4783 u127 127),Z577,Z577⟩,⟨(R u126 Z1533 126),(R Z5453 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2251,(R Z5837 u127 127),Z2251,Z2251⟩,⟨Z3373,Z6920,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),Z4868,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5548 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2453 u127 127),Z6082,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3609,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3883,(R (R Z7523 u28 28) u92 92),(R Z164 u20 20)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R Z1921 u117 117),(R Z5671 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2745 u61 61),Z6418,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4553,(R (R Z7761 u28 28) u92 92),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5390,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3118 u108 108),Z6668,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z646 u78 78),Z4800,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1574,(R Z5477 u117 117),Z1574,Z1574⟩,⟨Z2310,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2310,Z2310⟩,⟨Z3434,(R (R Z6995 u28 28) u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z894 84),Z4892,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,(R (R Z5574 u56 56) u120 120),Z1746,Z1746⟩,⟨(R Z2506 u108 108),(R Z6176 u16 16),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3663,(R (R Z7217 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4252 u127 127),(R (R Z7591 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5326 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1961,Z5693,Z1961,Z1961⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6478 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4640 u56 56) u120 120),(R Z7793 u108 108),(R u14 Z458 14)⟩,⟨Z1355,(R Z5411 u127 127),Z1355,Z1355⟩,⟨(R (R Z2157 u46 46) u58 58),Z5790,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6725,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4827,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5498 u127 127),Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z5980,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7052 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R Z940 u20 20),Z5211,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1792 99),Z5598,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u54 Z2573 54),Z6240,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3722,(R Z7298 u16 16),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,Z7334,(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5225,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1799 99),(R (R Z5605 u56 56) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2590,(R (R Z6256 u28 28) u92 92),Z2590,Z2590⟩⟩,⟨⟨(R u14 Z267 14),Z4305,(R (R Z7596 u28 28) u92 92),(R u14 Z267 14)⟩,⟨(R u7 Z1135 7),Z5333,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2947 57),(R (R Z6494 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z512,(R Z4671 u127 127),(R Z7850 u108 108),Z512⟩,⟨(R Z1365 u28 28),Z5418,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2167,Z5796,Z2167,Z2167⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6747 u74 74),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4835 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5505 u117 117) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2403,(R (R Z5990 u28 28) u92 92),Z2403,Z2403⟩,⟨Z3517,(R Z7066 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,(R Z7394 u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),Z5256,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1835,(R Z5631 u127 127),Z1835,Z1835⟩,⟨(R u99 Z2649 99),(R (R (R Z6312 u16 16) u28 28) u92 92),(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4368 u127 127),(R Z7684 u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5355,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5732,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R (R Z6548 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R Z4728 u56 56) u120 120) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5436,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u99 Z2233 99),Z5817,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3333,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z806 u78 78),(R Z4855 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1677 1),Z5533,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2429,Z6040,Z2429,Z2429⟩,⟨Z3574,(R Z7116 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7458 u16 16),(R u65 Z67 65)⟩,⟨Z1054,Z5279,Z1054,Z1054⟩,⟨Z1879,Z5656,Z1879,Z1879⟩,⟨(R u84 Z2702 84),Z6382,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4439,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),Z5376,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2069,Z5754,Z2069,Z2069⟩,⟨(R u121 Z3046 121),Z6596,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4788,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1547 u78 78),Z5459,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2256,(R (R Z5844 u56 56) u120 120),Z2256,Z2256⟩,⟨Z3386,(R Z6941 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),(R Z4875 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1729,(R Z5555 u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6112 u16 16) u74 74),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3615,(R (R Z7159 u74 74) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3996,(R Z7535 u108 108),(R u84 Z183 84)⟩,⟨(R u54 Z1092 54),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1928,(R (R Z5677 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6436 u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4579 u56 56) u120 120),(R (R Z7766 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5396 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2115 121),(R Z5775 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6686,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4810 u56 56) u120 120),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1581,(R Z5484 u117 117),Z1581,Z1581⟩,⟨Z2325,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2325,Z2325⟩,⟨Z3446,Z7003,Z3446,Z3446⟩⟩,⟨⟨(R u84 Z903 84),(R Z4899 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,(R (R Z5584 u56 56) u120 120),Z1754,Z1754⟩,⟨(R u121 Z2535 121),(R (R Z6194 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R (R Z7249 u28 28) u92 92),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,(R (R Z7353 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R (R Z5232 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5611,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2608 u118 118),Z6272,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z294 u78 78),Z4313,Z7620,(R Z294 u78 78)⟩,⟨(R u7 Z1143 7),(R Z5339 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),Z6512,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z518,(R (R Z4684 u56 56) u120 120),Z518,Z518⟩,⟨Z1384,Z5423,Z1384,Z1384⟩,⟨(R Z2187 u74 74),(R Z5803 u117 117),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3306 126),Z6773,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4839,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1641,Z5509,Z1641,Z1641⟩,⟨Z2407,Z6006,Z2407,Z2407⟩,⟨Z3524,(R (R Z7076 u16 16) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z7418 u16 16),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R Z5264 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1842 u35 35),(R Z5637 u127 127),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨Z2661,(R (R Z6336 u16 16) u108 108),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z4391,(R (R Z7696 u28 28) u92 92),(R u71 Z322 71)⟩,⟨Z1182,Z5361,Z1182,Z1182⟩,⟨Z2030,(R Z5739 u117 117),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z4772,Z548,Z548⟩,⟨Z1494,(R (R Z5440 u56 56) u120 120),Z1494,Z1494⟩,⟨Z2244,(R Z5827 u127 127),Z2244,Z2244⟩,⟨Z3351,(R Z6852 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z811,Z4860,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5538 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z6052,Z2438,Z2438⟩,⟨Z3591,(R (R (R Z7128 u28 28) u74 74) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R Z7482 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5289 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1894,Z5663,Z1894,Z1894⟩,⟨(R u84 Z2712 84),Z6394,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4468 u127 127),(R (R Z7754 u28 28) u92 92),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5759,Z2078,Z2078⟩,⟨(R u121 Z3059 121),(R Z6614 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z603 14),Z4792,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1556,Z5465,Z1556,Z1556⟩,⟨Z2260,(R Z5852 u127 127),Z2260,Z2260⟩,⟨Z3413,Z6976,Z3413,Z3413⟩⟩,⟨⟨Z873,(R Z4882 u127 127),Z873,Z873⟩,⟨Z1737,(R Z5562 u117 117),Z1737,Z1737⟩,⟨Z2490,(R (R (R Z6130 u28 28) u74 74) u92 92),Z2490,Z2490⟩,⟨Z3620,(R (R Z7168 u74 74) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4228,(R Z7562 u108 108),(R Z189 u67 67)⟩,⟨Z1108,Z5317,Z1108,Z1108⟩,⟨Z1937,(R (R Z5684 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2837,Z6448,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),Z4600,Z7775,(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5401,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2123 121),(R (R Z5780 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6698 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4817,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1591,Z5488,Z1591,Z1591⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨Z3454,Z7024,Z3454,Z3454⟩⟩,⟨⟨Z907,Z5198,Z907,Z907⟩,⟨Z1758,Z5588,Z1758,Z1758⟩,⟨(R u121 Z2548 121),Z6212,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3708,(R Z7261 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R (R Z7359 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),(R Z5243 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5616 u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2613,Z6286,Z2613,Z2613⟩⟩,⟨⟨(R Z298 u78 78),Z4332,(R (R Z7646 u28 28) u92 92),(R Z298 u78 78)⟩,⟨(R u7 Z1149 7),Z5344,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R Z5713 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6520 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z525,(R (R (R Z4709 u56 56) u117 117) u120 120),Z525,Z525⟩,⟨(R Z1389 u92 92),(R Z5427 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2196,(R (R Z5808 u56 56) u120 120),Z2196,Z2196⟩,⟨Z3319,Z6800,Z3319,Z3319⟩⟩,⟨⟨Z790,(R Z4845 u117 117),Z790,Z790⟩,⟨(R Z1653 u92 92),Z5514,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2417,(R Z6014 u108 108),Z2417,Z2417⟩,⟨Z3550,(R (R (R Z7085 u28 28) u74 74) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R (R (R Z7448 u16 16) u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z1023,Z5268,Z1023,Z1023⟩,⟨(R u99 Z1850 99),(R (R Z5644 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2674,Z6350,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u117 117),(R (R Z7733 u28 28) u92 92),(R u71 Z330 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5367,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2052,(R (R Z5744 u56 56) u120 120),Z2052,Z2052⟩,⟨(R u57 Z3020 57),(R (R Z6566 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4780 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1498,Z5448,Z1498,Z1498⟩,⟨Z2248,(R (R Z5834 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3357,(R (R (R Z6891 u28 28) u74 74) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4865 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5542,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2450 u127 127),(R (R Z6064 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3596,(R (R (R (R Z7133 u28 28) u74 74) u92 92) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3880,Z7495,Z159⟩,⟨Z1077,Z5296,Z1077,Z1077⟩,⟨Z1902,(R Z5668 u117 117),Z1902,Z1902⟩,⟨(R u54 Z2726 54),(R (R Z6410 u28 28) u92 92),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4543 u56 56) u120 120),(R (R Z7758 u28 28) u92 92),(R u71 Z366 71)⟩,⟨(R u121 Z1265 121),Z5384,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2082 u120 120),(R (R Z5765 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6658 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z637,Z4797,Z637,Z637⟩,⟨Z1560,(R Z5472 u127 127),Z1560,Z1560⟩,⟨Z2266,(R (R Z5859 u117 117) u127 127),Z2266,Z2266⟩,⟨Z3427,Z6990,Z3427,Z3427⟩⟩,⟨⟨(R Z887 u20 20),(R Z4888 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,(R (R Z5569 u56 56) u120 120),Z1741,Z1741⟩,⟨(R Z2502 u108 108),(R Z6162 u74 74),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3637,(R Z7196 u16 16),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4243 u56 56) u120 120),Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1119,Z5322,Z1119,Z1119⟩,⟨Z1954,(R (R Z5690 u56 56) u120 120),Z1954,Z1954⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6460,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4633 u117 117),Z7786,(R u14 Z452 14)⟩,⟨(R (R Z1338 u74 74) u92 92),(R (R Z5405 u56 56) u120 120),(R (R Z1338 u74 74) u92 92),(R (R Z1338 u74 74) u92 92)⟩,⟨Z2136,(R (R Z5786 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6708,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4824,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),Z5494,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2377 126),Z5974,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,(R Z7033 u108 108),Z3488,Z3488⟩⟩,⟨⟨Z915,(R (R Z5205 u56 56) u120 120),Z915,Z915⟩,⟨Z1762,(R Z5594 u117 117),Z1762,Z1762⟩,⟨Z2564,Z6226,Z2564,Z2564⟩,⟨Z3716,(R Z7288 u108 108),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,Z7364,(R u65 Z29 65)⟩,⟨(R u84 Z1003 84),Z5248,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1831,(R (R Z5622 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u99 Z2642 99),(R Z6300 u16 16),(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4359 u56 56) u120 120),(R Z7656 u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5350,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5718,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),(R (R Z6534 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z535,(R (R Z4720 u117 117) u127 127),Z535,Z535⟩,⟨Z1393,Z5432,Z1393,Z1393⟩,⟨(R Z2215 u35 35),(R (R Z5813 u117 117) u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨Z802,Z4849,Z802,Z802⟩,⟨(R Z1657 u92 92),Z5519,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2425,Z6024,Z2425,Z2425⟩,⟨Z3566,(R (R Z7103 u74 74) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R (R (R Z7452 u16 16) u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5274 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1860,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1860,Z1860⟩,⟨Z2694,(R (R Z6362 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨Z334,Z4416,(R (R Z7739 u28 28) u92 92),Z334⟩,⟨(R u84 Z1213 84),(R Z5372 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R (R Z5750 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z3030 57),Z6584,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4784,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u126 Z1535 126),Z5454,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2252,(R Z5839 u117 117),Z2252,Z2252⟩,⟨Z3375,(R (R Z6922 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1715,Z5549,Z1715,Z1715⟩,⟨Z2454,Z6084,Z2454,Z2454⟩,⟨Z3610,(R Z7139 u74 74),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3884,(R (R Z7525 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R u54 Z1083 54),(R (R Z5304 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1923 u117 117),Z5672,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6428,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4555,(R (R Z7762 u28 28) u92 92),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),Z5391,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z5770 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3119 u92 92),Z6672,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z647 u78 78),Z4802,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1577,(R (R Z5478 u56 56) u120 120),Z1577,Z1577⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5866 u56 56) u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,(R (R Z6996 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z897,(R Z4893 u127 127),Z897,Z897⟩,⟨Z1749,(R Z5576 u127 127),Z1749,Z1749⟩,⟨Z2507,Z6180,Z2507,Z2507⟩,⟨Z3665,Z7221,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4288,(R (R Z7592 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u118 118),Z5327,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1963,(R (R Z5695 u56 56) u120 120),Z1963,Z1963⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6480 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u14 Z459 14),Z4644,Z7835,(R u14 Z459 14)⟩,⟨Z1358,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5792 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3230,(R (R Z6733 u16 16) u74 74),Z3230,Z3230⟩⟩,⟨⟨(R u7 Z725 7),Z4828,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5499 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u126 Z2388 126),Z5982,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R (R Z7058 u28 28) u74 74) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z941 u20 20),Z5216,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1793 99),Z5601,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2576,Z6244,Z2576,Z2576⟩,⟨Z3725,(R Z7301 u16 16),Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7337,(R u1 Z7 1)⟩,⟨(R u84 Z947 84),Z5227,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1802 99),Z5606,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2596,Z6260,Z2596,Z2596⟩⟩,⟨⟨Z270,(R Z4309 u127 127),Z7599,Z270⟩,⟨(R u7 Z1137 7),(R Z5336 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),(R Z5703 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6496 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z514,(R Z4672 u127 127),Z514,Z514⟩,⟨Z1367,Z5420,Z1367,Z1367⟩,⟨(R Z2183 u108 108),(R Z5798 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6754 u28 28) u92 92),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4836,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1634,(R (R Z5506 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2404,(R (R Z5992 u28 28) u92 92),Z2404,Z2404⟩,⟨Z3519,(R (R Z7068 u16 16) u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3800,(R Z7406 u16 16),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1015 84),Z5258,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1836,(R Z5634 u117 117),Z1836,Z1836⟩,⟨(R u99 Z2655 99),(R Z6316 u16 16),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z318 71),Z4377,(R (R Z7691 u28 28) u92 92),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z5356,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5734 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2964 121),(R (R Z6550 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4732 u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5437,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u99 Z2235 99),(R (R Z5820 u56 56) u120 120),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3337,(R (R Z6846 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4856 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1678 1),Z5534,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2431,(R Z6044 u16 16),Z2431,Z2431⟩,⟨Z3575,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7476 u16 16),(R u65 Z68 65)⟩,⟨Z1060,(R (R Z5282 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1885,(R Z5659 u117 117),Z1885,Z1885⟩,⟨Z2706,Z6384,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z341 7),Z4440,(R (R Z7745 u28 28) u92 92),(R u7 Z341 7)⟩,⟨(R Z1232 u120 120),Z5377,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2071,Z5755,Z2071,Z2071⟩,⟨(R u121 Z3047 121),Z6598,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),Z4789,(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,⟨Z1553,(R Z5460 u117 117),Z1553,Z1553⟩,⟨Z2257,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2257,Z2257⟩,⟨Z3388,Z6957,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z4876,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1734,(R (R Z5556 u56 56) u120 120),Z1734,Z1734⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6114 u74 74),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3616,(R (R Z7163 u74 74) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4012,Z7540,(R u84 Z184 84)⟩,⟨(R u54 Z1095 54),Z5313,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u54 Z1930 54),Z5678,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6440,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4587 u127 127),(R (R Z7767 u28 28) u92 92),(R u65 Z424 65)⟩,⟨Z1288,Z5397,Z1288,Z1288⟩,⟨(R u121 Z2117 121),(R (R Z5776 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6688,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4812 u127 127),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1584,(R (R Z5485 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2330,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2330,Z2330⟩,⟨Z3447,(R Z7005 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4901 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R (R Z6196 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R (R Z7251 u28 28) u92 92),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,(R (R Z7356 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z958,Z5233,Z958,Z958⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5613 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2610,Z6276,Z2610,Z2610⟩⟩,⟨⟨(R Z295 u78 78),Z4316,(R Z7628 u108 108),(R Z295 u78 78)⟩,⟨(R u7 Z1145 7),Z5340,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z5707 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z6514,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z519,(R (R Z4697 u56 56) u120 120),Z519,Z519⟩,⟨Z1385,Z5424,Z1385,Z1385⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5804 u56 56) u120 120),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R (R Z6783 u16 16) u28 28) u92 92),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4840,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1642,Z5510,Z1642,Z1642⟩,⟨Z2412,Z6008,Z2412,Z2412⟩,⟨Z3545,(R (R Z7077 u16 16) u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R Z7438 u16 16),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5265 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u99 Z1845 99),(R Z5639 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2666,(R Z6340 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z324 71),Z4392,Z7699,(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z5362 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2035,(R (R Z5740 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6558 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z550,Z4774,Z550,Z550⟩,⟨Z1495,Z5441,Z1495,Z1495⟩,⟨Z2245,(R Z5828 u117 117),Z2245,Z2245⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R (R Z5539 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2440,Z6056,Z2440,Z2440⟩,⟨Z3593,(R (R (R Z7129 u28 28) u74 74) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R (R Z7484 u16 16) u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),Z5292,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1895,Z5664,Z1895,Z1895⟩,⟨(R Z2713 u120 120),Z6400,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4472,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R Z5381 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),(R Z5760 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3060 121),Z6622,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u14 Z609 14),Z4793,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1557,Z5467,Z1557,Z1557⟩,⟨Z2261,(R (R Z5854 u56 56) u120 120),Z2261,Z2261⟩,⟨Z3422,(R Z6978 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z882,Z4883,Z882,Z882⟩,⟨Z1738,(R (R Z5563 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2495,(R (R (R Z6132 u28 28) u74 74) u92 92),Z2495,Z2495⟩,⟨Z3632,(R (R Z7169 u74 74) u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z4231,(R (R Z7568 u28 28) u92 92),Z194⟩,⟨Z1110,Z5319,Z1110,Z1110⟩,⟨(R u54 Z1940 54),(R Z5686 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2838,Z6452,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),(R Z4619 u127 127),Z7782,(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5402 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R Z6700 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),Z4820,(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1600,(R Z5490 u117 117),Z1600,Z1600⟩,⟨Z2345,Z5964,Z2345,Z2345⟩,⟨Z3455,Z7026,Z3455,Z3455⟩⟩,⟨⟨Z908,Z5200,Z908,Z908⟩,⟨Z1759,Z5590,Z1759,Z1759⟩,⟨(R Z2556 u117 117),Z6214,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3710,(R Z7279 u108 108),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R (R Z7360 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),(R (R Z5244 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,Z5618,Z1818,Z1818⟩,⟨Z2620,Z6288,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),Z4340,(R (R (R Z7648 u28 28) u92 92) u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5345,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6524,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z526,(R (R (R Z4711 u56 56) u117 117) u120 120),Z526,Z526⟩,⟨(R Z1390 u92 92),(R (R Z5428 u56 56) u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2210 u35 35),Z5809,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3320,(R (R Z6808 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z791,(R (R Z4846 u56 56) u120 120),Z791,Z791⟩,⟨(R Z1654 u92 92),Z5515,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2418,(R Z6016 u108 108),Z2418,Z2418⟩,⟨Z3551,(R Z7093 u74 74),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R (R (R (R Z7449 u16 16) u28 28) u92 92) u108 108),(R u1 Z42 1)⟩,⟨Z1032,Z5271,Z1032,Z1032⟩,⟨(R u99 Z1851 99),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2680,Z6352,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4409 u56 56) u120 120),(R (R Z7735 u28 28) u92 92),(R u71 Z331 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5369 u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),(R Z5746 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),(R (R Z6568 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4781 u56 56) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1499,(R Z5450 u117 117),Z1499,Z1499⟩,⟨Z2249,(R (R Z5835 u56 56) u120 120),Z2249,Z2249⟩,⟨Z3359,(R Z6895 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5543,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u127 127),Z6068,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3606,(R (R (R Z7134 u28 28) u74 74) u92 92),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,Z7510,(R Z162 u20 20)⟩,⟨Z1079,(R Z5299 u117 117),Z1079,Z1079⟩,⟨Z1919,(R (R Z5669 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u54 Z2729 54),(R (R Z6412 u28 28) u92 92),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4544 u56 56) u120 120),(R (R (R Z7759 u28 28) u92 92) u108 108),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R (R Z5387 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z5766,Z2083,Z2083⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6660 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z641,(R Z4798 u127 127),Z641,Z641⟩,⟨Z1566,Z5475,Z1566,Z1566⟩,⟨Z2268,(R (R Z5860 u56 56) u120 120),Z2268,Z2268⟩,⟨Z3428,(R (R Z6992 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u84 Z891 84),(R Z4890 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,Z5570,Z1743,Z1743⟩,⟨(R Z2503 u108 108),(R Z6164 u74 74),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3656,Z7209,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4244 u56 56) u120 120),(R (R Z7588 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u118 118),(R (R Z5324 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z5691,Z1957,Z1957⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6472,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4636 u117 117),(R Z7791 u108 108),(R u14 Z453 14)⟩,⟨(R (R Z1340 u74 74) u92 92),(R Z5407 u127 127),(R (R Z1340 u74 74) u92 92),(R (R Z1340 u74 74) u92 92)⟩,⟨Z2140,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2140,Z2140⟩,⟨(R u126 Z3206 126),Z6710,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4825 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),(R Z5495 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),Z5976,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3491,(R (R (R Z7043 u28 28) u74 74) u92 92),Z3491,Z3491⟩⟩,⟨⟨Z917,Z5206,Z917,Z917⟩,⟨Z1763,(R (R Z5595 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u54 Z2567 54),Z6232,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3718,(R Z7289 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3776,(R Z7366 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z1006 84),Z5249,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1832,Z5626,Z1832,Z1832⟩,⟨Z2643,(R Z6304 u16 16),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4360 u56 56) u120 120),(R Z7674 u108 108),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5351 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R (R Z5722 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),(R (R Z6536 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z538,(R (R Z4723 u56 56) u120 120),Z538,Z538⟩,⟨Z1447,Z5433,Z1447,Z1447⟩,⟨(R u99 Z2226 99),(R (R Z5814 u56 56) u120 120),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3325,(R (R Z6840 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z803,Z4850,Z803,Z803⟩,⟨(R Z1658 u92 92),(R Z5520 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2426,Z6026,Z2426,Z2426⟩,⟨Z3569,(R (R (R Z7108 u28 28) u74 74) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7455 u16 16),(R u65 Z62 65)⟩,⟨Z1047,Z5275,Z1047,Z1047⟩,⟨Z1863,(R Z5652 u127 127),Z1863,Z1863⟩,⟨Z2695,(R (R Z6364 u28 28) u92 92),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z335 7),(R Z4417 u127 127),(R (R Z7740 u28 28) u92 92),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5373,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2058,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2058,Z2058⟩,⟨(R u57 Z3031 57),(R Z6588 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4785,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨(R u126 Z1539 126),Z5456,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2253,(R (R Z5840 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3382,Z6923,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z4870,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,(R Z5550 u127 127),Z1723,Z1723⟩,⟨Z2459,(R Z6086 u108 108),Z2459,Z2459⟩,⟨Z3611,(R (R Z7141 u74 74) u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3885,(R (R (R Z7527 u28 28) u92 92) u108 108),(R Z166 u20 20)⟩,⟨(R u54 Z1086 54),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6430,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z387,Z4556,(R (R (R Z7763 u28 28) u92 92) u108 108),Z387⟩,⟨(R u121 Z1276 121),Z5392,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2100 57),(R (R Z5771 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6674 u108 108),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z649 u78 78),Z4807,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1578,(R Z5480 u127 127),Z1578,Z1578⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z899,(R (R Z4895 u56 56) u120 120),Z899,Z899⟩,⟨Z1750,(R (R Z5578 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u57 Z2509 57),Z6184,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z7232,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4301 u56 56) u120 120),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u118 118),Z5329,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,Z5696,Z1968,Z1968⟩,⟨(R u57 Z2940 57),Z6484,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z464,(R Z4647 u127 127),Z7836,Z464⟩,⟨Z1361,(R (R Z5415 u56 56) u120 120),Z1361,Z1361⟩,⟨(R Z2160 u58 58),(R (R Z5793 u56 56) u120 120),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3231,(R (R (R Z6738 u28 28) u74 74) u92 92),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z733 71),Z4830,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5500 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2391 126),Z5984,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7059 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R Z942 u20 20),(R Z5218 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1794 99),Z5602,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u54 Z2579 54),Z6248,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3727,(R (R Z7322 u28 28) u92 92),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3739,(R (R Z7343 u28 28) u92 92),(R u1 Z10 1)⟩,⟨(R u84 Z948 84),Z5228,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1805 99),Z5609,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2602,Z6264,Z2602,Z2602⟩⟩,⟨⟨Z289,(R Z4311 u127 127),Z7618,Z289⟩,⟨(R u7 Z1139 7),(R (R Z5337 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),(R (R Z5704 u117 117) u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2949 121),Z6500,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z515,(R (R Z4681 u56 56) u120 120),Z515,Z515⟩,⟨Z1378,Z5421,Z1378,Z1378⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5799 u56 56) u120 120),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u126 Z3302 126),Z6758,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4837 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1635,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1635,Z1635⟩,⟨Z2405,Z5996,Z2405,Z2405⟩,⟨Z3521,(R (R Z7069 u16 16) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R (R (R Z7413 u16 16) u28 28) u92 92),Z35⟩,⟨(R (R u84 Z1017 84) u92 92),Z5261,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1837,(R (R Z5635 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u99 Z2658 99),(R Z6328 u16 16),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z320 71),Z4380,(R (R (R Z7693 u28 28) u92 92) u108 108),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),Z5357,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5735 u56 56) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6552 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z545 u67 67),Z4768,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5438,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2238 u108 108),Z5821,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3339,(R (R Z6847 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u78 78),Z4857,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5535,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2432,Z6048,Z2432,Z2432⟩,⟨Z3579,(R (R Z7124 u74 74) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R (R Z7479 u16 16) u108 108),(R u65 Z71 65)⟩,⟨Z1070,Z5283,Z1070,Z1070⟩,⟨Z1888,(R (R Z5660 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u84 Z2707 84),(R Z6386 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4459 u56 56) u120 120),(R (R Z7746 u28 28) u92 92),(R u7 Z344 7)⟩,⟨Z1235,(R Z5378 u117 117),Z1235,Z1235⟩,⟨Z2074,(R Z5757 u117 117),Z2074,Z2074⟩,⟨(R u121 Z3048 121),Z6600,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4790,Z599,Z599⟩,⟨Z1554,(R (R Z5461 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2258,(R (R Z5850 u56 56) u120 120),Z2258,Z2258⟩,⟨Z3390,(R (R Z6961 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z859,Z4877,Z859,Z859⟩,⟨Z1735,(R Z5558 u127 127),Z1735,Z1735⟩,⟨Z2484,(R Z6118 u74 74),Z2484,Z2484⟩,⟨Z3618,(R Z7165 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4047 u127 127),(R Z7553 u108 108),(R u84 Z186 84)⟩,⟨Z1103,Z5314,Z1103,Z1103⟩,⟨Z1931,(R Z5679 u127 127),Z1931,Z1931⟩,⟨Z2825,Z6442,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),(R Z4588 u127 127),Z7770,(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),(R Z6692 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),Z4813,(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1585,Z5486,Z1585,Z1585⟩,⟨Z2336,Z5954,Z2336,Z2336⟩,⟨Z3451,Z7010,Z3451,Z3451⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,(R Z5586 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6200,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R (R Z7357 u28 28) u92 92),(R u1 Z18 1)⟩,⟨Z961,Z5237,Z961,Z961⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5614 u56 56) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2611 u118 118),(R Z6280 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z296,Z4320,Z7637,Z296⟩,⟨(R u7 Z1146 7),Z5341,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5708,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z6516,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z522,(R (R Z4699 u56 56) u120 120),Z522,Z522⟩,⟨Z1386,Z5425,Z1386,Z1386⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨Z3317,(R Z6787 u16 16),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z751 71),Z4842,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,Z5511,Z1646,Z1646⟩,⟨Z2413,Z6010,Z2413,Z2413⟩,⟨Z3546,(R (R Z7080 u16 16) u74 74),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R (R (R Z7444 u16 16) u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5266,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u99 Z1847 99),(R (R Z5640 u56 56) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2668,(R Z6342 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),Z4400,Z7720,(R u71 Z325 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5365,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2041,Z5741,Z2041,Z2041⟩,⟨Z3018,(R (R Z6560 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z555,Z4775,Z555,Z555⟩,⟨Z1496,(R Z5442 u127 127),Z1496,Z1496⟩,⟨Z2246,(R (R Z5829 u56 56) u120 120),Z2246,Z2246⟩,⟨Z3353,Z6871,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),Z4862,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5540,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2448 u127 127),Z6060,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3594,(R (R (R Z7131 u28 28) u74 74) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R Z7486 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5294 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1897,Z5665,Z1897,Z1897⟩,⟨(R u54 Z2722 54),Z6404,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4504 u56 56) u120 120),(R (R Z7756 u28 28) u92 92),(R u71 Z364 71)⟩,⟨(R u57 Z1245 57),Z5382,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),Z5761,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨Z615,(R Z4795 u117 117),Z615,Z615⟩,⟨Z1558,(R Z5469 u117 117),Z1558,Z1558⟩,⟨Z2262,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2262,Z2262⟩,⟨Z3424,Z6980,Z3424,Z3424⟩⟩,⟨⟨Z884,(R (R Z4886 u56 56) u120 120),Z884,Z884⟩,⟨Z1739,Z5564,Z1739,Z1739⟩,⟨Z2500,(R Z6146 u74 74),Z2500,Z2500⟩,⟨Z3633,Z7182,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4236,Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,Z5320,Z1114,Z1114⟩,⟨Z1951,Z5687,Z1951,Z1951⟩,⟨Z2839,(R (R Z6454 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R Z436 u74 74),Z4624,(R Z7783 u108 108),(R Z436 u74 74)⟩,⟨(R Z1336 u92 92),Z5403,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u121 Z2126 121),(R Z5784 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),Z6702,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z705,(R Z4822 u117 117),Z705,Z705⟩,⟨(R Z1601 u127 127),(R (R Z5491 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2346,Z5968,Z2346,Z2346⟩,⟨Z3456,(R Z7031 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z909,Z5202,Z909,Z909⟩,⟨Z1760,Z5591,Z1760,Z1760⟩,⟨Z2560,Z6216,Z2560,Z2560⟩,⟨Z3713,Z7280,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R (R Z7361 u28 28) u92 92),(R u65 Z23 65)⟩,⟨(R u84 Z1000 84),Z5245,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1829,Z5619,Z1829,Z1829⟩,⟨(R Z2634 u35 35),Z6292,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u7 Z303 7),Z4344,(R (R Z7650 u28 28) u92 92),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),Z5346,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6526,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z529,(R (R (R Z4712 u56 56) u117 117) u120 120),Z529,Z529⟩,⟨(R Z1391 u92 92),Z5429,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2212,(R (R (R Z5811 u56 56) u117 117) u120 120),Z2212,Z2212⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨Z794,Z4847,Z794,Z794⟩,⟨(R Z1655 u92 92),(R Z5517 u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2423,Z6020,Z2423,Z2423⟩,⟨Z3563,(R (R (R Z7097 u28 28) u74 74) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R (R (R Z7450 u16 16) u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z1038,Z5272,Z1038,Z1038⟩,⟨(R u99 Z1854 99),(R (R Z5649 u117 117) u127 127),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6356,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4411 u56 56) u120 120),(R (R Z7736 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R Z5370 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u56 56),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),Z6572,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4782,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),(R (R Z5451 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2250,(R (R (R Z5836 u56 56) u120 120) u127 127),Z2250,Z2250⟩,⟨Z3372,Z6911,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R Z4867 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5545,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u127 127),Z6080,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3608,(R (R (R Z7135 u28 28) u74 74) u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z163,Z3882,Z7520,Z163⟩,⟨(R u54 Z1080 54),(R (R Z5300 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R Z1920 u117 117),Z5670,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2735,Z6416,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z368 71),Z4548,(R (R Z7760 u28 28) u92 92),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R Z5389 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z5767 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4799,Z644,Z644⟩,⟨Z1569,Z5476,Z1569,Z1569⟩,⟨Z2295,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2295,Z2295⟩,⟨Z3430,(R (R Z6993 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z4891 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R Z5571 u127 127),Z1744,Z1744⟩,⟨(R Z2505 u108 108),Z6172,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3661,(R Z7211 u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R (R Z7589 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1125 u118 118),Z5325,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1959,(R Z5692 u127 127),Z1959,Z1959⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6476,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z456,(R (R Z4639 u56 56) u120 120),(R Z7792 u108 108),Z456⟩,⟨Z1341,(R (R Z5409 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2151,(R Z5788 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3209 126),(R Z6716 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4826,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),(R (R Z5496 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2382 126),Z5978,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3495,(R (R Z7049 u74 74) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z938 u20 20),(R Z5207 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1764,Z5596,Z1764,Z1764⟩,⟨(R u54 Z2572 54),(R Z6236 u16 16),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3719,(R (R (R Z7297 u16 16) u28 28) u92 92),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R Z7392 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R Z5254 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1833,(R (R Z5629 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u99 Z2645 99),(R Z6308 u16 16),(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,(R Z7682 u108 108),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z5353,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5729 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),(R (R Z6538 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z4724 u56 56) u120 120),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨(R u99 Z2230 99),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3326,(R (R Z6842 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨Z804,Z4852,Z804,Z804⟩,⟨Z1659,(R (R Z5529 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2427,Z6028,Z2427,Z2427⟩,⟨Z3570,(R Z7112 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R Z7456 u16 16),(R u65 Z64 65)⟩,⟨Z1049,(R Z5276 u127 127),Z1049,Z1049⟩,⟨(R Z1870 u108 108),Z5653,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2696 84),Z6370,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4419 u127 127),(R (R Z7742 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5374,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,(R Z5752 u127 127),Z2061,Z2061⟩,⟨(R u57 Z3032 57),Z6592,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z4786,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,⟨(R u126 Z1541 126),Z5457,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2254,Z5841,Z2254,Z2254⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4873 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5551,Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z6092,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3613,(R Z7143 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3886,(R (R Z7529 u28 28) u92 92),(R u84 Z181 84)⟩,⟨Z1088,(R (R Z5309 u117 117) u127 127),Z1088,Z1088⟩,⟨Z1925,Z5674,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6432,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4560,(R (R (R Z7764 u28 28) u92 92) u108 108),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5394 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),Z5772,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3121 u92 92) u108 108),Z6680,(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨(R Z650 u78 78),Z4808,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1579,Z5481,Z1579,Z1579⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5868 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,(R (R Z6999 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u84 Z901 84),Z4896,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1752,(R (R (R Z5581 u56 56) u117 117) u120 120),Z1752,Z1752⟩,⟨(R u57 Z2512 57),Z6188,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7234 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4303 u56 56) u120 120),(R (R Z7594 u28 28) u92 92),Z247⟩,⟨Z1129,Z5330,Z1129,Z1129⟩,⟨(R Z1971 u118 118),(R Z5697 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2941 57),Z6488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,(R Z4648 u127 127),(R Z7837 u108 108),Z493⟩,⟨(R Z1363 u28 28),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5794,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6742 u74 74),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4832,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,Z5986,Z2401,Z2401⟩,⟨Z3503,(R Z7062 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z943,(R (R Z5219 u56 56) u120 120),Z943,Z943⟩,⟨(R u99 Z1796 99),Z5603,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2584 u58 58),Z6252,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3729,Z7326,Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34284 ok34284)
