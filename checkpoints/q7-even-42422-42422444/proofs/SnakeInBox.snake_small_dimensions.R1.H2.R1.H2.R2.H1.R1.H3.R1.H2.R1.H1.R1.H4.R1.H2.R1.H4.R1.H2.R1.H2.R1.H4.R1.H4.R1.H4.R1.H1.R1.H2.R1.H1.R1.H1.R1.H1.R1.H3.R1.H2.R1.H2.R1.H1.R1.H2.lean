import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s19312 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105565599039546) (lf 155653) (lf 155653)) (node (lf 11068316684945203691532) (lf 855777395541000234) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 66526963769429) (lf 3473755)) (node (node (lf 5436219409) (lf 8265105231896812109908) (lf 5436219409) (lf 5436219409)) (node (lf 4362526761) (lf 7969741112153366380552) (lf 4362526761) (lf 4362526761)) (lf 1108016365720846534) (lf 810733701544968220)) (node (node (lf 15944730714125) (lf 136355548954736) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 7969930293024530235454) (lf 14161600707) (lf 14161600707)) (lf 811091) (lf 117659019165736)) (node (node (lf 810742502202318980) (lf 1130488178931875862) (lf 810742502202318980) (lf 810742502202318980)) (lf 121509793800333) (lf 3227913) (lf 8855301945472603127860))) (node (node (node (lf 2483134469) (lf 9150639005135377612858) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 138002668585008) (lf 7449468967) (lf 7449468967)) (lf 12765696388194831515674) (lf 3285391)) (node (node (lf 12147990677) (lf 131955623329876) (lf 12147990677) (lf 12147990677)) (node (lf 105015911211163) (lf 7969876222341210996748) (lf 105015911211163) (lf 105015911211163)) (lf 991333) (lf 8265006121918684200988)) (node (node (lf 1269911) (lf 1130493675550572552) (lf 1269911) (lf 1269911)) (lf 1630279) (lf 1859795) (lf 9150395803058917769260)) (node (node (lf 1384489) (lf 1130491477735243802) (lf 1384489) (lf 1384489)) (lf 6510223437) (lf 3277079) (lf 8634085131775761973300))) (node (node (node (lf 581639) (lf 105559827890240) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 1130512371275055172) (lf 12550856883) (lf 12550856883)) (lf 53332689952801) (lf 11274616843)) (node (node (lf 12282159251) (lf 131948912345178) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244527) (lf 7231979445490303877146) (lf 35738356244527) (lf 35738356244527)) (lf 9224444023324234498218) (lf 10469720092)) (node (node (lf 12953329821) (lf 1130525561388253192) (lf 12953329821) (lf 12953329821)) (lf 663621) (lf 16577781975) (lf 117659287601196)) (node (node (lf 401449) (lf 1103489671583268896) (lf 401449) (lf 401449)) (lf 46734814781461) (lf 3309863) (lf 102266795671606))) (node (node (node (lf 112711552835717) (lf 8855392030659290234956) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 1130522267282505802) (lf 7986405415) (lf 7986405415)) (lf 7181492323) (lf 92369446043676)) (node (node (lf 972865490509791368) (lf 136354475212896) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362575921) (lf 7231979454286396899370) (lf 4362575921) (lf 4362575921)) (lf 16108085482) (lf 7084360464600666636328)) (node (node (lf 1351717) (lf 1103496267310956556) (lf 1351717) (lf 1351717)) (lf 15705145547) (lf 2056429) (lf 819754094939258932)) (node (node (lf 90068884532267569981440010) (lf 1103500666968145956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610110881991) (lf 3277119) (lf 9150548930943806783542)))) (node (node (node (node (lf 1204357) (lf 8634031091878768312378) (lf 1204357) (lf 1204357)) (node (lf 95119165653132) (lf 1130514568553513002) (lf 95119165653132) (lf 95119165653132)) (lf 14564384981) (lf 3375457)) (node (node (lf 1812127763) (lf 116554944168020) (lf 1812127763) (lf 1812127763)) (node (lf 8120705077) (lf 7305766411889671651336) (lf 8120705077) (lf 8120705077)) (lf 1108016365720617126) (lf 6863008536317934354460)) (node (node (lf 88521223397525) (lf 138002266234954) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 7969885260326791331908) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 1035920280117870632)) (node (node (lf 88859811120682653817520134) (lf 1130496975025029142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707854107422429315212) (lf 3195149) (lf 8265096207105371308084))) (node (node (node (lf 11074084997) (lf 136351925076026) (lf 11074084997) (lf 11074084997)) (node (lf 91880723694654925561987088) (lf 138003608223792) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14832804045) (lf 3252619)) (node (node (lf 14295670933) (lf 9150593984532266614870) (lf 14295670933) (lf 14295670933)) (node (lf 4362575931) (lf 7010483405318030360596) (lf 4362575931) (lf 4362575931)) (lf 8121098281) (lf 9150449837458353291292)) (node (node (lf 1826967) (lf 137997836484616) (lf 1826967) (lf 1826967)) (lf 15436669122) (lf 2007157) (lf 7084387488397454164012)) (node (node (lf 3288670247) (lf 137999044444186) (lf 3288670247) (lf 3288670247)) (lf 131956429430988) (lf 3277083) (lf 12080414772))) (node (node (node (lf 11342520453) (lf 9150593972437638709312) (lf 11342520453) (lf 11342520453)) (node (lf 1482805) (lf 972885279906660420) (lf 1482805) (lf 1482805)) (lf 1585320401054597152) (lf 864791188308672523)) (node (node (lf 14429905047) (lf 1117021358502264922) (lf 14429905047) (lf 14429905047)) (node (lf 1432179320012849198) (lf 7231979448788838760480) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 15906726061) (lf 10469802012)) (node (node (lf 2617548835) (lf 1130485979237498892) (lf 2617548835) (lf 2617548835)) (lf 565257) (lf 2039929) (lf 9150593961442522431532)) (node (node (lf 92919873962120) (lf 1130517866417356832) (lf 92919873962120) (lf 92919873962120)) (lf 12544308436063486509076) (lf 3522861) (lf 864791190724673590))) (node (node (node (lf 112161729912964) (lf 9150593979034708475980) (lf 112161729912964) (lf 112161729912964)) (node (lf 65425170161703) (lf 1103512764549021776) (lf 65425170161703) (lf 65425170161703)) (lf 15772442819) (lf 774704903854850076)) (node (node (lf 118757994430600) (lf 1117021358502264932) (lf 118757994430600) (lf 118757994430600)) (node (lf 1581246) (lf 891820483057057840) (lf 1581246) (lf 1581246)) (lf 7584210993) (lf 7084369471799921393704)) (node (node (lf 55528894341157) (lf 1130525561656688652) (lf 55528894341157) (lf 55528894341157)) (lf 44535388921869) (lf 1941725) (lf 7822257255745224917044)) (node (node (lf 129205167022243) (lf 1130496976098770982) (lf 129205167022243) (lf 129205167022243)) (lf 9076798002144061571222) (lf 3162439) (lf 9150593966940080570422)))) (node (node (node (node (lf 1597587) (lf 1053944574500356154) (lf 1597587) (lf 1597587)) (node (lf 3288719403) (lf 1130534359763107882) (lf 3288719403) (lf 3288719403)) (lf 16711885013) (lf 3424613)) (node (node (lf 12013756563) (lf 1053958868151599188) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058732671028) (lf 7305793433487435923464) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 843877) (lf 7527109337371195686940)) (node (node (lf 990879889489084564) (lf 1103463281693196296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 8191327254005001420868) (lf 55531042086981) (lf 55531042086981)) (lf 2007219) (lf 8855473075661373751336)) (node (node (lf 127004935774371) (lf 1103489670912180246) (lf 127004935774371) (lf 127004935774371)) (lf 6376005711) (lf 3211535) (lf 116560312827956))) (node (node (node (lf 13221601413) (lf 954868680830386240) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 1130514569895690302) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3375485)) (node (node (lf 117110136283269) (lf 9150639020528540401750) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575925) (lf 7010510428015306260502) (lf 4362575925) (lf 4362575925)) (lf 61030076801067) (lf 9150539909450900865052)) (node (node (lf 53330676293661) (lf 1130511267736879112) (lf 53330676293661) (lf 53330676293661)) (lf 5973270597) (lf 958517) (lf 864785693166534700)) (node (node (lf 335911) (lf 1130522264061280282) (lf 335911) (lf 335911)) (lf 1728595) (lf 3178785) (lf 9150666023434607001652))) (node (node (node (lf 352267) (lf 12885721152) (lf 352267) (lf 352267)) (node (lf 134152566751396) (lf 1130534361507938372) (lf 134152566751396) (lf 134152566751396)) (lf 123709622460577) (lf 102260621656071)) (node (node (lf 10805764233) (lf 1117015860944076896) (lf 10805764233) (lf 10805764233)) (node (lf 12819325111) (lf 8191246171619522560036) (lf 12819325111) (lf 12819325111)) (lf 1080994218401956012) (lf 128653330300956)) (node (node (lf 11476967587) (lf 1130494775330652172) (lf 11476967587) (lf 11476967587)) (lf 729097) (lf 16712106200) (lf 9150620983040286703660)) (node (node (lf 11342741640) (lf 1130494776941264932) (lf 11342741640) (lf 11342741640)) (lf 9003002017000365523092) (lf 3309873) (lf 105565330604086))) (node (node (node (lf 1140957193) (lf 1117004865827799116) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161190) (lf 1130534362850115672) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1892455) (lf 9150359765465805717532)) (node (node (lf 10404368996933625331722) (lf 16643981412) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1597507) (lf 7305793463174249873470) (lf 1597507) (lf 1597507)) (lf 16175186156) (lf 102265856147496)) (node (node (lf 99517413531813) (lf 1130493676355878932) (lf 99517413531813) (lf 99517413531813)) (lf 130306155323595) (lf 3252619) (lf 102266661453876)) (node (node (lf 1053944578930204834) (lf 1130511269750145062) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1777753) (lf 3375445) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 1053944574500438074) (lf 872488965) (lf 872488965)) (node (lf 3154468903) (lf 134703462531120) (lf 3154468903) (lf 3154468903)) (lf 52232909840411) (lf 3359083)) (node (node (lf 12147925139) (lf 126458065109076) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124558541550665770) (lf 7010456379322219577356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8121016361) (lf 102265050841116)) (node (node (lf 1319067) (lf 1130488177992351752) (lf 1319067) (lf 1319067)) (node (lf 112163408068740) (lf 8781623070961850581072) (lf 112163408068740) (lf 112163408068740)) (lf 2023603) (lf 131952670539816)) (node (node (lf 126455112851618) (lf 1130514567211335702) (lf 126455112851618) (lf 126455112851618)) (lf 6375989319) (lf 3195157) (lf 98962758123572))) (node (node (node (lf 7231862348606289805445) (lf 116561118134336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282405043) (lf 1130522266477199422) (lf 12282405043) (lf 12282405043)) (lf 1576312102422495310) (lf 3473789)) (node (node (lf 1252047976952643590) (lf 136353804124246) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 4094074909) (lf 7305793441184017317910) (lf 4094074909) (lf 4094074909)) (lf 13355992207350703931434) (lf 9150548916650155622428)) (node (node (lf 1319069) (lf 1130514566271811592) (lf 1319069) (lf 1319069)) (lf 5436399625) (lf 7986798647) (lf 9150503889449974857772)) (node (node (lf 3288670245) (lf 1130494776672829472) (lf 3288670245) (lf 3288670245)) (lf 14430150867) (lf 3162407) (lf 7896044233139708969014))) (node (node (node (lf 80999653353768227677749252) (lf 128655746220096) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 1103500669249847366) (lf 1499191) (lf 1499191)) (lf 1013431976446263456) (lf 12885426187)) (node (node (lf 14563942549) (lf 9150639026026098540640) (lf 14563942549) (lf 14563942549)) (node (lf 35738356260897) (lf 8191210143922015158310) (lf 35738356260897) (lf 35738356260897)) (lf 62129856929839) (lf 7084324435803647606824)) (node (node (lf 12013854883) (lf 1130507969470382092) (lf 12013854883) (lf 12013854883)) (lf 58829979607107) (lf 1007675) (lf 136350985551916)) (node (node (lf 58827831877675) (lf 1103490771363348516) (lf 58827831877675) (lf 58827831877675)) (lf 48934106488855) (lf 3359035) (lf 954863183272247350))) (node (node (node (lf 3288473609) (lf 9150639015030982262860) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 7674521149379438624776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 127008828350631) (lf 7822230220953321111580)) (node (node (lf 102265051635858) (lf 136354877866086) (lf 102265051635858) (lf 102265051635858)) (node (lf 13624713411) (lf 8191237178713918963774) (lf 13624713411) (lf 13624713411)) (lf 958563) (lf 9150503887250951602216)) (node (node (lf 810742502202319010) (lf 1130507970007253012) (lf 810742502202319010) (lf 810742502202319010)) (lf 121510062301381) (lf 3416479) (lf 864790090541957172)) (node (node (lf 26941055131661) (lf 1103500667102363686) (lf 26941055131661) (lf 26941055131661)) (lf 6510288983) (lf 3359063) (lf 7527136375461634375738))))) (node (node (node (node (node (lf 286725) (lf 9150503897146556252218) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 1130507971483648042) (lf 95119232770189) (lf 95119232770189)) (lf 8120901717) (lf 3490139)) (node (node (lf 1204243) (lf 963886875201421396) (lf 1204243) (lf 1204243)) (node (lf 8120705079) (lf 972852292208689160) (lf 8120705079) (lf 8120705079)) (lf 1108016365720846502) (lf 8633886960198017777692)) (node (node (lf 18143888187405) (lf 137999045009434) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8191291221909447508030) (lf 15235342531) (lf 15235342531)) (lf 811059) (lf 11275026472)) (node (node (lf 1368103) (lf 1130491477466808342) (lf 1368103) (lf 1368103)) (lf 130305886822541) (lf 3260681) (lf 9150449850652492824628))) (node (node (node (lf 2483200005) (lf 128655343566906) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 134704670638128) (lf 7449600047) (lf 7449600047)) (lf 15101305045) (lf 3482023)) (node (node (lf 14295474325) (lf 136353669906516) (lf 14295474325) (lf 14295474325)) (node (lf 1126004372998078634) (lf 7010438369321756573716) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8120999977) (lf 864776897073512476)) (node (node (lf 1564827) (lf 1130494775062216712) (lf 1564827) (lf 1564827)) (lf 98531217821735768159698950) (lf 1859763) (lf 98967589650476)) (node (node (lf 26940786663461) (lf 1130493676758532122) (lf 26940786663461) (lf 26940786663461)) (lf 7583965261) (lf 3293463) (lf 9150593965840568942644))) (node (node (node (lf 1122313) (lf 12885639232) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 1103496271069052996) (lf 12282388643) (lf 12282388643)) (lf 53332287299617) (lf 864785690750451719)) (node (node (lf 1499287) (lf 819290) (lf 1499287) (lf 1499287)) (node (lf 11732417495893935570990) (lf 8191210137324945391642) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 9224435015574619766954) (lf 1008892085149630492)) (node (node (lf 15100813469) (lf 1103512759717183496) (lf 15100813469) (lf 15100813469)) (lf 5436383241) (lf 16577781943) (lf 1053936877918961708)) (node (node (lf 3288670217) (lf 1130511269347491872) (lf 3288670217) (lf 3288670217)) (lf 12544308436063486623812) (lf 3195179) (lf 7527136373262611120182))) (node (node (node (lf 112711552966797) (lf 9150539935839179931724) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 1130525565817438282) (lf 34638307680295) (lf 34638307680295)) (lf 15772475619) (lf 6641602571436743295004)) (node (node (lf 118757994446996) (lf 1080990361923141732) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362477601) (lf 7969849217236121141290) (lf 4362477601) (lf 4362477601)) (lf 16040935654) (lf 9150395800859894513704)) (node (node (lf 29140078370853) (lf 1130517865075179532) (lf 29140078370853) (lf 29140078370853)) (lf 128656552321218) (lf 2056413) (lf 8855256909476329340980)) (node (node (lf 102815948431523) (lf 1103503965503078436) (lf 102815948431523) (lf 102815948431523)) (lf 135804250415303) (lf 3375425) (lf 117659958689846)))) (node (node (node (node (lf 1335429) (lf 9150539925943575281722) (lf 1335429) (lf 1335429)) (node (lf 129753983303844) (lf 1130517867088445482) (lf 129753983303844) (lf 129753983303844)) (lf 15101272279) (lf 3408225)) (node (node (lf 10134659219) (lf 1117009263874228308) (lf 10134659219) (lf 10134659219)) (node (lf 8120606761) (lf 7674701293364533772296) (lf 8120606761) (lf 8120606761)) (lf 9076870067985174806694) (lf 819740900799725596)) (node (node (lf 86322065875085) (lf 138003608412254) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704884293) (lf 7969903274725300846660) (lf 5704884293) (lf 5704884293)) (lf 2056437) (lf 1080956277062664232)) (node (node (lf 88859811120685952419553286) (lf 137998776008726) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8707854109071898083468) (lf 3244301) (lf 954862083760619572))) (node (node (node (lf 13221568645) (lf 918839883811356736) (lf 13221568645) (lf 13221568645)) (node (lf 91882494582086001678942224) (lf 138004682096688) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832803997) (lf 3449251)) (node (node (lf 99516339626117) (lf 14362116182) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124085) (lf 7231979442191768993812) (lf 4094124085) (lf 4094124085)) (lf 925737) (lf 105563585773596)) (node (node (lf 1827007) (lf 1103486371437723656) (lf 1827007) (lf 1827007)) (lf 15436792007) (lf 991349) (lf 837764094731173932)) (node (node (lf 26940786663433) (lf 1130507970409906202) (lf 26940786663433) (lf 26940786663433)) (lf 15034097868) (lf 3391773) (lf 126455917625396))) (node (node (node (lf 11275411588) (lf 1035933474257403968) (lf 11275411588) (lf 11275411588)) (node (lf 4094074901) (lf 1103503967650562116) (lf 4094074901) (lf 4094074901)) (lf 123710025179345) (lf 12214255627)) (node (node (lf 10805764245) (lf 15704342618) (lf 10805764245) (lf 10805764245)) (node (lf 106115691405495) (lf 7969849211738563002400) (lf 106115691405495) (lf 106115691405495)) (lf 16175177933) (lf 9150620974244193681436)) (node (node (lf 2885984291) (lf 1130488178260787212) (lf 2885984291) (lf 2885984291)) (lf 729169) (lf 991321) (lf 123156845821996)) (node (node (lf 11342758052) (lf 1103500666699710496) (lf 11342758052) (lf 11342758052)) (lf 9003002018649834406084) (lf 3178801) (lf 8633941017687197483062))) (node (node (node (lf 918828892453707908) (lf 123158993305676) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65425170161687) (lf 1130534362313244752) (lf 65425170161687) (lf 65425170161687)) (lf 15772442787) (lf 774704904525938716)) (node (node (lf 1269787) (lf 15704342628) (lf 1269787) (lf 1269787)) (node (lf 12953567392) (lf 972885277557686320) (lf 12953567392) (lf 12953567392)) (lf 62129856716849) (lf 9150404808059149271080)) (node (node (lf 95119098552483) (lf 1130534357749841932) (lf 95119098552483) (lf 95119098552483)) (lf 44535388872717) (lf 137455329968348) (lf 837768492777685044)) (node (node (lf 102266125508770) (lf 137999849750566) (lf 102266125508770) (lf 102266125508770)) (lf 9076770979996205891734) (lf 3227975) (lf 1035927976699265078)))) (node (node (node (node (lf 1597603) (lf 1116994970223067194) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 138001460478000) (lf 3288719399) (lf 3288719399)) (lf 16711950553) (lf 3457381)) (node (node (lf 1220629) (lf 1080980466318475348) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 7674728314962298044424) (lf 1531963) (lf 1531963)) (lf 8121098343) (lf 837755298638151708)) (node (node (lf 990879889489084556) (lf 1130484879457419272) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289283) (lf 7969930297422576746566) (lf 117111747289283) (lf 117111747289283)) (lf 2056439) (lf 8855491090059883266088)) (node (node (lf 127005875314855) (lf 1130511268676403222) (lf 127005875314855) (lf 127005875314855)) (lf 5302214727) (lf 3244303) (lf 963869283015376948))) (node (node (node (lf 11074183301) (lf 8486457142587358347328) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1130517868430622782) (lf 3691421747) (lf 3691421747)) (lf 53332690034775) (lf 3391869)) (node (node (lf 7822230220957683957892) (lf 128657222615126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575917) (lf 7969741119849947774998) (lf 4362575917) (lf 4362575917)) (lf 61030076604459) (lf 116558702215196)) (node (node (lf 1297071879269613584) (lf 1103490769484300296) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 581701) (lf 2040053) (lf 8486367059599694495788)) (node (node (lf 2751782921) (lf 1130525562596212762) (lf 2751782921) (lf 2751782921)) (lf 5839167571) (lf 3211553) (lf 131953475846196))) (node (node (node (lf 614411) (lf 8634112159970596012096) (lf 614411) (lf 614411)) (node (lf 134152566751380) (lf 1130514570432561222) (lf 134152566751380) (lf 134152566751380)) (lf 1013431976714764496) (lf 1053944574500093959)) (node (node (lf 14563942551) (lf 15033204832) (lf 14563942551) (lf 14563942551)) (node (lf 105565935583414) (lf 972868784883105830) (lf 105565935583414) (lf 105565935583414)) (lf 1957999) (lf 9150666010240467468316)) (node (node (lf 12013838499) (lf 1130496974353940492) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 2056315) (lf 8855491092258906521644)) (node (node (lf 1400875) (lf 1130496975964553252) (lf 1400875) (lf 1400875)) (lf 9003002018649834291348) (lf 3424565) (lf 9150503894947532996662))) (node (node (node (lf 2214731789) (lf 13691027532) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220161174) (lf 1130534363252768862) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 61029808365607) (lf 94568469331996)) (node (node (lf 10404369013426366930954) (lf 9150639029324633423974) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5033730115) (lf 7453367415764194721854) (lf 5033730115) (lf 5033730115)) (lf 132507124990160) (lf 7896071247040891846696)) (node (node (lf 95119098552453) (lf 1130494775867523092) (lf 95119098552453) (lf 95119098552453)) (lf 114912724082829) (lf 3285391) (lf 7527136372163099492404)) (node (node (lf 128655344099490) (lf 1130512369261789222) (lf 128655344099490) (lf 128655344099490)) (lf 53332287348821) (lf 3391829) (lf 128655075131446)))) (node (node (node (node (lf 1409359877) (lf 1116994970223149114) (lf 1409359877) (lf 1409359877)) (node (lf 4228243499) (lf 138001997414448) (lf 4228243499) (lf 4228243499)) (lf 50033349713947) (lf 3441003)) (node (node (lf 14295408787) (lf 9150639019429028773972) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 7010483400919983849484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8121098341) (lf 7822284264148849655836)) (node (node (lf 1319063) (lf 1103469878763061256) (lf 1319063) (lf 1319063)) (lf 116561454579844) (lf 2056419) (lf 136350717116456)) (node (node (lf 1035927981128999074) (lf 1103500666028621846) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 7449731143) (lf 3162391) (lf 1053941275965472820))) (node (node (node (lf 73735) (lf 963875880085143616) (lf 73735) (lf 73735)) (node (lf 12550840499) (lf 1130525565012131902) (lf 12550840499) (lf 12550840499)) (lf 15101321431) (lf 3506557)) (node (node (lf 1252047979033059346) (lf 123152013983834) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4094009373) (lf 7969876227838769135638) (lf 4094009373) (lf 4094009373)) (lf 131407546245323) (lf 117658213859356)) (node (node (lf 15100813469) (lf 1103496267042521096) (lf 15100813469) (lf 15100813469)) (lf 729159) (lf 16712130791) (lf 954857685714108460)) (node (node (lf 2751766537) (lf 1130496975696117792) (lf 2751766537) (lf 2751766537)) (lf 14295916739) (lf 3211559) (lf 837769592289312822))) (node (node (node (lf 81000833945388945089052676) (lf 9150666030031676768320) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228309031) (lf 1103503967784779846) (lf 4228309031) (lf 4228309031)) (lf 1013430876934635680) (lf 1008923970718318603)) (node (node (lf 14563844233) (lf 128657893703776) (lf 14563844233) (lf 14563844233)) (node (lf 4362592305) (lf 7305793449980110340134) (lf 4362592305) (lf 4362592305)) (lf 61030076833871) (lf 9150359772062875484200)) (node (node (lf 12013887651) (lf 1130511268005314572) (lf 12013887651) (lf 12013887651)) (lf 99739700883462732043010058) (lf 2056427) (lf 7084369478396991160372)) (node (node (lf 58827831894059) (lf 1130512369127571492) (lf 58827831894059) (lf 58827831894059)) (lf 52232641372183) (lf 3506491) (lf 8486457137089800208438))) (node (node (node (lf 5435957257) (lf 128656551526476) (lf 5435957257) (lf 5435957257)) (node (lf 4362526773) (lf 747672308155727880) (lf 4362526773) (lf 4362526773)) (lf 135805726941383) (lf 7896017197248293535772)) (node (node (lf 1286173) (lf 9150666053121420951658) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 7674737351848366751806) (lf 14161584323) (lf 14161584323)) (lf 958547) (lf 9150539916047970631720)) (node (node (lf 774711505958748292) (lf 1103489670777962516) (lf 774711505958748292) (lf 774711505958748292)) (lf 130306155323589) (lf 3383707) (lf 8265006135112823734324)) (node (node (lf 24741897609229) (lf 1130525563401519142) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3359067) (lf 864793389076840506))))) (node (node (node (node (node (lf 286739) (lf 112162668904506) (lf 286739) (lf 286739)) (node (lf 130303739125925) (lf 1130511270018580522) (lf 130303739125925) (lf 130303739125925)) (lf 8120967257) (lf 3277151)) (node (node (lf 1543675923) (lf 8634040113371674230868) (lf 1543675923) (lf 1543675923)) (node (lf 8120623145) (lf 999873890375565320) (lf 8120623145) (lf 8120623145)) (lf 1071983720075411622) (lf 9150395794262824747036)) (node (node (lf 10478020867438799962132) (lf 137999850315814) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 8191327250706466537534) (lf 14161633475) (lf 14161633475)) (lf 679987) (lf 9150593959243499175976)) (node (node (lf 88858040197222780681601030) (lf 1130493676490096662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854109071898132676) (lf 3293449) (lf 105565196386356))) (node (node (node (lf 9463472261) (lf 9150666026733141884986) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 118755510911024) (lf 35737416622121) (lf 35737416622121)) (lf 15101305037) (lf 3359091)) (node (node (lf 12147925125) (lf 117654455795798) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998078618) (lf 7010456383720266088468) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 827433) (lf 8486367050803601473564)) (node (node (lf 1826971) (lf 1130496974085505032) (lf 1826971) (lf 1826971)) (lf 127008023044291) (lf 1728691) (lf 7084369473998944649260)) (node (node (lf 2751782949) (lf 1130494776270176282) (lf 2751782949) (lf 2751782949)) (lf 7584096337) (lf 3195163) (lf 1053941275965554740))) (node (node (node (lf 2751537157) (lf 1008911876358930496) (lf 2751537157) (lf 2751537157)) (node (lf 12282388627) (lf 1130517868833275972) (lf 12282388627) (lf 12282388627)) (lf 1585320401457315920) (lf 94564040146951)) (node (node (lf 1761431) (lf 1117019159478976602) (lf 1761431) (lf 1761431)) (node (lf 1432179870104240174) (lf 7969876230037792391194) (lf 1432179870104240174) (lf 1432179870104240174)) (lf 16175177963) (lf 123155772080156)) (node (node (lf 15101075617) (lf 1130534357481406472) (lf 15101075617) (lf 15101075617)) (lf 729157) (lf 16577650871) (lf 1116987273641672748)) (node (node (lf 335881) (lf 1130512368859136032) (lf 335881) (lf 335881)) (lf 12544308436063486623764) (lf 3244331) (lf 7896071254737473241142))) (node (node (node (lf 94568470126724) (lf 9150548943038434689100) (lf 94568470126724) (lf 94568470126724)) (node (lf 34638307680279) (lf 1130534361910591562) (lf 34638307680279) (lf 34638307680279)) (lf 15504007363) (lf 6862963500321660567580)) (node (node (lf 118757323341960) (lf 1117019159478976612) (lf 118757323341960) (lf 118757323341960)) (node (lf 11806208975238779502624) (lf 882809985133166640) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1974385) (lf 98967321215016)) (node (node (lf 55528357437477) (lf 1103500665357533196) (lf 55528357437477) (lf 55528357437477)) (lf 15705137346) (lf 2007277) (lf 9150404814656219037748)) (node (node (lf 129204227498147) (lf 1130525563267301412) (lf 129204227498147) (lf 129204227498147)) (lf 9076798002144061571270) (lf 3506497) (lf 1116992771199811638)))) (node (node (node (node (lf 1597573) (lf 116560715481146) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 1130522265135022122) (lf 129753983303820) (lf 129753983303820)) (lf 16711885015) (lf 3490145)) (node (node (lf 10403094675) (lf 9150593983432754987092) (lf 10403094675) (lf 10403094675)) (node (lf 8120705065) (lf 7969849198544423469064) (lf 8120705065) (lf 8120705065)) (lf 7584145509) (lf 100066027552796)) (node (node (lf 88521223348365) (lf 1103458883646619656) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778626117) (lf 7969930296323065118788) (lf 6778626117) (lf 6778626117)) (lf 2007267) (lf 1116985074618499112)) (node (node (lf 88859811120685952352403462) (lf 855766400827375638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436465227) (lf 3260685) (lf 8634031088580233429044))) (node (node (node (lf 10000375941) (lf 9150503900445091135552) (lf 10000375941) (lf 10000375941)) (node (lf 91882494649641645491191824) (lf 1130511271360757822) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14832738461) (lf 3187075)) (node (node (lf 117108525670533) (lf 9150621006130030886998) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124077) (lf 8191210134026410508308) (lf 4094124077) (lf 4094124077)) (lf 991273) (lf 9150503880653881835548)) (node (node (lf 999903581619568790) (lf 1130507969201946632) (lf 999903581619568790) (lf 999903581619568790)) (lf 126458200121538) (lf 958565) (lf 102266124582956)) (node (node (lf 3288670247) (lf 1130512368456482842) (lf 3288670247) (lf 3288670247)) (lf 16107839692) (lf 3440925) (lf 9150639001836842729524))) (node (node (node (lf 106507) (lf 1053947873035321408) (lf 106507) (lf 106507)) (node (lf 3557072917) (lf 1130525565414785092) (lf 3557072917) (lf 3557072917)) (lf 123710025113761) (lf 864793387331960839)) (node (node (lf 10134659209) (lf 16107044954) (lf 10134659209) (lf 10134659209)) (node (lf 12953575611) (lf 7305793446681575456800) (lf 12953575611) (lf 12953575611)) (lf 16175177901) (lf 126454307012636)) (node (node (lf 2886000675) (lf 1130491476795719692) (lf 2886000675) (lf 2886000675)) (lf 5973352457) (lf 16712122612) (lf 1116987273641754668)) (node (node (lf 92919873962120) (lf 1130525562998865952) (lf 92919873962120) (lf 92919873962120)) (lf 9003002018649834406036) (lf 3211569) (lf 8855301946572114755638))) (node (node (node (lf 139271) (lf 1035940071327170636) (lf 139271) (lf 139271)) (node (lf 105015642742935) (lf 1103503968992739416) (lf 105015642742935) (lf 105015642742935)) (lf 6778560549) (lf 8486276978811053899804)) (node (node (lf 50031738724379) (lf 1117024657037197412) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567392) (lf 972891874627551280) (lf 12953567392) (lf 12953567392)) (lf 7583965233) (lf 100066832859176)) (node (node (lf 99517145063587) (lf 1130488178797658132) (lf 99517145063587) (lf 99517145063587)) (lf 114912724082885) (lf 3187075) (lf 837768493448773684)) (node (node (lf 128654404575394) (lf 1130507971215212582) (lf 128654404575394) (lf 128654404575394)) (lf 9076798002144061472918) (lf 3260743) (lf 1116992771199893558)))) (node (node (node (node (lf 106663500726404) (lf 12482986042) (lf 106663500726404) (lf 106663500726404)) (node (lf 4228259887) (lf 134703328297008) (lf 4228259887) (lf 4228259887)) (lf 1117015867454570708) (lf 3506533)) (node (node (lf 46732801187861) (lf 1117009263874310228) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 7674737322161552801800) (lf 34638710399003) (lf 34638710399003)) (lf 925799) (lf 8633913981795782049820)) (node (node (lf 990878240020267148) (lf 1103464381204840456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 8191327255104513048646) (lf 117111747289221) (lf 117111747289221)) (lf 2023651) (lf 128654135607336)) (node (node (lf 127005875298467) (lf 1103490770423824406) (lf 127005875298467) (lf 127005875298467)) (lf 6375989323) (lf 3260687) (lf 8634040095779488186420))) (node (node (node (lf 13221666949) (lf 8634031095177303195712) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 972881980969123902) (lf 3959857203) (lf 3959857203)) (lf 53332690001999) (lf 3416479)) (node (node (lf 1237015) (lf 9150666042126304673878) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 7305766419586253045782) (lf 4362575901) (lf 4362575901)) (lf 13355992209000575549514) (lf 963856088875843612)) (node (node (lf 1297089471455658000) (lf 1130512367248523272) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 4765294601) (lf 2007253) (lf 9150449846254446313516)) (node (node (lf 3288670245) (lf 1130534358689366042) (lf 3288670245) (lf 3288670245)) (lf 6107603027) (lf 3244321) (lf 136351522422836))) (node (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 1103496271203270726) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1013431976714764448) (lf 1053947873035026439)) (node (node (lf 14563860617) (lf 9150621011627589025888) (lf 14563860617) (lf 14563860617)) (node (lf 1581121) (lf 7305766428382346068006) (lf 1581121) (lf 1581121)) (lf 62129856929895) (lf 131951865233436)) (node (node (lf 15235063971) (lf 137998104920076) (lf 15235063971) (lf 15235063971)) (lf 58829979623499) (lf 1007723) (lf 128654404042796)) (node (node (lf 32438747504683) (lf 137999715532836) (lf 32438747504683) (lf 32438747504683)) (lf 1761367) (lf 3522869) (lf 112162400469046))) (node (node (node (lf 3288473613) (lf 8855473095452583051340) (lf 3288473613) (lf 3288473613)) (node (lf 1107986125593821334) (lf 7010438362724686807048) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 65428391780391) (lf 6715425576528734748700)) (node (node (lf 10404369013426299748362) (lf 128658296356966) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 5033746499) (lf 7674728344649111994430) (lf 5033746499) (lf 5033746499)) (lf 16175186128) (lf 9150449844055423057960)) (node (node (lf 99517145063557) (lf 1130496974890811412) (lf 99517145063557) (lf 99517145063557)) (lf 112713566560397) (lf 3293443) (lf 7822284277342989189172)) (node (node (lf 1417261) (lf 1130514568285077542) (lf 1417261) (lf 1417261)) (lf 5973401685) (lf 3424597) (lf 9150666024534118629430)))) (node (node (node (node (lf 2483101701) (lf 12483067962) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 138002265882672) (lf 7449468971) (lf 7449468971)) (lf 12765696389844703002698) (lf 3457387)) (node (node (lf 99516339626131) (lf 128657088397396) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 7231979437793722482700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 925797) (lf 7896071240443822080028)) (node (node (lf 1564833) (lf 1130491476527284232) (lf 1564833) (lf 1564833)) (lf 954875284410613892) (lf 2056403) (lf 7084360466799689891884)) (node (node (lf 126456052383911) (lf 1130525562327777302) (lf 126456052383911) (lf 126456052383911)) (lf 7449862223) (lf 3211543) (lf 12080332852))) (node (node (node (lf 188423) (lf 9150548936441364922432) (lf 188423) (lf 188423)) (node (lf 12148170915) (lf 1130534361105285182) (lf 12148170915) (lf 12148170915)) (lf 15034212566) (lf 3539325)) (node (node (lf 1252047979033059334) (lf 15033172058) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1564735) (lf 7674737329858134196246) (lf 1564735) (lf 1564735)) (lf 131407411765419) (lf 85768618590236)) (node (node (lf 1581217) (lf 1103500665089097736) (lf 1581217) (lf 1581217)) (lf 5973270537) (lf 16712130775) (lf 9150539918246993887276)) (node (node (lf 2751766537) (lf 137999447097376) (lf 2751766537) (lf 2751766537)) (lf 14295916691) (lf 3227943) (lf 8633913996089433210934))) (node (node (node (lf 81000834017446539126980612) (lf 131954281152576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309015) (lf 1130525565549002822) (lf 4228309015) (lf 4228309015)) (lf 6913040483) (lf 6715371533333206204444)) (node (node (lf 14563942537) (lf 9150666047623862812768) (lf 14563942537) (lf 14563942537)) (node (lf 4362592289) (lf 7969876236634862157862) (lf 4362592289) (lf 4362592289)) (lf 132507192090855) (lf 94569274638376)) (node (node (lf 15235113123) (lf 1103490769752735756) (lf 15235113123) (lf 15235113123)) (lf 129206375243971) (lf 2056379) (lf 7527091336166825705524)) (node (node (lf 90067113590792198824411146) (lf 1130514568150859812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 103367511432038939215151126) (lf 3522875) (lf 9150539923744552026166))) (node (node (node (lf 3288604689) (lf 9150666036628746534988) (lf 3288604689) (lf 3288604689)) (node (lf 3691421737) (lf 7305658325498614562824) (lf 3691421737) (lf 3691421737)) (lf 131407143297191) (lf 810733700873879580)) (node (node (lf 18143888236565) (lf 131957099724906) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 7969885257028256448574) (lf 15235326147) (lf 15235326147)) (lf 1007715) (lf 116559507521576)) (node (node (lf 810740302977712260) (lf 1103500665894404116) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912724033677) (lf 3178761) (lf 864790091213045812)) (node (node (lf 26941055082509) (lf 1130534359494672422) (lf 26941055082509) (lf 26941055082509)) (lf 8120901719) (lf 3391835) (lf 8633941019886220738618))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954865382295502906) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 1130512369530224682) (lf 130303739076749) (lf 130303739076749)) (lf 136903762043093) (lf 3318163)) (node (node (lf 1812111379) (lf 9150548947436481200212) (lf 1812111379) (lf 1812111379)) (node (lf 4362510377) (lf 7231979435594699227144) (lf 4362510377) (lf 4362510377)) (lf 1108012517094375590) (lf 98966515908636)) (node (node (lf 10478020867438799912972) (lf 16845283376) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8338874188302428700867) (lf 7674737355146901635140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 111830139851395718072385586) (lf 123156577386536)) (node (node (lf 88859811084653856798556166) (lf 1130494776001740822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854109071898132620) (lf 3178765) (lf 9150503893848021368884))) (node (node (node (lf 10000343173) (lf 131953878499386) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446957) (lf 134705073340464) (lf 62126769446957) (lf 62126769446957)) (lf 15101304989) (lf 3424627)) (node (node (lf 14295408773) (lf 1117010363385856086) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 720657307461222420) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 991345) (lf 8633941003393546321948)) (node (node (lf 1564823) (lf 134699301601288) (lf 1564823) (lf 1564823)) (lf 14362927298) (lf 9224480056518695862450) (lf 9150404810258172526636)) (node (node (lf 22542605918217) (lf 1130496975293464602) (lf 22542605918217) (lf 22542605918217)) (lf 132506252353741) (lf 3244315) (lf 1116991671688265780))) (node (node (node (lf 9740061023700435124228) (lf 8634085138372831739968) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550824099) (lf 1103500669115629636) (lf 12550824099) (lf 12550824099)) (lf 1585320401457315872) (lf 12080021515)) (node (node (lf 14429905047) (lf 15435874394) (lf 14429905047) (lf 14429905047)) (node (lf 1432179870104207406) (lf 972865486348222496) (lf 1432179870104207406) (lf 1432179870104207406)) (lf 15906726093) (lf 1116978477548732444)) (node (node (lf 1335331) (lf 1130484879725854732) (lf 1335331) (lf 1335331)) (lf 5973254153) (lf 1117028512710705334) (lf 11543461932)) (node (node (lf 92919941079177) (lf 1130514567882424352) (lf 92919941079177) (lf 92919941079177)) (lf 12544308434414017740820) (lf 3457325) (lf 864791190053584950))) (node (node (node (lf 112160656171140) (lf 1117004865827717196) (lf 112160656171140) (lf 112160656171140)) (node (lf 34638307581975) (lf 1130525566220091472) (lf 34638307581975) (lf 34638307581975)) (lf 15504007331) (lf 7084324429206577840156)) (node (node (lf 118757994446984) (lf 15435874404) (lf 118757994446984) (lf 118757994446984)) (node (lf 12953567392) (lf 972881979022753840) (lf 12953567392) (lf 12953567392)) (lf 7584211025) (lf 6863008542915004121128)) (node (node (lf 55528894308389) (lf 1103503963892465676) (lf 55528894308389) (lf 55528894308389)) (lf 1679437) (lf 2007261) (lf 100067638165556)) (node (node (lf 129205167038635) (lf 1130534359360454692) (lf 129205167038635) (lf 129205167038635)) (lf 8191327264458147414166) (lf 3547567) (lf 12214550582)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (node (lf 129753983254668) (lf 1130525563669954602) (lf 129753983254668) (lf 129753983254668)) (lf 15101272277) (lf 3514795)) (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271735988264) (lf 8191210127429340741640) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 8121016421) (lf 7084387479601361141788)) (node (node (lf 720662262378037388) (lf 1130480481410842632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6778691653) (lf 8191291225207982391364) (lf 6778691653) (lf 6778691653)) (lf 2007251) (lf 11275108392)) (node (node (lf 100616656707747) (lf 1130507970141470742) (lf 100616656707747) (lf 100616656707747)) (lf 5436465223) (lf 3162383) (lf 9150539922645040398388))) (node (node (node (lf 11074117765) (lf 8265096213702441074752) (lf 11074117765) (lf 11074117765)) (node (lf 91882494649641645491159056) (lf 1130512370872401982) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1008927826794610844) (lf 3219847)) (node (node (lf 117110136348821) (lf 126458199326806) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124061) (lf 7010483406417541988374) (lf 4094124061) (lf 4094124061)) (lf 61030076801099) (lf 112160655638556)) (node (node (lf 1318945) (lf 1103489669972656136) (lf 1318945) (lf 1318945)) (lf 5436399685) (lf 958549) (lf 864785692495446060)) (node (node (lf 2751782921) (lf 1130514567479771162) (lf 2751782921) (lf 2751782921)) (lf 16107962577) (lf 3490077) (lf 128654940913716))) (node (node (node (lf 221195) (lf 1116998268758032448) (lf 221195) (lf 221195)) (node (lf 93091568025196665124454420) (lf 1103512763743715396) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 123709890961617) (lf 918836583665713159)) (node (node (lf 14563860629) (lf 16643981402) (lf 14563860629) (lf 14563860629)) (node (lf 12953575607) (lf 8191210142822503530532) (lf 12953575607) (lf 12953575607)) (lf 15906480301) (lf 9150638988642703196188)) (node (node (lf 11208532131) (lf 1130493675819008012) (lf 11208532131) (lf 11208532131)) (lf 663561) (lf 136905708437720) (lf 11543543852)) (node (node (lf 11342758024) (lf 1130534359092019232) (lf 11342758024) (lf 11342758024)) (lf 9002984002601856041108) (lf 3244337) (lf 9150449851752004452406))) (node (node (node (lf 9961593105863934033926) (lf 1080976068271964236) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 855784546461073558) (lf 1130525566756962392) (lf 855784546461073558) (lf 855784546461073558)) (lf 13134604253569890156580) (lf 8633850931400998748188)) (node (node (lf 10404224881745549475850) (lf 16107044964) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1581216) (lf 1071975465952673840) (lf 1581216) (lf 1581216)) (lf 132507124990160) (lf 8264979106917989695528)) (node (node (lf 99517413499043) (lf 1130491477332590612) (lf 99517413499043) (lf 99517413499043)) (lf 121510062301387) (lf 3219847) (lf 8633913994989921583156)) (node (node (lf 128655344107691) (lf 1103489671985922086) (lf 128655344107691) (lf 128655344107691)) (lf 9076798001593970114710) (lf 3260747) (lf 12214632502)))) (node (node (node (node (lf 1089541) (lf 123157785346106) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 138001863180336) (lf 7449485359) (lf 7449485359)) (lf 52232909905947) (lf 3539301)) (node (node (lf 10182836931262867980292) (lf 14227898452) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 7010429357724455305228) (lf 34638576050203) (lf 34638576050203)) (lf 991335) (lf 9150422815860589019164)) (node (node (lf 990879889489035404) (lf 1130485978969063432) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 116561924366530) (lf 8191327260602071187536) (lf 116561924366530) (lf 116561924366530)) (lf 2023635) (lf 9150666016837537234984)) (node (node (lf 100066833784994) (lf 1130512368188047382) (lf 100066833784994) (lf 100066833784994)) (lf 7449731147) (lf 3293455) (lf 9150548929844295155764))) (node (node (node (lf 13221798021) (lf 9150539929242110165056) (lf 13221798021) (lf 13221798021)) (node (lf 3959873587) (lf 972881981371777086) (lf 3959873587) (lf 3959873587)) (lf 52232909938767) (lf 3441021)) (node (node (lf 1252030384766599174) (lf 131955757547606) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094074925) (lf 7969849206241004863510) (lf 4094074925) (lf 4094074925)) (lf 13355992209000575352874) (lf 8634040082585348653084)) (node (node (lf 1297089473536073744) (lf 1103492968507588616) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 663623) (lf 2007221) (lf 105564659515436)) (node (node (lf 26940786647049) (lf 1130493677161185312) (lf 26940786647049) (lf 26940786647049)) (lf 6107619411) (lf 3277089) (lf 7084387493895012302902))) (node (node (node (lf 42334217805837) (lf 9150639008433912496192) (lf 42334217805837) (lf 42334217805837)) (node (lf 134152566636692) (lf 1130517868967493702) (lf 134152566636692) (lf 134152566636692)) (lf 1013431976714698912) (lf 1080969471201902599)) (node (node (lf 10805747849) (lf 126458870415456) (lf 10805747849) (lf 10805747849)) (node (lf 35738356260913) (lf 7969849215037097885734) (lf 35738356260913) (lf 35738356260913)) (lf 62129856929871) (lf 136349911810076)) (node (node (lf 11476983971) (lf 855760903269236748) (lf 11476983971) (lf 11476983971)) (lf 58829979639883) (lf 1007707) (lf 9150666019036560490540)) (node (node (lf 58827026571307) (lf 1130507971080994852) (lf 58827026571307) (lf 58827026571307)) (lf 52232775720983) (lf 3227961) (lf 8265096208204882935862))) (node (node (node (lf 2214731785) (lf 9150621000632472748108) (lf 2214731785) (lf 2214731785)) (node (lf 1107989974220062870) (lf 7305586267904576503816) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 61029808136231) (lf 7084360458003596869660)) (node (node (lf 12550643867) (lf 9150666050922397696102) (lf 12550643867) (lf 12550643867)) (node (lf 13356277955) (lf 7969876249829001691198) (lf 13356277955) (lf 13356277955)) (lf 16175169744) (lf 105564391079976)) (node (node (lf 99517413499013) (lf 137998641790996) (lf 99517413499013) (lf 99517413499013)) (lf 121509793849485) (lf 3318163) (lf 7896071253637961613364)) (node (node (lf 26941055131685) (lf 1130517866820010022) (lf 26941055131685) (lf 26941055131685)) (lf 66526426882133) (lf 3490133) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 126456320278586) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 134704133701680) (lf 4228243495) (lf 4228243495)) (lf 12765696389844703002650) (lf 3506539)) (node (node (lf 117110136283283) (lf 9150666041026793046100) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 8191210129628363997196) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 7584129065) (lf 864776896402423836)) (node (node (lf 1826977) (lf 1103472077786349576) (lf 1826977) (lf 1826977)) (lf 116561924366468) (lf 2056371) (lf 810742496966901804)) (node (node (lf 126456052375714) (lf 1130534358420930582) (lf 126456052375714) (lf 126456052375714)) (lf 1712209) (lf 3227927) (lf 1008905279289163828))) (node (node (node (lf 319495) (lf 1008911876090445888) (lf 319495) (lf 319495)) (node (lf 12148170899) (lf 1103490773510832196) (lf 12148170899) (lf 12148170899)) (lf 1843297) (lf 3383707)) (node (node (lf 10256777044238822162438) (lf 128649974808666) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356244535) (lf 7010483408616565243930) (lf 35738356244535) (lf 35738356244535)) (lf 9224444023324234498250) (lf 1053928081825939484)) (node (node (lf 1843361) (lf 1103503963624030216) (lf 1843361) (lf 1843361)) (lf 581641) (lf 16712130743) (lf 963864884297777196)) (node (node (lf 3288670217) (lf 1130507970812559392) (lf 3288670217) (lf 3288670217)) (lf 14430134467) (lf 3260711) (lf 9150422830154240180278))) (node (node (node (lf 112710479093893) (lf 136352327729216) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691307031) (lf 1130534361642156102) (lf 3691307031) (lf 3691307031)) (lf 7181475939) (lf 8264898035527627112476)) (node (node (lf 87970997764232) (lf 131956428636256) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738356162593) (lf 7674737338654227218470) (lf 35738356162593) (lf 35738356162593)) (lf 131957436268774) (lf 6715425583125804515368)) (node (node (lf 8338730055520019054755) (lf 1130512367516958732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13691871426) (lf 208915397509180) (lf 7896026217641687826484)) (node (node (lf 90068884478223274941366282) (lf 1103496268921569316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 119311441748167) (lf 3244351) (lf 116560447045686))) (node (node (node (lf 5436088337) (lf 136353133035596) (lf 5436088337) (lf 5436088337)) (node (lf 8120623157) (lf 7674593206973476683784) (lf 8120623157) (lf 8120623157)) (lf 135805189808295) (lf 8264952078723155656732)) (node (node (lf 18143888236557) (lf 136355146301546) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 8191246185913173721150) (lf 13624729795) (lf 13624729795)) (lf 1007699) (lf 8265105207707556298792)) (node (node (lf 810742502000967812) (lf 1130534358286712852) (lf 810742502000967812) (lf 810742502000967812)) (lf 121510062301325) (lf 3211529) (lf 8633941016587685855284)) (node (node (lf 11068316686594672508964) (lf 138000118186026) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 6510288981) (lf 3440987) (lf 9150449853951027707962))))))
set_option maxRecDepth 524288 in
private def p19312 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26ca2b7c03d0ab602dc05e800501120f6c2b78971935a21d44d74949929a25244b4894b00fa00f41ce89708adb00f403c81bf00de163c2c9856d0ae215f42cf8b7b808e000405b422d845a01ba50bc029009517362c4862f0b991d0e0ea806d12aa04743a14971811225c23a1c21d00a2157417789bd05a601cc136812b0246262c51489a90e270e7407f8b7a80db01b42d481d50ac2157409581270246047417782d304b21c4c0e384f1142e260c3a1898a942f285c1ce82ef037600f45d089bd135227fc4948089043a01dc4b84ba3968a01ba5d0c1bb042e2e843a1c2e30e852e8601e89a1123a022403c897192e201ba5cfc6290b3d285e1778a2917121d0e274885c8e27285c2d4814f005e06643898742973b01f41718b7697370b8c4e24b8985c62732389c2ef0ac2156c28d851309e2120443a86f705c626ec4e384e909661c4a5a2c59f0c52164a50bc5a9005e06840e0874292e3165445fcb45016d1d0e0dd89bd135227fc4c58a29043a00f4044839d016e167c2b8859300de01dc0258928845b165c11685778aee17420ddc04f00a2269a086c10d16e501b62b085a9041607540958127024604743a18051043a22fc03681a1171a06ea45fc9d5130a268c4db89e500fa0e745bd80fb01fa0194016897080db07542d48743043a014408e8123024e04ac2b0820b0ab601b44de89a9131628a41ce866912520094034806501f62dec03f8a2106e60df450e8a170966106423688be96f700f45c44669807a007403b814b808e01bc334857c80db07542d487430296047409181270256158410581f700da157417782d304b22dea036c55b00da01f4040856f13922e0c4e34b7b843a01442ad8b7b1342260c4e68089007a0e742b7806f138e164c43a8571138a167c1ed80be96f70b8c39b4743823a048c093812b0aba27fc4d38989141e26ec10b804f011200f41ce807d00de164c2b8859f05de2dec169456f843a01442ad839709661d0c0ef85c30ade1644037807d134210644e64b9985de050403241bb836a06ec4944b9782820bba5cac55d17270b4c5c8c11d05dd16a62ae855b170d07562b0855d0ab607542d481a504162e1e0ab81f28bdf11c419141a58b52279c4fe81a5145616a44f389fd029207540fa8123136a013c5c385ef00fa04744e74b8796e204ac53945ef842600fc2ae806f16ee164c16a857105a616f412c81848b5316a40ea81f50aba080c5088a2b00a208440958127023a29cc4cf89cf16e200f403e806f0b2615c42de85ef13fa06a45bb8b7905aa096416945ef8b5207541018a1100a228ac108812b14e62dc4093899f007a04744e7807d00de164c2b8859f0b1e15b42e58123136a02240fa814f0bde08a40d0819716f7096405b45ef823a2dec4e7418183022dda2d4c1d506b715842ae855b041a0bce10781db82a207ca0c0cb710301075608e81db170a284402889cf0256049c0918a73133e26d45b8897f01120754039807700fe25ac4a28a6b004a01a41b3837306fa2994528841905e603c41ad85a90c4217ba0eac03d00a215742ad8b8700de07540eb8822970f022401e8b86971f03340884b8d804a012a5c5c2ef05a52e26044806f170f163c2c885930ada15bc2b885b10b4a167c09a80f1086602e23a0c1850e7f168431085be8c8b02dc023859b0c5a15f20edc7410c8a2e14508855b0a3a144c095812702460474539899f136a02240ed8a6510ea297c1f783db0e7d1d062ad851d0a2604ac093812314e6267c4da841914ca21d452f83ef07b61d025c2c55d0ab607ba5c1c37306c12e0601e80b696ff17045bec06f0aee165a5bdc2e31455060608f8a7282f305e4005818096f305340c24b7784522dd603785cb0cd318b42c745738ab6020411485cb0ada163c037838d071e2dba0edc9b5139e25fc5b8804f0ac615742ad84190e861cac0ed866901e2044c08885a50b5200b4034856f0ae60d9c2c885ef06b601bc179807f14a20df4535497f81f603f407f897f12d62dce016806496e3156c1cc839516df297c43a8a6496db053c0cb4b6b828a0bba5b4c55b09c52d9e2088b5296cb031c13a4b6381422d7629b8b5c8af715ec5b0c6310abd2d7e319844496bb08e41294b5b888e18ce30585798af218cc2af4b5982a600522f1c57b0bc52cfe29a83b9081210ac05183cc8ba7157c59f85d296af14d411d80a904a52d5629e840d16a714cc2a746278c4e141a2fac62b0be92d46299853b0a9917c62f885fb8c7e17ea2fcc63f0bf12d3e31585d2969b14bc1fa83b307852d2e1538b4982a207b21afc2ff06bd21d617f836490df14dc128486d90da21bc246849b10ed21be43e848f10e921b6438886f092621b25a3c5b90c5a172a153c55d054d2d1631085a0968708ec1284b418abe184459fc62b0c6d054e0a981550a4d2cf6212838a9677133c2b545518a66154259cc55b0aba208a1f6c09902de00521f3c3ed0a2e0f9a49cc9390832250259ac2f916692cde17b8328966b0db41af4b33885a15aa598c55706aa2cbe20e855f0bf62cb631f86309657055c0f545c78abe171c31186389653147428784cf164f10942b54b258a4a145c0c98274964711f458f43bd87760ef400a44d989ae13640374b218ab208dc15f82a905312c7e0ab819e963b155c21983b708392c6e41e83f910910e8e1d183a510d1) (ReplayFast.packedGroup 6 0x302410f85848c8b156c2ae8b79030a2e844dd45858076161430385c1030a001400186448b0b00ec2c285a316f5302e1ce8b70981315fc09081230a3e144c0c182790232049401d8b99137e28ec03b80470b06301e3108c030fcd30164e388751389300e2db85a10076157405b80bd010610cc07c80fb02692ffe03782c70b2a18842f04bf78076157405b813301062fda2bfc12317fe099c2bf8c018356284a5ffc0eb172a046409181210076260c4c78077043e0bb45f981ab05be19645fec1210232260c091898f05be04944ce8bfb0aba2ddc0fa8b85131207644004bfb8ab60e541cc899910ea265a2bfc119024600ec1338b99137e01dc023857d0afe18b4317858f0b3616240468bf98426284a5fbc0fb01f102360918119137e01dc0928a3b0076156c0468979010a02e41ed8a2f10ea28c40298bf5872a01ba046c123023226fc03b8125147600ec2ae810b011a256407c804d01f601bc1ca839107322f145184bf39426099c4c54bf184320534028855b0b2a16fc037818d08e2136c2718b7114e52fbe0448051052e099c5cfc0ef17be2e7c2d34bed8bc61ff25f5c55b0aba27540ed89fe97d326d414b8a1097cf05441064bab975601ba5f2c077023226e2043c087010a2694090898697c727fc14b8a12977f2efc0994be1977a162a5efc089016d2f761db8433083d2f5e21988d29763158c2ae8009006600bc07c8119022d2e56429829b0242147c289812304e52e4e01d8077026602dc5cf85b4853726a40e0829a96d3147c28982708283050408848b38012009408b80f890a7214c5d845fd8c6a17f2429c29b0ab6214c14288fe90a7156c465829b0a16147c289855d04fa153c3d7840d0826094c459843d11b60264050843301f226ca38ac59700dd17ce4d58121131d0a6e2ad80970e29077e31a85f2812f156c2ae809717260a6c09088531426263c01e8119137e049451d81df140607cc2d4801313da0d941098a3100a60e545ce41df80fa156c028821116d228f427084e309ca11c411581df073227b423e8a2e96d30e74108805117392ce60f98a0290a7048459c88530a3e144c1394b398a3e144c4a5c2730bc70b542f18b3890a70ba4426c55b0aba252a14dcb93109a0a6c4d2484d96d2064c4d489ab0a16144c2ad82e90a9a0b6c4268bdf10a52da64d489ab0ab6157417482db1297178c3fe429b9726060c17489a9172626ac2ad855d05362e4c4d5851f0a2609c42f14903807e156c2ae8b79030a2e844d34743832609c2318c55b0ea9178e2ad8bb1057e21622ecc5e30bb1025e04b8b3885370b6c3fe4097812e048c14d429d8e860bbc5b4429b8536176431f8631055a240c5eb4097812e252c14e89aa812f252c5ca8be117ba025a5f0c1230242097c4c7459994620e5c51e40978242048c4c7803d03ea142c289855b0aba27b45f089d7038e053c49681f10a9a284c5cc8a0300f207e402389590afe042c31789790b32021404b827b04fe215a5f0c12303ea156c2ae81ef140607dc5094bdd82460ba25cac94b135609645ca429b92960a6a14ec1210539252e4a58bdc97bf123c42b4bdd857a156c4d482e905b621624a5c2bd0ab6252c15f82eb10b1252e09082bd05390bae08c82ea853b147c289855b04e61fca14dc2ad0a3e144c2a9855b05360a7411b87f31296048c09082729297147c28989ab1296049c13a8b6900d92f6e0fb89a2812f15740858979012e03ec07c800900c9042e2ae810a9733157400c801b12b225e4085c08d021603e24a5c1f5135207e40fb894b134600bc5cc4bd986fa01a22bdc57b0bb12f5e2a9855e97ab269c25989ae927324e448c4bd389ee13825e4cb9303821b725c9c55d17262f2428f851317a3049c13a4bcf8a36144c2ad8bcd890e138a5e5c211042627a25e4c74317222da62ae82d303262da22b7c03d17920844115856f14ba0cfc4a04bc9924a2eee19f8a068adf0e641ca89350ade294a4b6c399072a2eea4a3cbc912da251c07e894a92db040c07f896c979325bc4d0810112992f0603e894c929f2f044a789528adf15bc5db4bc78ab6282443a8a06978b156c1b08bb706ce2f0e00c805a9243068c0d58920978307f40fc89d2977f16d45dec6290b012eee4fa887513e502fe01e806f168a02fa5dcc63f0bb12ede2ad887506c2257c1b98a56976b01f403c891c9767156c42c494f83ee253a5d8c55b0fe52dd6317858884572dd41154b2d867227da312c07d023e26e2283c5070abe2cb431246378c6e157a5d7cb8f174d16ee0b581ca83bf014401f814d1716077c2dd862f0b852eb607f806f00b62eae2c7862d0b0d2ea603a81fd04552e9e0128064971f158c0688b8e974b158c0128027022928362a58a0c9743051c0f94b8b829a061a3a1c1270e852e0e2ad8b82971325240c248bf917e16fa4a4c5bf011222fa3a1c06d023a1c4e2ae851f0a2609d45c5457185ea0f6c191456f8032011a1adc55b072e0e6c50e8875143509b643a8a5c80db01b41ad8b8503aa15bc4a9811d13fe01d402682170aba0bbc4dd82d304da04ac0918989141e1c4c4d3456f83aa01b41ad85630aba014410e8743023a0bbc169825904da04ac0918113129207e45c4839d00ea07e42b7898313020b8c2b84b89939a26cc5c4857181fe199a2b7c03d043a014403785930ae2167c05b856f0112)) (q (ReplayFast.packedGroup 6 0x1dc01d81d70172166c31685870b6200b409a843f07560d9c1be8bc312b100b607e80ff12f22564016837d00cd075e1ea843d089628e41ec81bd145d0696041855d04b20b4c13389ab011204bc05a812d00ee00ec07d81a5026a16d4314859f01720f5421e821d1466112c51c83d9068e075a10ec3390686075e5178a2d037b0bdc19341a58ac604bc04181130aba09641698267016a04b421f843d034a28e41f08a2f066a0ce45168a3306fa0eaa0d2c43f088628cc1a383ab06fa28b20c4c5a70b4a18a4317859f0b6602e409a83d5087e10f20c1c2d50aba021c12c82d301e309744f6408780ee020c01d8087011a26940278bdf0b36168431686210afa1654078806f0306274400e81bc830701dc01d8183008e005c00c895100ca27ac1018bca830708944f540f1872227ec09581d713d9023603b803b0306013c5ef859b0b4218b4310857d0b2a16fc0c481ab034e156c5f5814d043201bc0c6835b08e2138c5154087810e060c027803b03062f7c2cd862d0afa06240d381ab0b3e18a42d3808901f6023407880ef08322fac51481d302562f8a0c4c077007616140238213043200745f5418380ee020c05e8585042626a205ec083035626a2046c0fb00ee020c01d855b011a18842d085b717be02f409a89af07aa10fc43a843d135a0f6c4d9408d825e020c07d8077016a00ec2c18183008e06ac4d4808d01122e7a0c1c5bf0b2a158c0978083022601dc01d855b0aba007c0c1887506c22e0c1ba8063148229140f7838f140a086403741838006060c0d58a1c830701dc01d855b0b0a062410f822108e228c427181a4811b158c04181130076011c0d58a1d0ab615741b0806303de1c4c5f140878ac604bc041811301f601dc05a803b0ab62694027808917be16842cf86210c5216542d380ef01e2021c4fa887517062cb44f94087809e147c289841913f604ac13c89ed0bc60b041ab806e8107156c2ae8123024a04640c18b79011a020c4f689fb137217a44f48b8503e607d4007801301f20d9407d89f500a6021c0ebc2df13d5021e2b78be502662e4c2db80870c4225cc2c6810b00b22542041cb7902320494090855b0b52303410e81d7010508762b185130ab61474028804d00a626ec4a98a09178e21d45c183db07de115c50584410cb5020e2d48119024600ec0418a03137601dc2b8821d00dd15c62d4821513fd08765bc81190b5226ec03b8123140602342c785930c5a18a42d8859f17ee0b7c4ff408397e202345bc81230076020c0008b99016e086c5d1408397e230340468b79024600ec2ad855d0b1203e4007801101060d9405b859b0b4218b4310857d0b2a17b4023806f0342086c10e8199146228f4238847d0ae228ba5f8c119172b010c5f845898232010c5f88123181e03ec606808d01d62e5401d806f0b2a300c31085890bc207e40ec82c91425303e10d82111425300e0468b790232048c090803b0a3e144c2c985950c5218842cf80b7010a162c60182730fcd162e4a6810b12dd16260388c0d011a2de4091803b00b2162c2c486290c5e167c2c880bd00de0f541ed821b043a28bc51e847d065530362d4808d16f204640928123007628ec4e68a0f00ee014410d8c0d00de163c2c9862d0c5216c42cf82dd17ed3036092855b12da2936531887506ca297417c8335149902365bc81250246023412e8a3a92db156c1c9839714ba29cc2f7c47d09c502360c18119024600ec2ad855d011a2f944f689b9072217a44f48b8503e607d4009815106ca27444fa805313d60b7c10a81b716ed17a60c1856f0722048c4f68be50076014410d806f0b1e18b42be8047038627aa2b7c0190036254408589728723156c4b6408d8ab602340ebc395073a0e441cc8b7109c611f45298a5706c20db40cec3491481023608c8123007606742f4862d0afa023400e81d7137e01dc0dec1bd008d075e12e8b78811b2de4091808d04ba275a046c12316f216a4334819d0bda18842d085eb0c52164c2f4862d0afa161c12c80eb172a046409280430ac2156c0a78197033e06842f78bb100a612cc5bd84e108fa139427b839f04ba26fc0468a1300ee075c2b74c098b52158427284f108fa281c50d89c5145e086c03c8c0785be08ba2f7c51b0a26156c43a84810bde13825d8c25d146117be2b084f7176204642b1855b0aba0d945c18011041a03e40bf80a1022d067612c8b79024600ec0ce825d05e3156c518887506ca28bc00982f107b617bc0cf4ba187b6203a0cec5a916f203ac5ca8123033a12cc334c25d1405067612c8b79024600ec0ce866913b611c42b88b7b08fa09745174b7b84ba28f24edc55b033e138c0a789e68cd3014c2d48b790232048c2ad89db09c6014c2d4803b08e215c423e8a2f138a19a450349db947a273c5088669843619a20cec03b0342065c0ce814f08e215c44ed81bd13cd276e23e81bd13b52de60c180eb172a04844c385a91312264c4cc84b30c92267a4c9c55b10ea0d944cb82f9066a264a324c55b09c611f419f89968aff156c2ae8b79030a2e844c441838242048c5bd898f043e04644c180770afe147c289818304f203ac5ca803b05da262c0d582df0c922ff25bdc11900862dec5f8c077176a26f25bdc57f0242048c28f8513030609e40758b950232049401d8b7b0356069c51489bd17d6301c5f84b7b8afe) (ReplayFast.packedGroup 6 0x283c0a680831366013c01d855b00de164431785c303c212cc5264045810626cc027803b0ab615740f98013028e05441b289e514c6069c1cb818308e211dc1948a5c803f08a4043811b024e0bb400f8051008a03c44dc89ed13ea09a44f542c985be210a078c2c901e206ac0d38bea8593049c08d82ed0ab615740a38149026a07cc5f589bb141209a616f8419108503c61ce803b009e01bc2ca86210c0a164c31485bd024e046c1768183030a11dc12c82c904d203c44e3841901190b26238839d0ab615745188a2f140610640f98013065a0f5421c426981e20b7c02d808c81e3013c1ce884306ea016e20c8a1c80a3021c093811b05da0e74041855b0aba26944d589a11352269c0d582df03e619640a38374803f021c093811b05da0e740418051003e26944d589a1135205340d582df06e901162ad855d06a60d9400982f903e6281419a8bc6803f0e74114803b009e01bc2ca86210bc2164c31485bd0b1e18b42c380870236049c28d85130ab603c443a836106ca122c1b3826905f20e7c5c182c9003e01144af80ff1789007e02789f112a2007c07f805a808b013c01d84771716011419a8bad12b50b264e28335138509a62ad8087024e046c1ce803b009e01bc2ca86210bc203c443a826913920ce44e24269805a021c08d856308ae156c093839d0076013c03785950c42178407888750b1e18b42c3855d04d20a5c162881f102e04c42208bc508ee27da134ca33067228ba078c55b01e209a40c08a3084d3154c2ad855d052e0b1440a82c910460b6420c8417096227d4484826904c7098c28340f18ab6157407889be8453021c08d8b94834b01e44de40f1938e0a5c25984191021021e0168005010600ec2ad855d1302261c4ce804f010e2fec078898903e6004c0a88985034e06944cf8221045211c423b8329132d06960028083130200b44ce855b0aba03c44c481f3130e05444c281a717f6021c027803b09c611c40d281830426262a0c1cb7f030d03c6002802d133a2fec4c3808701062604027803b0ab608640c1899f09c611c40788229830e1704303859700de069603c898a83070014016899d010626042ad89931332060620c84b3119500b60028129130e00b4078c1ab131500b600281290256263c08f898305ba00140948987010e04ac4c7821f023e147c2898279007600b40c3898b010e020c4c0804f130601dc4c7803b05da21341a6899f09b60dd2043c55b0aba051c0a681f3131100b601d8005025204ac4c780831302261c08f898300ee00b4027821f0a3e144c13c855b0b8216e4303862d0b2e172c5f982ed045e213427284d909c2267a016c21f0ab615742bf85b90b7a18b431485cb0bbe0b0c14b898903de07d4114898a800b147c28980b5010e00140d282bd04ce09e40d7838f005a099c10f803b01e20a5c112818502922faa05ec55b072e0e6c602402d805a021c00281a504ce02d428f8513057a09e40d7838f043e00ec03c82d5017a060c0c08a728307099c0d78183071d0606027821f0aba060450783d9852e1f020c0c55b0aba07cc0f7801303ea0d945bb839714c502f601d821f04ce06bc03c82d5071e013c04180bd01e206041ce8bfe8303156c2ae818117d207d40f742d58ab6138c270847109ca0b540c5438f843e020c48182258b7a18a42ef82c6834b021c0d78083034a26ac112808686eb088401d807900de163c2c9862d0c52172c2de822f030e13545d9434d8426156c27184e108e213940c382d5968e08ba0d2c02d010e04740d781a50106268412f80bc843b07cc4dd4005805a020c002821d135604744d042c1823e04ac4df421d810e06bc00282d5010e0874112c25f026a00ec5fc8b88843b021c016855d023a0b4c12c80bd034b084c4de40bd807625243224005810e00b405a80830a3e144c15e821f04ce09e400280bd0306069451481d780f216120d2c1ab1451060e133821f0076047c5ef85a10c4216fc32281ab137902f64d9811f1341001613387e7043e060c041803b0c96001421b81a500de164c31485bd017a240a002c64b086202d4041803b0a26156c28e87e307de21d44d78395034a01bc05f8593000a18a42de80bd0309069604180791351060e15e80b5010610c409687e701e203b409c868c81e315743e04087805a02d4041851f0a26156c2ae851d134a26e408e811f04f227b44fd8087011a10644fa887506ca27cc1f7801307b607cc4f48297101d02362ae87e7057e2052043c02d137204744f68083134a157404389e9052e04f44004087805a26e408f89fb016a04744f6851f0a2609e404189a50ab615740f9801306ca27d420c825d0fcd00b6016812f016a1c4a00ec03b034e0074023402d805a03c4046402d81e204bc05a8083025a00b403b803b134a27b40448bdf010e2e4c2cf895101f603f431489730bbe2dcc0c189e90436062614b82c281e3097c078418383ea00ec10189eb13a208540db801d0452011c5de85ce810f020c4d2804f005a01dc01d855b0aba03fc09980870b6e0a5c31089e90b1a07bc0fa801900b1021e044804f031203ba016c55d05aa021c12c82d30306099c0d2802c826b156c2ae8147029a2ce2016c12f016a020c0968135146600b45168335068e28bc51c83e1089610f209ac339069a087451783e1147100b604189ab0112013c09780b5025a))) (q (q (ReplayFast.packedGroup 6 0x1403c89a900da157440a819d023a000c00280790b522f8a036c33f000a01e4038807b176e287419f819d023e000c002807900e201ec0d980bf0b5201b408e80bd052e046c28f85130ab61574259813d12961ff20d9c01d00b6295a0d3ca0f12a6282c20c8b831411016e4aa8a291706016a0cecb95000906062ae8297102901162ad855d008903d64ce8419133102fe53984190ab62dba05ec55b145e28ec43a8419146101b65e38419141d005e5ea89b4800b000c0028017142602f403640178006001400b835b145602f600e833f1435005e00185a9000a27fc04189a9052e156c2ae8017143621d450e801d145601162598822803b156c2f740178106000c2d481bb000a27fc10d803b00de165431085e1010600144d480030b5227fc14b8017137a16a44ff821b052e0b7416240178642144c2ae851d0236047c4c583ef174228a2002c0030ac2156c00b84e309c211f427284f7073e0114002811b023e007419f8083000616a40dd8215007601bc2c8862f0b4a26b452e8a07132e0a5c04481c301ea08ac20c81f9176e294a00ec56109ee0cfc52e8395003900162ad80170006138c23e80050179011600b80030ab6138c23e8005008a02f619f89c4808b005c001855b09c611f408e819c802f001404180030b5206ec01d855b00da00b400b8045000616a4036802d000a020c2ae80bf017a06044d089bb05da069614b8800817b0e5c05e41818106000c2d481bb00da00b401d806f0b2a18842f0811b008a0b140c08989052e26020c0c083000616a40dd806d005a00ec03785950c421784022825d058d02fe04180030b5206ec01d89cf17d2046c08f899f14e62dc403785950c4217845bd82c2808b00ec0418003000a01b42d4802d05b6011205ec55b017a0e7405f40f184d6099428340bf8736047c07840458b5206ec2ad8017858226fc4d58a3d140628ec08d898f01120604022806f0b2618a42f5855b14620bc443a8259145e0f6c05f400585c60014001855b09c201b409782ed002e06942d4802d010606ec01d85610aba06cc0d389b514222fa404387fb0ffa08340df8b770ae60d5c5358b8314c9069e04180030b5206ec01d81a68367020c00185a9037600ec51e81a7834e06fc5bb41a78ab6135c42c41a58ab613840d284e914790696113855d1002156c2708083000616a42748be8802f000c2ad800509c201b409782ed05c62172002c56109e2001404180030b5206ec01d85610ab6138c23e84f7034a07d40d3821103f206cc09581c112d2005c5c1857d14c618b44b6858f00dd06ce0e081a5034e07e40fa8561000613dc2ad84e308fa005c0d281a703f208442b0800309ee156c27184e5025e020c2d481bb007615f42c0862d0c52163c2e7806f1812301c1c98959170628c200bc03b0692011c19f8a41002e2f644af41a78006156c271847d0b522eea0d2c561000613dc2ad84e308fa001427280830b5206ec01d81a7041a2e0c0d28a0f140e282409581c3072600b411541a58ac2000c27b85a9034e08345c1855b09c611f400284e5010606ec01d8211043a04ac0d281b305be26b44d7839304590876001855b09c611f404185a9037600ec0e08a5d14c60e4c11541b38422158400184f70b52069c1068b830ab6138c23e84e5025e020c0dd803b0aba0bb40d282df052e08b43fd87fd06ae0cfc52941a7825e2f2417681a505be1cda0d2c0030ab6138c23e819d867e28ba043c2df052e1ca2002c0030ac2156c002839d072a0e645b884e308fa13dc00eca53166a0672002c4e50106000c2d481bb00760074036802d037e001200ec083000616a40dd803b03820074002802d981e0854501401f80de08ac2c7862d0b96301c50181f713ad007628e80030ab6138c23e85130862049c1f7812f038216a42ae829d05de0b4c12c801d0422262450383db05c61bca00ec083000616a40dd856d0c910016037858f0c5a172c171822e8007020c01d855b005a021c093811b003a1384272801f000626944dc89ed13f60e44027807700de163c31685cb13d6070c60340038ab60074043811b005a00ec2ae80050006273403b81b314520b7c1a68147029a07cc5074003803e156c00e84e308e2021c08d8083007615740d98003134201dc0d281a703e6004c0a383650306014c4d741a78376269c0a68182834b156c1ca839912e1000e0d9801f0ab600742718471010e046c01d804f000601440d28183072a0e6460240518ab615740a3814d0439000e02781b3000a007c2ad801d09c611c4270803b0a36144c2ae8077090e0c8443a8051028e000c0a681f3178e0e540a5405189ca060c0c383950b7218b42e58c071439001600f855b003a138c23880870236049c0168005007617cc4df81351476013c03b80451802060a022c55b072a0e645188875145d007e0438127003e087c5fc401f810e049c4f6821513d500760438127003a007c110822313d9007e4fe821f1479007611480870236049c01680830076156c2ae801f13fa26d44e78a3d14e62dc4027806f0b1e18b42be8045142207cc0a8801d13cd011604189b5009e00ec5b8806f0b2218bc2e185a50ab60a5c0a681dd03ea25fc079841914ca21d41b28a5f05f20cd4528401f8452021c093802d0106156c00f89fb147626cc0228a0f052e01441cb839b01e309b45314051808a) (ReplayFast.packedGroup 6 0x3c2040c0d107d101b61ab82c8809f01b4518804f023e28ec28f851304e210644f68003125a142c06e8a390a9e152c3f2825f01a2263a027c06d13da284c109803f009e26fc03e8081017e1664037858f0c5a16c42e582e3035208bc27284eb146605341d74081942626fc4f682e3035204d403e803f069901b6036811f010106062ad855d052e0b5a041c55d1416258c14b81f905b61ca2040c51f0a260ba40408a1d04e2020c0c6408185d2147c2898375010227ec078c27105b6096c3e8407f8006249449c818080db01b40ce851f0a260bb403f89f5143a271c01f82df00fa0614531812904f2060c4cc407f85da01b428f85130ab6157403f8431025209e40c481ef028e080c07889b9137a260c133818d85b61f42078c1f50a3e144c13c82230836067402785530aba063416f807d109a0d5c0d684af034624144c387d101e20a5440041a3807e2ddc0d187d104ce26120d6c9fd13ce00fc0d18b76831b147c28982790446106c2ae89eb120e2fcc3e882d90bc62cc43e0822301da1a3403187d48313147c289827905da06742ad855d01e606244dc89bb139e260c13381d48313088c02782df00fa21341ab8269007a01bc2ca86210bc20624259818313d106264fe8a1104ce0622079c55b0aba09945f18bec80ff01fc0798374830f156c2ae87fb0ffa10642598a72830b271c027855d181601bc42188010b1e03b431685b10265060e13387d0829b10fc09b40f385da01b40a68187030a03cc012818d044e013c03e803f033a0e5c037858f0c5a172c2d8808105be106c0c1804b034204dc603843f09ca0eba0c1c397007e013c53384eb053a060a0c6c08114e5061e001891d12720b220a6c2ed0ac6044c0a68185810227320a6c2df010202ec4b441478ac2156c2ae82f303dd03be50889bb14160b7c275885c817703fc355408d8006156c2ae8945124a24742598297030901fe176839101de0d6c114819d00fe08744fd406d8ab601b42ae81f302a205340a38013033a147c28d85130a3a046c08f84e304f211c405d808d090e03741f48326811b047c08d8003124624e44908917007e02340c38267044905362ad806d0aba07cc0a881470016138c0a68129017606340e5804a831b000c491891d176a248401f82df069902ee23881470026067428d851313d6262c5f9803f0112063424385c1064e181c1ea85a301750536009851b0a2604b424380c5064d01b628f851300da27d4504814d023609e41628998829b28240a6803f143a271c16f807d035a0d32036c55b09c6147c289855d0a3a01b408d811f04f2077414b822101ba2d4c1f4813d0446106414d8a6f0f7e0ff43dc41dd823e046c238819d13fe27a45078989007e1064133808d044a06b40c5406d8ab6138427284e308e20674027851f0a2615741768399025209e4111806d058e0a5c16a8025009606841cd81dd137218944c382df180e00f43fe85d106ae2df20eec297009e00fc0a68b8b0b8216f430386290b2e17140f081dd06ae07d40378ba700fa03ec5f78982873706744f5898b17e600fc4a48b8a85ab000c2ae89231252247448b82df04ce1eda163c12905a901b6176851f0a26156c27184e1073204a413c822308e2067402785630ac21574106811305aa0a5c163839b137201b44a8439b807e0e6c0d68b8a8737053401f85c10b7a181c31485970b8a07840ee835703f22f0403742c78a3e144c13c855d13d626f45f982c712a90b560ce89ff13d226ec4c4803f05be01f413381ad05a9069e2b0820d000624940d389288733158427b80ef81de03ca1c8c2ed13d203bc190438f85b61eda0d3c0030aba2474036890e81df00fc176819d009e156c2ae835b034e0a5c1ba82270832273416f807d0ffa0d5c03785950c4217840774375810228a20d3c055073e069c113435b8ac615842ae820d02260d6c14b8375071e10644e6806d12d10e3e2ae87fb0e560b7c0fc894c86eb15744de8955145203fc20c869286b727fc4a989bb141e03fc16f84190d3d08a6001855d124a24a448e8939052e08a2079c08113f503be12d818881031064113407f807e013c1908297029a01fc2c8862f0b4a170c0ee81f5174e2ebc07d80f301de022407a407f80fe28844e48a6700fa2fd203fc38d00de020403f89bc8643158c22b89ff1376283c50582df0832110441f42f18ac213bc535896b06d221b216bc4b317d90b1e07f8688858b099c2ae83d88583116c21e41d5852e075215ecbab00b90a760d0804a84db096c136429b883203d413389fa84db09744c342218a3e144c13c80030aba248c48b892d1272088200bc0170535087614b8419043909ae1c9801d145d09a6134899e84cb28744ff84b3145500b6607802d13fd098e289851b0642122c132826284d312cc4c44265942211dc4f4426393d2262413387f084530b7c3fd422796d20ba4111c08d1085088614b82670f75087e2b0855b17a508762ae8814842301bc5a280b883ab12cc3de41b3857a156c2ae8a1b023e2714176818585be1ff2002c185000a281a0c2c321072606120cec215043e27aa0c2c0051411060e111806f0b2618a42de858f0c5a172c48585530ab61574117822b05ae07d40f881470306061423a847304c502fe0ea8a3c817b006402e408384b627d2036c1f9010d001628d85130ab616a45e640038106)) (q (ReplayFast.packedGroup 6 0x14628f8513024209cc1748003125a24a448b805b042a0b6c12e80590dd216a40d48922800f0bb409080170a3e144c13c805b00a606840758097033a088c1ab835906aa01b403f89bd137226dc13380510c8a170430385970aea01bc03a858b010a001a03fc19d0242005c039810b00fe01f416f806f16ee163c0fa862d174e16c407d813280e701cc0a3808705be253c5bb408792aa27544ff81fb00420af203fc01713d625dc4ea8bf302921d04011406d8242260c4c5898500fa0b7c5bb81f503ee2e144c4405b80a6068407580970242000c4968929122e046410a803d05da2ed448e805905be2e140fa806d16ed00762d4855b008219544cb801d04d101660298121000624a45da8917123a00f416f8059122602140928941072a01bc2c785930c5a18a42d8859f026e02dc05c82590866088a02cc003124a24a42b0810b121e08340fc87368047021405b40078046001a00fc01f0445011628585130a9a146c24180eb10a604842b1851d024a036c1f484550656011402d84b3138e0164530405b8a16144c2a689cf14e2016616e854b1635013e01385630aba22ca022c263140d00ae16e87b703b21c9200fc355003e09743ea401f930e260c16e825b0f85005e01e803f130d00160018561009e16a400289ab135e24644d38017003a26b41c982f51352007c01581c705d2268c10582db03ee1cda015c9a9000624644d5851f0a260ba406882db130209cc12e81970dd2053c0da89a2803f26a400e89ad008226ac2d489a70436000c48c81bb134201f416f801f0342071c5ed8b76803f16a40dd89ab134200744d68041134e086c4d4807d00de164c31485eb0b1e18b42d882df05da000c48c851f0a26007c0a78197033209cc238813701aa0c8c1fc89b0803f26a42d489a70ac2268c10581f703721b62002c04f0b52000c285851f0a261584002801f125a28c45018a130056071c2a682e913ae082c12881f7008a106408f8a3a808b1c7c3a282890e5d00ae00f804f000a000c496851f0a2603441398a130b52280c2b08197029e275c10581f7036a1b7200fc005009e16a428585130ac2011414b802b00b2071c2a682e90416016c08f801e80b7157450e807f13b9007e28f850b04a20a5c02d801f0aba279403fc2db03ee1ca202dca29003f106400f402b808a0a5c002805905d2034428f85130aba09cc111811f01ea00ac50e8bb1071d00ae2ae8419005628a40e086e680b3001402785a9023e01fa022c04f0b5200b400281bb0006142c28f85130ac224944ff8a09008a06840e3854d05d2082c4e9825105b601640868975049a1e0c06e8a0c80b3254c4a780750c621cbc321835716ed01160028003009e16a449289ff0a16147c28982e905b603444c4827301ba035c334854f04a61f3c374828b0eb500ae12e80f4803f15743fd881305121daa002c04f0b5206ec00185610ab600144968a311426280c00f80bf096600ac0258027005200945d2820b129e251c337402b817e16a45018a13000624b42b0855b038e13c44eb820b09d207dc3a9401f942626fc03e8003125a16a4016855b003a09ac517804109c213941998a2d0056012c0d081c7003d0016176804f0b5215740028a1d138e282416f81a4800b0bb402785a90a3e144c2b0855d011a001402c805b052e04b4022804b038e13c410583ad01762e9c5c7827301e606044e7808713cd02ee2d485630ac202ec1c4818103262cda022c04f0b520bb4046800500b60a5c09680450ac203c40e3820b174e146c28984810a3e15745c7827301e606044ed89cf010f07dc04340f181e20232077c0cd07d5011614b85a90096071c02280bb8ac208342ae8a2b139e253c0434083829e05ea02dc2ed0b5200b40dd856113fe28444dd839700fa0b7c02d8025009606840e384f109d2195c00f405b9376158c08980bb12a50166002804f05da02342d4856100b603bc14b812d026a071c1058183029a020c02c414d871a0e5c53540838ac615840348ba7070a044417b80a30635016602785a905da001407782970ac615842ad855d070e0164328865306aa193a02cc561009e16a4176808d026a071c105850b0a2615340d0800501de0a5c01681bb029a01640c980f309da020a0c1c50b0ac2082c289854d0a3612040a68ba70ac60444289851d171e036c1f582c0829b15842b18387008a0bc209ac04f05da02342d4800501de03c614b812d009503be2b084f301de27fa02dc321043a0a5c51489cd05be061a002c04f05da02342d4802d037615842ad801d043e138427184e500b6001414b812d009606840c981c70446082c09a814d01e2016602c8073137a01d44a6407380fa01cc4aa414d87260d5c0d941358aba01043268b9b143503c62b185130a3a2e9c0348111171e0e9c06d80f080b301bc2c7862d0b0e04d44de89d512aa03fc01081fb00b104d64a7822a825b158c2b0855b0aba009c0128ba50056251c1c486930d2a0d54348400593fe26ec0028a0700fa0104037858f0c5a172c60381a10372285c4e9405b8ab61384272801d05da16a401681bb06b6015409680c30446106402d89cd14ba25b416f807d008208b40fa8bae811b16a4001855b0aba2494494891d034e0a5c04682df003a1ff43fd821f126a0d543fc837d066624c2078c3eb0879013e02789a5135626a428f851305d2) (q (ReplayFast.packedGroup 6 0x236414488468adf15bc4688289108915be29884b8857b155415e456d8262106a2b0c2891129157e144889a834b0aac15c86948267042c03b8185026606922a9c189096d153e15884b88a9b12e4428451d85720ac4353451b861e0d32285c50b05720ac434d450b8cf20ad43ba45078a5a12e2281c683056a1dfa0c4c095031113ae427827f0f91136e34282830ce9062609884490312041226cc09502622a9c16d8aa889af04c442d44c38f021d8c14187b089830c3c0c544bf8f1619e43b4878d095e14b422f82af057912e62aa845f057909de2ac8276896f0a2436344b585121b3a259c85704fe1f2a0d2c1e10a06117c0d2876c89631db41578680895f15642aa876e892b0a0c3b341ef8aaa07ba117c76f055e1a0a003c1af000d057610a822e80bb10240ae40178426005a010c02100b90f0629a83c0809b01c402644898a0206b21b1c00d06c5121612082708337053c0cd44778a4a09d223ac23b017511ce188834c88df108c05b4443893a125425388e4888312ac253870c887305440bd443788ce0052218c15703d9109e263846906ba01ba1f6c42707d910860a7819e883f10a4039441d8a1e14241f7441b8c66112220cc349069e2c1a20bc349147d0f661ec8a9106822a521ecc33707b101760fe805c87f70764590415d8a8a05721f6c4cd0ad50f661998a9287a714dc59943d18912145424243cf8a7e01621e6c5f90c110f2e0f98241017508be16d81c1045d0f2629b8b3a878f01dc09981dc878b04cc30043c38aba15aa1e0c3b90a8a149a1cdc42708ad0e6628083c103150e5e26a846103b90e5609782ee8347104c5a940ff828e068a023c3b50369006600c804681131564156808881fb03fc07e8aa902022a6a07fc0ff157d0e462008386871f10041c6c3b5070f0a5431b41038592068a07fcaa502062a6207ec0fd01fe2a5a1bac03100d1057606383b900fe2cdc1f5408983b202220adc15b02ba149a1adcb1d07f610cc2fe860b088d0d6656480ff15810d5e052805a869b117c0c5421188fa067a01ec03d04210c8e23285430a4d0c86165824100a50c7e2168063022d0c5e15c869885fb104c2a842fb84ba2aca17ac3b307e606d2179c0a100d909e6215827885e31464054806c85db146403642df884601fa0c4c1890c150b66262856a85af0bfc19442d5862e003418f42c9828e03d20efc1df03450b1e11d806c83df2d8408681ee858b15141f742c184720a8a100c5c704010af603b82a582660782151c545018e09ca14fc5370ad50a76305844485371514063840907d10a6613483b5052f17fc14ac5f5036902b6056807281e302bc0784279814602da13bcb61046a2ee40d2426f83ce014a136c23b00a509ae11a81a484d30ed40d6426786c20d9417c8b3c84cb14dc0be426388c601ba12cc427022d095e012806684ab133c1c4402388d6008a129c3030602149a128c23910dd093e2638096845b10a42b541b384820a9a044c57b036500fe12f80890e7e00fa115c4c5012d08a621480b6844f004c18c415382a605ea112c5330ad5088e0a9817e84432d040c5421f85ee0c6210ec2f70635086e17e82fb0a4d081e103856a83f7006401541f784de146413b401d801a007205ec0a507d9013602680bc808f00ec02341ef8aaa12da0f0c555097107762aa84b483b7155c20e418b8a5a11ba02ec04d00b900fe01f818a817300f405c41d78a62093a0eac52f079106ee29783c6836b14bc1e241b38ab20a620d6c5570841069e2ab841e834b156414f41a38a5e0f0a0cec62b0c4d06363158610831318d42d541878c52175a0c2c5e70bb9060e2f385d48303179c2e4414d8c1e18320a4c60f0c05051e30785f6826b183c2d741338c461872096c6230c25043631f8618821718f42af40f58c76157a03bc6390abd00ae03b803b005502260448b8081e7155c5ee40f18a6e095205fc55b098102ee2ae82a4816f14d41e640978ab6130a046c53507a5021e29a83ce80ff14d41e540738a6a0f42037c55b097d01b629b825280b714dc12b40598a661532029c55d0545014629d8b52809f14dc5a1404585fe0c9a001c003125900b629c850680572efc023402388d2005200fc4c70ad50076009817e802f06ac0eb400784be1612002c007143a0ba428f8513000a04841398999176206345184007800a0464029800501d6147c289812104e6214c1748051009e068400385f3137e284c01e801713da16a40e3802d1406275c25981f7017e09ac5ce401785c603ac2f9803d00a6214c2ae825f04261f1c3db8357173a07d40ec8b851405001e02781a1000a014402980eb0a3e144c090827310a60ba42b0822306ae0d5400385a9038e00b41058017003e00744db89bb05b609740fb8724803b00f401680eb0a3e144c090827310a60ba4039810b0039007e2ae89bd13fe0974015401d807a0974011401780a604844c1898b00da0b7c00e4007800a03ac28f8513024209cc42982e904460d5c02781a100a2014c2ad855d002e09b40ce801f000e049402c805b008a01bc0ed802280df26e44b78645010a22fa011c55d00fa0b7c5bb806f0f6e164c0ec862912ea167c01140458a3e144c002812104e60ba42b185610a3a042c0a3838901b601141f481bd179d016e4de82dd0fa101660908983131601f45fe404f800a0144002804f0095) (ReplayFast.packedGroup 6 0x135425081328a070d9400680650b2513562948361005a1ea426a852f06a60bac26984ef06de140a294c4a10f5112c608982a6828f02540a3834c864312c430a42cb84820c84165853f086209c228ec2410a17150c13a41038a5e040a27dc4fb05d5141603b812d0a3512e62ae822511e1075604a84b9061e07541ff84ef074e1d22281c4b90f6913ee26984f089f3134c27744eb805e01aa26dc3f100a1136628c8058896b05a40eb85050969135615d8722897f0aec15a871c897314cc1e142338eaa1fcc0b4823303ad12de12082cb017512162a18484896b100c0da420180ae08020c1c02f00cd051e30a86170306051c259c1d70a0a06ea258c14703a912be13d87d2850b0a1437042c985920752244c3b3070d0fde2ae824106450f2e37182810ec90f1e1bb8790878b0ecc45243978fce0a0c467438d8a220f0a1bbc8390512228a1adc55d041608341bb82070a220c5e15382f58246014a016c02d0b1e0832175c55508be0f1a15ec0d503910a960c6834c853b147428140ad88520c540564297818a0f9a0f7c5fd053900b601681ee84d70a2414586f6845f00340be41e19142126c44b41ad91fa126c4754149877e0052099c28910a103de29888f10a9e217a016c0f70059044e075826881ef1574031842d0ad603dc28882eb022500b6016813302920aac18b41a5884a08920a4c1ad034a074c1a984bf0962117c0f0861f029209a43b880ed0d0d06b63b582af0cf906960d2822e826700b40e98353026609ac14b8531097215541c681ad01da207214bc53103a60d4c25c88c284d700b409988cb0da2074c1a9826b0aae14c44048819076a025431b85f504ef0c3c0dd426b81da09ac2ed814904d209da099c02d026506b614b84f909f607841e281ac852f2d8415e85fb091104ce0e98353097e14bc2578b610bf60a5c25c81330eda1e640768680852f1dbc3cd868301da09a20f7c1f300260d9202acb1d0be20bd2016c02d00aa21d41a981ee852b0ae415886a884071a1415a878283df074c10184250aba2ca42b585290a2207bc1ad82a5052e14242948397052a126c364438d89721b2214ac555057202541c682bd052a18da1cbc5290b160ae436b42a583a60a9436a438d87e20fdc1f2858686b722743688425057202544658557076a18dc5b085f50bf606d413483f101d61154175c11d0175092e1f883e4840707bc2988203052e14c4125857505721b12125c53105d61b5c20086c1076a1b2422f84b903c2186c2fa824b03690bae2aa8531057202542c582bd0c6e100414ac50105290a9615c84b911dd080e44e88db0da214c415c809511fe10044658557071907be3d987b509361ea20cec2c9037500b602a81d306a600b41e78b51040614c42aa81ef05721acc36486d50d9a1b04346845f072e0ed4119853903390a5e35982b90b11080e3d987a9091a1eaa016cb51079e1ebc29888cb0da2227447a88eb0fe6155c1da82b908ba08cc01641df85a209ca0c4c28704f61bb2083c037063501560c48055040615742b882a106a6041c2c281df06a6074c298854c83bf074c0ef82d109d5077e0f181d3079613aa083c5930aba15c4150810705421e142be835303be0b4426d41df83c6074c1e5850a820f1e343cd86830efe1e843d287ad076a04c420084f7073e1124305830f03bd01562ae81e306ca15c40c48305054221d40e98353041e01541b9837705d60a5c097811d023602ec1e5851907de0a94298810709660ac425c85730a6212e426c8889112a0d6c26a44b3896e15ba083c4b30abe15ec08384b4852f0d4c15083650022003405981890aba15c4107837306ee0bac0e9829705a2154c298858509d61536158854c8aa71ebc3c2857d09b7136c0e9858c853304c45ad429783c6074c1e585530a620a5c27582b10972234c14c889689d71aac29882b9097213aa14bc4b311b60a5c44e45538afa1ebc3c2850b8b02160c25c42eb8aba115c2b5811d05d5136629884b7056212e408386bd0d8e0d6c35a41078562025408385ad0bea0bd4144827b0fc112de29884b709720ae434f86a906b61a7225bc841109e0d6c41d44b58d7e1b3c1ad86b6854b15f415284b50cfe16543bd44b5854a1e142ca867d0d0a0d6c33d42a58f361e843d6835b0f290a6626c84b6852f136425a418981d60a842ae858f054a0624298859303a60d4c2b88299056212e427b839f0ac2142c45d88d10d8609a41da8403012a0a5a285c2b107fe154a14cc5710a62164c0e983530ade0a64418850b09710a661ff86ab0a620ae404a84b9053221022b8c5910449062615280eb054215742c984f7073e0dbc112889d10b215c428e83ff031212d2152c0eb054215740e983530f5e13dc1b782250afa0a94343858d856a16322cac2b509721e643cf87a70f2604c41ad42a5854a1dd22c9c3a704cd163e1b984f6854b1de43be826908be0a9430042a18542163c2c8c36f09ed163e2ae856b059a0bae28880ba85430a8417544d58972220a0f7c4b911de239c26a81ee8b1b12e43d4454d8a9a0a242c5c4b911e1162625c88968b0f12e4455457f8afe21422c2c859051223fa2c1c2b509b516063d382830ec1157e2af88348aff0a2447842778a6209dc404419d833a186a2bec52b0a5e1e3a2bdc28911b115d625c88d28adf15bc15c82b10d4115ce14488d08ae3))))) (q (q (q (ReplayFast.packedGroup 6 0x97456a44bf8a46145413a429596ba05f2101c2950405005e12f801684ab13142cf406380c6095207bc42b097d015602a80f6804301d401041a38a7e068a0aec2150e2a15dc0ae45798a5a15e22dcc17110dd11be207846e8b6f05c4027448b817e2cac24540c1818209d22d9c54303260d822d8c0dd022d0b7616e8ae705c62b2a2d7c18f02bd16b606d81ce892b150c2434405880a12522d5cb87090613740f945318a62217a2d4c3bf060d0426084811d08e9169e0a784728b4b08e419141ff83b207fa2d1c5590aaa208a2d0c5570ab220522cfc4dd017d15ce59585728b3704ac05d457387a215cc022459982a207c205cc2f90029021604280b886170c2c43f44578a4a01b2202c40508ad06660cc84728b1b16343ac453190520afc3fb413b8a6204ec4454597875613da2cac6fb07fe1c122c9c5430b0e149a2c8c2f70b11163e37686f1057e1bda2c6c8ff03b220a22c5c1eb012d027604e80148b1308f411f80148b0f090c122801484d721ac1aa88bc821b0434135871b050e217a2bec139022d12c62be840309610c2e18588a28b0b031c0fb45838142016a2c0c52504e111862308485051209ec24ac4950fb91216242883707fe2122242c403090915f645183ff11c115ee42f83c1892e215216ec2db05ba2b1a1c6c5470a4d06c60e281c1036229ea086c10d0f690956216825483131b940c486f685170e841c64285850a0a2a1c6c30b07fe2c32145c38d07810a1614582848aeb12743ab43fd88060ff4442437186e215aa2b9c5410905154e2a987b482cf05a40b386da8ae314645a9456f85ee0cb22b0c49111ed07b61d381ec8abf13ec437455382d21d622a7c75702d21ec225bc4b716c1153624e89008a732d444634531876a0edc443413382661ea2294c85105061fba283c49d11b914162a08527086f119421b4503862601ca27dc16d02ea005227cc6e504fe1bb214ec29d04fe0a243e844ef850620e226dc7b510be09ec3fb44af895e20b2239c54516c90c86188832108e5069639a81a50e4112be2578786856f10b415b44d58612062a269c8cd01e622da25fc0a3082202da200c3110801111e1858b0d16160da455043cd879a111a25cc23b05e512de2fd81a6896b0c2c5a644b384f620f21a5c06902290a862aa834a851b0a843c182b30e410a16146828305090a3636f828d0eb512c6202888e892b0ffc3f44485880a20ba230c4610f460ffc3c74461880a100c3c4445788061f5a1c6c38d04f609f437a428b85120a2c13f86e888030ecc08143cb88020ffc20283ca8803115c201840088af22041fe888c88030fd445443cb87f2221a165c42b0146104416580b686eb10ac051837502290f061e5878287370474088410d821a1e121c8c5570aaa23221c7c35503dd0e3637582870f9d07be21981ef16390dde2a1874286cb14fc5b34361864e121a1adc27f0fcd0d2e2ab88ca8227155c08942eb91f6127447442cd882223fa165c51716cd0ade2658224849713341e142338aba092a016c02d04660d82150c2b1056e1cd214ec4950f0909a621580a300e5092e12083c0846714d42658429078507761a5834506762c1a0eac4a10d91069613d8726805b06940168b51112e124444c41a5834a0d8426581d506ca004c0f6836f071a07720f6c4cb09ed07760f682cd00a5075626582a106b506960168377005a1e4207fc0ff0c2904ee1d988a681ef12fc33182b30ced015615882b9056e199a016c02d09960d82016c0f7005a015429986d102760d820a3c3a1161d00b602a80f7005a051c0d286d0805b03dc01688cb11d61ebc3aa88ff11b6155c1da82b708020c3c08141b38622040a07bc0f700aa00b4299855d06c204ec0d9836f044906ce1a986c90d0e14bc33982b709f20baa09dc55d166503de07b8147005a0d84212845706ca099c006813b00c906960a1839a82270ed408140f780aa00b408980f68283064c24241138aaa14bc1a98113034a05044788759056e05a4282414186a60d8425083b50aaa14bc364874f11a610b415b84010c6e2d842fa85fb036a09a404980eb028106964618747056e13ea089c7a909421ed207bc02d06a6044c07b8851033b128442f40f7833a155429782b1051203dc0e98b610bf609ec13487f701d606ca0cec8430512233a089c5550a5e1c8c3d4879d0f0a1ed41598507092a2d840e982410bf612c2086c28d0dc901560168055022614bc3d780950572043416588cb11d608cc2ab85d2821b1ebc15c809501f614bc465810d11fe155c1da85030722236a0a3c3a706c1044e07d8055053a00b43d780950a5e232c47587550aae05a431b8b4f0bea0c3c259402d805a0d82086c52f119623ac3d7887b0aae0ed404a83110339015626a8361005a015408982b9012a1554297855d06a6069431b8b610bea04340a384f309a60bac0ee88f10a0211840da84db11cd051e15c836f028e12e20d2c52f06a61d3c3ac82eb044a134c1b784ee822703ec2818353057202542aa852f034a18dc5b08b4f0bea17ec13f84b50fde230c08984b6834b15542978747071e1d2a02ac52906c200b426a82b9012a15740ea88f1034a01520eac2b90aaa14bc1a982eb0c6e134c2fa84ef06de07540a3c169061e051a02ac5550a5e21d41a988f11186234c1da805506ca18dc45583050bea14f412581b48a53) (ReplayFast.packedGroup 6 0x1486233852108ca130c05b45e1841605f410645d9856a07ba2e6c4ad09421c3a2c0c581016d172e2b484f08a7f064c2a180c70a7e161402481cd023a00cc06f4299856a0a62167c4a1112d02b605180ac8267172c16784a10265172e0c980c303ed04ce09982718326150c11c824597a209c204fc09f0029030612280c08b7f08e45ae80bd10dd0966163823b10de05b40ba85370aba023c04c85048287050c12c83ed0bb616fa071c0a101c5170e26583d2890b0a0c24245bd884a0f220bec02f02f90dce01b83bc815b02b41b943b98a420ee21cdc1230735122e231848a8b6b14d416c45af8132157a2d3c557165d0b2618982c8813b02ac04e40f1815e03c429280b689cf10bc2b544a9815e115c25444898a5e122212ec25d15690a9e0f482a6812f16f404b44bd88560232255c4bd0411110627384ed15dd0bae24e8824835b06b417541c78956128422084ad0e1500a601481c700950a3e19985ca826f2c5419b8b1680fb01f41718137038216d40c3828e893f1be443e849f10e1120e296852f1129116e182848288a7116c08f84528b171564414457182e2016a2b6cb9105d111ae234846b098515861fa88b88a072c642748aec83cb079423585ae887700842e68ba8874b0e942b640c988760322038c16b02e6005200cc071003112be2d384ae89af237426b86d289b71464288851f0a4a056a048c09101f108b629a822c8987026c053801483ab10ac0ea44818a82120225bc4290a0505560aa859e88ef10242e14263898a098a20dc4c50b150f0e266820e873f00cc5ac43858a2e11da0edc44503b60e7c1a98384872b06540af43878a5e0e1a076c0ed096d0e3e26783c2826b00dc09a817e86ab233407686d4859b130c16687cd05121fd2166c27b04fe216a14ec29d09b50b26214807e855711441d54235846a0aac0eb42b98ae221ba041cb5d04a2029404142ad861e06aa115c02304550a86187830d10c109ae1fc843316bd07be0f78667055219920f7c2b3055a1a3a0d5c52f05910456019802f0229052601d81ab0426052a047c08f029107560ea81ef0822102445c41ef83aa10a40f7841110fd07be0f781d508460fc4135841107420e3c467426b882223820f7c2cd03ab075425088ea83ab07540f784290542101c211842904d614ac1f88355074215b442182b9072a106a15cc2b9055e1e745ab881483df07bc2148407894221ca0f7c40703de128446144078846128446941ef87e20e840f784a1081222aa0eac6d108521abc21186c507421b041aa83f103aa1b5c20381ef0d750efe2a0819316ca031c292851f0a22148c1f58325077e164a15fc2bf16421764172444388861584250849711c5158622188ed088615822eec01303d50026007800902f5176e2658b2687730ee41dd85b285b3156c16c41df818609040ef43bf8092176c0e44295818e102c2eb8193032a094414a83bf064a0faa14ac5db0529120623283250901176e019802901c90a5600a80990529175e11c84728bab10cc45b4201857608021b9c015077a0c4c254436386e60d8c03444bd970e1324107447f897a07ca23cc47908fe149a0adc15b03e50ca600983288ba711f4196432784a60c9a2bfc57f0f510ffe26683fe8ba3215440f82bf0fe115163f78851057e20721efc3e307be149a04ac8370d5202543c140c9819215141f44385885a0e122a5c537029e05f2059c035016500c6018854a8adb0ad42b642e789ba0b9a22cc13f08b1173e3ef880d057e20e22e5c341162504d6009831a820b03d409a81048b93146429184808b8f064c0e74419867e1062176c2ed00b113561d8850109aa12a22e2c1710b050ffe0b8820a832f013c1638033032d09ce48d82e3124d01365f0804c83c3125c25087ea822314dc014817d02a205e42b28b8d041903861be82d481a304440f08351068a0fc41ff83f10126038406882ef0b8a038a068c5370a6614d41f885090a22143c06883e9025609cc17484608b8b14cc29a8537018e11822a5c53504390ffe2b284f70a1214d428783a705aa24bc1ff80d1089a0fa21ffc5670b8907860f0854b07e214cc1ff88f10a96159c2998537093a1ec446e80950da6050c2e2c43b08a9152e29985350a95078629a840303c1152e44a8227893a227a0f3c5090a1e047c08d83e881c3142428780c507d2047c0704111812614cc29a85370a961e5c44380950d7214cc1f885670a6a0f2c0a18455024a04420cbc1e703d205ea0acc19702b221ba0ffc2ad03fd002e00582268b3704942cd45c38772151406383ea8b8315a41064025804a01a22dfc02f00d10a6e1dc829a8b0300d403f425588c60952254c42b00e5098e26e82628223159c08844a38a2e160224cc1930395124e214808c891f123c25541658e1a1b8c0b486da82c7058c0b287a6891f1264247870b09261c22247c48f09361c4224cc499094612a447144ab89561c3424e8716895712ac25288ec8b7b056c0f5425d84be09720abc157032d169e2d387c305121d722d3c28304fe1dca2d2c0c701cd14fe29f858708e5167e01b817e8aef162400a809900d914fe2328325090d066611c85a70331120e29b85a4889302a402d42e788c6120a143c13d059e0b9a13ecb1f039506260c4844904fa0a1c3e844498f0a0a043b3422d899608b2079c0ed01e501ee03d844884bb)) (q (ReplayFast.packedGroup 6 0x11c17e80908133104c0284091812215b429488f0812302642a880910885027e1a681ac8123011c04c84b700a20b5405b81610ada078c03581ef05a6168404f8101030a01b4048817508060c3c54e8aab158212742f1418582c2168415085010a5a18dc2fa809304ee061205bc56d0132014402384b70a5a07bc02d80930b4218dc2fa80b702ea100c18781bb076a233a0bac1750fbd0616250822682eb15b427788a2820314c420185ce816f0b540f782d3020214c42958af6813315b40238413081e0fc40f7809902c2027c250858a813f1284150852b0a02040c11340998ada011c209840f07e207bc02d8093020214ac28840478ada07bc169809f013202dc2d1855100b22d541f885190a7601b4437809302c216640ba854503b218dc08585f5030a0fec1c38047078905d60f785a30a5a18dc0c6817483b314bc50081d9112105d624882bb0982226205bc0b701f30ab4052c55b00b621bc05285250a32148c11f40b7816e154404c40b7813202dc200816d02ea15da05bc099081a0d6404f82d50ada14dc008800d06be01ac1f28b5106560ea416980f908ae02dc06d80dd01aa00a407e85d104ba1a2a22bc2d3075202dc24880db01ba03f436643e58ada0b4c1ac800d00d6115c04c8537013e0d7c20683f103de016c04983e508da14bc44b446d8c6e17d425a848d0d920e9446943e5887a15b416982d516a20f94567843d08da0f9457c440189b221ba1acc35901310d7e21782d886b315b45a884e6846f226c43c8401116103be40d87ed11d208dc2634099813205842b6809f03de1014077858b090623fc31b88f1031a146c45140ef86be02640ba816d06b20a2c077841a86b310142b68531013e0d7c04c817502da0b4c1ac80ef0ae50d6604c817502da03bc202856d013e026427582d506be0954298817502da0b4c20d82d7001e004407c88f1075614ac24880b7153a1b2c06e83588ae70b5412a816d08360b5c1d581dd15ee0d0458044578ab2255c34c880500ae1cb21f6c4a1092e176414187ea86bf10142af42ad82ea05b414580b901df11a42bb40b983d6093a04cc45710de08f429185190462147c292805b012615b404f81ef07da120c20285310b16026425388ff098e12c415640998ada14c4052809905a6106c11f835f017223c42958af115ee0cf41e580ef150d14ae186830f10c50fb602d8093013e157c2b681ef07da0402263c81b01121d32253c5730e79115e02d80db03a10fae250854482031684080423f8a6e0a2c2638096820314ac31b85f50942129c246409f8ada0b4c054844900da05b40ba85250a3208fc2028b670a62027c14a84eb01220fac1b9843d15862ab454f81010dad0fae20484570b2203141f545e382021b4a1c6c3ab016d08061008758857713f4280845d070e2262159c2bb05661aa2011c02309ba0e322e8c33706662bd200fc01f00a515ce44d80891015007e2ad801e854314b424e8077054204b40c544e78ba212442a2425584aa118c13184dd0ae51346546833515f910c626884e6823310c40e740bb847602ec090811901cd0806467887f04021b5a24dc503093615d64558bd711850f961f285028a2316840d588a2864323fc43f88a3064223c227dc35d049d08062ab8200891b224c02388c087cb0f94264848d0a2113264638433115d0f9646b848d11a50dce47088cf086622e2013c02700b5056e104820f0992056a1a1c5750e9903c607883ee865f0b541ec40f1819e0f9205bc0b7065e0cd41a18afa816f2bd4543833915e102be25d82d5001602bc0788373016d12ee215842d05a9122e26e848a87a313ec25d83d0865f2a241978a8a88af115c043438988520e22145c35d001d06fe1d1887d113e0a2c46e40bf804602fa0d7c1bf035206bc54141bf950206fc56942fb85f6097c12d8ab685f70bec56b45d586560c1a1fec3fd11fd157e2af89008b5f0c9c2434589833e073a281c50311bd076640381d90e75160e0ec873c8abf127447845038baa2332191c323086e164a1e1c067078512de21180a908ae02da25ac831107612d4415448584761212078c42b01e1120e2958482852b0eec25b40ed8ab203b2135c5410529052e2ab826a807700ec0a5414980f2052215fc2a9057d083610686ab05761cda27dc3070a2e121a02fc05f00711106054845708dd027e04f84fb00b5003e2c4800e83231104281415f8322057a007c577001e157a242c5af058d0d5e09380e683c705d41ab415f83c6057a1fdc8070fb2224439d83fb1061078609981e08843178c24286a28833106433682b30d49106615a82bb0e6502ae0e88421039d0276055817502da0272055c86f00b602ac2c4409d8b120274036428985121f12106c2b5056619ca029c23b009e083411d804f1692014a13ec3ff02e209f21aac355104d0f6620c83d88a23230c21988aa880b15b4202448585761cc2202c133094214a21f6c485080909b6136820d82462d2a0c1c20b041a14441f68182828714dc17980a10b06147c0a144f9880620c2256c133095a13e22f4c4c308dd179e06182d103ed178e15982b50cd5176624b884a83df07bc2ec82af05761ca20bdc013001a05ea099c1330942125c47345cd877a149a058c56509ed027e058809e826704cc2e6408d8852023405b807f0626130a046c42907760ef426183150119) (ReplayFast.packedGroup 6 0xf2c20a8af700d22b8a008c4c508d2004403785b904fa0bfc2e44069861e01a2008c00d0022004c26281eb017d018e00780630046110a034c89b0b06202a031c40516a2157a029c5c905e5007e28b8515060d00162b682d3001e007c031800500d2027417b84a900a6170c2b6840505a6137c1928b510a6202da034c00f013a003c00f806300260bdc1818211095201ac03e80690aa2016428c85ad00d901a600981f307fe15b42028531002607cc17b800d05a60c2c5798ae1075601a457a8a9d15ca0da40fc873880fb171420d406b803e01ac5a88b55065501ae007801f05ee12a42b682d300d6101426f8531064a02da035c00f014200342e28537003e018c18183010ada0b4c00282f30a32025c2b4834b05ee12a42218325082a048409c80e280c70bfc04e405780ee06ac081812d0731014e031809d08d2177427d401f8ada0b4c02b8005001e007c21683d300a60e0c050857c80a7003c17985250a46014a02bc01f001e015c03582b70a260162035c00f013a004c23f801f00ae0ffc2b6835d080a0be4254842d05a614c417980a10462120c2be84a7014a0d8c18785d115e1015e007809d06ba138200fc01f001e0bcc292852300ae02bc0294057801e007c17985230b8a1494050805305aa12ec1ba8121004a04e406f4053860e0272012c0250b61007e007801f00470284176401f801e027417c801f075603ba00fc00f013a0be425484150ada003c17985190142171404e82f9060a0b4c02b838d004a037406a810f024a0fba007c537001e16dc0358023084a007a011c00f090a01ac2db8023084e014a011c56d001e16dc0358485004614dc11d855d04a611ec03e8b570aa212c41f688a301720c3c478407d8476157429b825306060f7c029842708f60caa011c00f004601ac21285b70a6e007a011c09100d6003c242804f16ae16dc11d81e30ada01f42cd80ab00a6109c04480290aa211a4008823b0aba14dc1e580bb0a2e0c1c0118309075e02e424d813681770f2c11d855d0a6e086c24380bb06e6125c07840bb962a0ccc58840ab801e0b1c06d807d16ae02ec20a853b015503c626488d68177003c5ab8059082901f6007823b00fa166c14b407d8122003c24281e300fa14542d483090a7a14dc1638013011e004411d855d0a0a0fc42b6800f16ae16dc05c81e105060f0205cc8a3041a044c467409180d6003c2db81e30516014a03ec2c70026023c11d859b01e101ae00785b703c61214008823b0aba15b429b807d05fe094c048855100d602e4080854681732d5c1638093009e05842a080530456074c2a8848301720804201815b050613e424888328173154416a817507da0c2c0b68a49035501ae007806b012208ec1d680ba812301ac03e800f0476157429b848504a60c0416380db012211e40e740918816104c2a3407d801e2d5c03584850022004c16385b70476078c2b6809105fa03e405c819f0232035c066818505aa10fc124807d02e1063615a867080fb0cec1a28adb15d22ae4566825f00f905c60ba82c7012608ec2ae8537031a172c0b880530762008a0c6c2c70126013c0b0853705b2101419041858b360f9a0bac421092210620b8c16d070e155c1cb857a8233003c24280130b6e02442c480b9817213c4262805281f301ac048800f058e013c5ab85b7047614dc06d832f089e0b6408c826c8177166c22c4091801e2d5c16a82c701220eb4077409181b60eb41ec406b801e121400982c700d601642a8853b01b61622035c00f16ae02442db81e300d6121411d855d0a6e03e405d82d704a6151c1f183ab02da12c416a8447080e21fa0b6c2cf1145056e3ec84910fb502ee0078b5705aa0b1c0ad80db075612c405d415b801e121400980910b1203e62db80b901f10406131805281f30eac27a40b989ba014a048c00f090a0b1c5ab823b0aba14dc04880b901f2094c29e832a81f30ea419780db07520b54077c1dd01770a3c5868337161102e62218091801e2d5c16384850476157429b80910a76014416a83a904a6036c1ec4091801e2d5c12c83cb082a0ea416a848508ca013c2db823b0aba14dc218842f087a15ac04480290b5e0f4423d81910a062c441a08b16811302ec08e8356808f2a3c57f83391605003e02385b90a320164023800f0b72147c2de80470b72146428f852502e214dc0ad825703a1003e02385b90112003c11e8171012102de20a83cb087a0dcc5824091899e07cc105400f808e05c40f180890b72147c1e484cf001e148c292828b09f6109c0488381041d02461838b23039502260238171089215c42b682d303c610141e1853105aa0ea41858af5037e0e8c06c84d71591015e1f58530808f011c17e8089008e15b4169853700ae176c1d380f90996001420282670a622e9c0014057812215b402b83ed11e1015e2b6804708820b5404881e300d60b4c27384a1092214ac54e88770ea2015c36540918ada011c22084830112095405282d501210296202853101dd02462b684050a62078c023844105a614ac007801303e2024457040998c6e0a9411b4091880a1632044c04701120bf42214089808e02642b68091014a10140238441090614c407784410906168c0f78637031a1014298808902c223fc28d849d11410226241886f046206b41758089068502960f1828b08c602940b680b88123))) (q (q (ReplayFast.packedGroup 6 0x11c42a181930b8e03040248437090e08740618add15d62aec0fb8213007e048c562400f80160f3c00740258f6a0ac442f4015861e227a006c3cf0019004602b84fd09fe03fc0c5400f8266228a006c49d02662402005c00b001e03bc00581a3026600340c6815b039e0124036840f0846035c0668455025607da007c00b001e068c0308442801f002c05b840f0846064c290818500d21252005c287005a0f3c007800b00aa004402e802502660dcc1c8852d0029004602e846b00220eec08c40558016003c01680250266015402f84cd0756138c279405f800a0f3c101846b014e017c14d82330256047c03384ab0b09015600580e28023026c05384c300e2161c0f2400b801e064c055800b0b5a03c2005c02d001e029c04d843700c602ac0c98543004a002c173815b030a16cc2d584870b5a073c17b82570b8201fa005c0ad004a04cc016800f014e026c21b8063000a080c055852d00aa027403b812d00160042031c5430a6a157412080630b99004605681330a5a0ea421e837300220c340a3850680ab14b405680050406064c03e8637169e156c04d80a7012614d40c287b5064608c40eb81610395004643288690d5a200c433843301d9003e016800f002201361e78039826601aa00ac8e10dae22e442f83f9053100462668543032603040e58071052a165a007c02d001e0a540088443082208a40ba808c802310a429a854303260304038838f0072061400a8101024a0132007c0e3004a0014099852d015a080c03e8077025a003c0058185010e0754039400b815a00940c9802d0a6a0c24005809f02c20724024825706320ef41fb81f30411003e09980ad004a00141018543014614b42ad8463001e061403e8b610bf614d4043852707e20904008400f832600b4231800f06320bdc24a400f832605cc007402d801a00940028133014a017405f83cf087a03d404980f700aa00b426580a7020601941c441038626130c0c785e680ab01f402a852d0c6e2d3c2a987b5046a20a207ac133079e003401280a500ba001407b88e100aa14b403e80f5029a01dc096837311fe154c1a6830909260fc41a0844481ef02fc089800c817f02fc00640e386ca110a05fc3650886029600280a30772029424c8295083e05542d940ad88220142055c10308ee0c94261400d86ca04cc006806b014b026c0538005014610dc2d9801302fe1262006c133001a01aa02fc52d0922017c46a400d800a14d42a1819301460ee424c810f014a158c071800d0b66030c25f40a5877201ca008c07d00221b5c47083a510bd028e20483be804b009405280a302720c7a052c025014a05ac0b983bd01ee050c22184cd0b2d029616580250286110c266820b085614d42da824b170e04da012cb970049017e4628877115a0e840a540258266009402f80ab06ca00141468b3f06e601f405280be81570d9459f80ad015502960b080a3052a0d9459f852d00ee15e45b0812d0c1617ec26a85a706a6029413484bd07720fc422184cb03b502960b08005061205542cf85b302a2093c052405f804a0d940998005051a2cfc02f8171087a0dcc03e815f015606440ba83bc8323028c14a8b3f065a09e41f8852d16be1ed40b4833715a102fe1b28b3f092202b4462402586ca04cc002828d014614b4012816100fa01dc5b0812d09aa17ec0998365167e0dcc051842b017e03ac0d388ce804b0d94099802502ea0ef402481cd031b064c0354025885609e401281d082e304cc0b88758830b030c592405f8146012418a805e82eb063c061838482e31044046818f026d05b62eb8083800a020a081c243020503be214840f074e114a022c263008a03ba056c0a3052a150c0c983b90b66030423380ac82bf028c14a854302be064c18a85870489057e0c980a304d212f415e8b248203156c08040f181e210a42a1852106c20654046415b831e16ea02ec42900b9047e14d84090256047c2c280290b4900e6024803882a7156c22d82628193102c0638b250191050e0c981378856028c061839b03ed049606184db04e9018620780f100c2047406181930a16039c024858680c3064c1bb84a3048617a201cc061014e0c5401c411986260d742ea4115802608ba089c55b0459043e005859e8207063c239410188c6164a07cc0f904fe0a2207cc77705061d7a076c3b701d9018e0b5806281e700140cc404d88ce0132078c3bb0591038e071822281db0abc076401186aa0042026c2430729009606d80248033013400c40e581d2046c07240ef898a122a071c0050a6e054a06ac005032d02fe08a834a8177197c15786ee80db0ef4237400580da09c40024097812e1aa415787fe8173221c44580f3111902de0d18442811328dc16d8a2480db00141e7808900d902be29682208157124446a40a583160d3422e88f2813b15642aa8820812f0ad415486968123150c0c982e6811304cc002407d8aae233a037c2b30e6a0acc0c6406988460b7c2c0821e80c7119c0af405396920c5a011c05300461342029caf1150e0cf457b4023868e0cc4544400f80920722002c00f000a050c0314005801e12e4002401189a6237a002c00f013a018c0028011004616e426d83fe8047003c0318023000a0044202806905ee014c036c06b11e101a600981f10ada101416984a9004614c44788069090201ae24888f880d3) (ReplayFast.packedGroup 6 0xb629a82d5055600d452540138042023401b8013005a29b40288a5b0a6614d420a8335074e0b5452540518a6614d40de841514960e9c022c405061500b60098021067a296c0de83471495004e0108013005a011419e8994808b06f41a38990805b004c0468037008a266a009c021011a00dc2b2802d07ae0f6c00480451446296400b89f9002613c2022c5330a6a105429985350a6e0e9c5b5845105aa01442bf8a1513820b8c0ce402d805a2dac2998537008900862b385090a6614d429b850f127e023c48a8021127a0fa41eb83cb08aa05140224021811a008401b85330a6a10541d3845105aa24bc01ac2ef00a10086047808d083a102c1ea89150a6614d429b8035123603641d5891106ce02142ce8b75004224bc09e80688043249c29a803105ee041c4868021123d00d649385330a6a14dc09782e305de037c41c857f061e00d4497408f811a023c4888061010d023e047809301c9023e06780d305de023a04ac4a10129023e29b85330afe14d41e382731222159c250830f012a24bc0708116811b02c401b40898a6614d406883d50795018606582ee806f018401b81c90a6a0224046892f012e24ec08382f7066e24ca046c097011a022604b834f0112023c5214089812e0d3c0448535006e018417b81070391018629981c6806f14cc01b848f03a200240a78589006f025c01b8927069e287a01bc09700c200dc27484ed14d211f4044c33f14a900de0308097038614d4047833f069e2954521821d08fa0b54018803714d20d9c4b0808913bd018604b8535127613b403081a1011e0cdc497893305aa00c410e847d06ce243401b8943123e022610b843a80c3025c49d84ed0ace159429b87190372247c0a7854b00c205e401b838b121a1784497815706d604cc044409b88fa0ca410840978a6614dc04d809680c700dc29a85650a6e05e408a8265063a0df4031409b96d60eba04cc5330a6a14dc03440518a6614d429b857f078e0c440284097809e12742bf404380860246048841712650246199833f125d023e1a4808d868224ea01fc03f13c10226299849e805b14cc01640878a6614dc02e40838a6614dc0d24035806a087203fc35708e901f612382a680cf019c0a4403b80ce00ea03bc06702b900f6033803c80e701b438d407196da0562036c56d00da0a04252885080df0bc45b3406d801212943f7406b80121f9c03687030ada01aa036c06d119e230c248853880db00143ce800906b501ae1408842804b081401240698afe0c3c1e3406780ce01a432380050c8215b4140865880d3019c2b6827b0cb1019e004864a801b08ec006406397ce083a030c14f02f9017e24887ee80bb002414e40578012118202ac55d053d014600484ae8017002c57d833f1515013e00482cc800f013c02a80570b1e001c02e8a8c800f013c028805500ae163c56b8ae7000e0b7437b400780f2084c0658007156d0176027805101ae033416e82fb0dd1015e02881af00ae013c02880cd05f61f4202bc04f00a206bc06b82dc80ab013c028805515ce2b4c12d86ed009e0154573805115a6096c16381af01ae0b743e84055809e11d407582c70126014402a81a900ae0b6c04482dd05c60b8451a80cb02120bec082865c80af013c23a80510dd2048417d4055858e013c23a82930492014456b82db042a015c202805480af1524090804f00a22b5c17d82c30bbe061c14840558dea1f3c0d780cd05f5013e0c482d3009e049c08e8a1701cd014602a805105720622028c05100ab2db40ac828480a301440cd404d83fa0062022c00901f21e5c25987e08027084400985d2807f059401f816302ce1c8201fc70d02c61d3201cc00905a500b61b984a10ae900960a8817f000a10e200ac36f06e100360028157062d002e1a78337151100261e78009026623c2004c01500160024128826b01e5002600a8b6300160f3c099804d0a8600245ae85bf0152094403e856d001a054c0f681df02c2025c296830b015e026422f83fc801700540168b5d04a205dc0b7800b011e16fc06382c101e60c9409582c480170054016825116ba024c00683cf0ada08e429b800b026601342a18b630b7e02a40a984650e360e4421e8373038a0704012855d04a612540148a84804b04ec296809716c218dc2fd85f5004a0f2c0da402d802a05b4004c01516c600342b683cf0a6e002c099804d0a8600b40b0800902f600e42ae82c7073e020c1c2871b019a06c201cc3cf026601bc005852d0b1600e43ac810b105206040ff81c10e3500e62a183cf0266011447f402d84a20052012c6b10172202a00ac3cf001600462b6810c801f0fcc37e400b801e2dac0998005001e068c0128011005a002c01c84cd048213c4168826f09c5002e0088241001e068c00580050266005416882a2807300b405b800e802b228c18780150f6900b600881930282049c28e40158a5a158401687588023003c00881a300710046008800f03260054266809103da056c0f980c3027e142c0fb871303050056007813303461532008c1330016003c0088015034601aa00ac1a3019207b445188b90b160ecc1fa81b310fd004600781a3088604cc005800f019212740d188a3000a14b400a88b50a9e0fd4008402d82d20042007c4910266003c1e7853f11f1003e016830f001d00b6099800b079e10541e5806b0342)) (q (ReplayFast.packedGroup 5 0x642ae802500b2000400f823b10de0b1c0198577017a00440294025803a0dec1bc8054803b005401282c7003a003406d8550803b0b1c067802a801b00240068029005a0cdc53f801d14f100b600c8009001a29f400e8a7680530064004800d067e0d3c56f8abd003b097c00e4025802a0bf400a823b10de0b1c019855d07522d4418b80d5004a00a41124019802a2d5400a823b003214ec19540198aba0062015c2c7019a032c090807e803b01b400480050dd900562b6801480071574036801d0012163c001402989c6172a010c27b0f55001e0028006802b005402e401d8aba00e200ac405000a01ca000c001002900660008326802f0004103401380da163a008c1e9048e0bd403e400180022dac04340018a660044000853701ba0bbc02e40118002142429985350a6e143c00883cb00ae0ba4177812b010100462998537002212842b6857e802300442b685330a6a14dc04c857f148e127416a8019009d004600080130092143428485330a6a159429b89650022083c014856d013215fc5238491043a121c47c40119446002400085330a6e00444f081fd0e42020c12682ef01ae25f2008c5350a6e007418d8011148d004e03680010a6614d42b28537171a0444256820f0b2a00fa000c01306a2004c01b85330a6a14dc0468001122a005c1d380891222018402b40178a6614d416a8045125d000604680b500260fc407380010a6614d422681e70795004e009893d002e024400985350aca0b5449e8017126601044938001006e139427b836d06fa24dc486812b072601d403b892a80330df405840138a6a004c1a480171446291c16a803105ee0d9c4b28107038601344f04017800200dc00b844b0161005e299853507c21052009c53500260b54021401380860d9c29a8537067e2864046837d12ba004c00c81f503fa04d44ec4013943206840db806313b100062b685330a6e14d41e380210002004c00b82d50056034c0658a4712f60fd4068402b942a159c29985350a6e2704171802b12f6033c22a8057148d00ae29b85330afe01b429a801b005603ec04a4017806e023400085330a6a14dc1d38057005a005c511402d8a6a14cc29b808d006e0e9c02b80210002004c036811b005a022c0678a4713960df405982e312ca03ec0fd402d811a000401b83a70a6a14cc08d80e9002f031420a40138132046c1774001800200462b680988003023401085090a1e004c1f4841d005a0f540088a1500f201b40048991002e27bc04d8a4f042e0e7401e800100750046009841d0a6614d429b82f7020e0744008402d8a6a289c036802d06ce0d24525803105ee041c4b3804d13c5) (q (ReplayFast.packedGroup 4 0x1402f800304f6001400084910f5100160018007000200843f84003802a2d442b68851092215b442a4001801200545aa8019000e0004090856d00da003400e80050022000c007811b0656008c067805b00160ebc1d584cb07a6004c017837f002e0192005c011001a001c195800a8027003400280fd0cc1003e00a80070ade00142b68011000601bc000806d001a0074094801305aa132c007801500de0b541bc829e801f0044007806a8027001c2b78011001a00741d7800a801f004c023400796a20052000c01f001a00944c680070002001c0978026800f00540148005001a15b403780251562001c1638aa3155e01b437b86ed0de21c0437e826107e60ecc55b80dd14ea006c00783cd07b9003e154843500ce0b9415f85e50432053403d803a800f00540148025001a2abc002806d00de15b406c8007001e1c02014c06d000a0074383402787e200440734001802a04bc00e800500da01bc2b680010022037c04980a1004e1bfc44780bb0911009e00286f702621982012c00500da1bb400e800d00da097c035843d00262b6200fc00500e100662b68018803b0bf400a401980020b4a009c0050e02001421987068023001450b802700950036000856d001200140094001800a08ec4378a17000200541638551019e0032000c015003a) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19312 : (runProg 6 (evenMask 217) (s19312,get4 s19312 0) p19312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h79 h88 h94 h100 h103 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u12 := (R u76 Z546 76)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s19312 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5520 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u54 54),Z6457,(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2254,Z3738⟩,⟨⟨(R u7 Z344 7),Z5754,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1399 28),Z6814,(R u28 Z1399 28),(R u28 Z1399 28)⟩,(R Z2660 u116 116),(R Z4946 u114 114)⟩,⟨⟨Z657,(R (R Z5872 u63 63) u127 127),Z657,Z657⟩,⟨(R u65 Z1700 65),Z7787,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2945 57),(R (R Z5164 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),Z6172,(R Z916 u114 114),(R Z916 u114 114)⟩,Z1968,Z3353,Z5349⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R Z6516 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2320 u46 46),Z3823⟩,⟨⟨(R u76 Z478 76),(R (R Z5787 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1487,Z7012,Z1487,Z1487⟩,(R u52 (R u36 Z2680 36) 52),Z4984⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5976,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z1765,(R u121 Z2961 121),Z5206⟩,⟨⟨Z970,Z6236,Z970,Z970⟩,(R u36 Z2041 36),Z3427,Z5399⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5626 u109 109) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),Z6604,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2463,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u76 Z522 76),(R (R Z5825 u109 109) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1555,Z7362,Z1555,Z1555⟩,Z2767,(R (R (R Z5035 u63 63) u109 109) u127 127)⟩,⟨⟨(R u76 Z796 76),Z6020,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u52 (R u36 Z1830 36) 52),(R u121 Z3058 121),(R (R Z5284 u63 63) u127 127)⟩,⟨⟨(R u52 (R u28 Z988 28) 52),Z6318,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,Z2145,Z3505,(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5714,Z292,Z292⟩,⟨(R u28 Z1350 28),Z6660,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u57 Z2518 57),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R u76 Z594 76),(R (R Z5852 u63 63) u127 127),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 Z1617 28),Z7652,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),Z5075⟩,⟨⟨Z864,Z6082,Z864,Z864⟩,(R (R (R Z1921 u69 69) u103 103) u109 109),(R u126 Z3197 126),(R Z5321 u114 114)⟩,⟨⟨Z1049,Z6386,Z1049,Z1049⟩,Z2220,Z3610,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1123 u88 88) u94 94),Z6472,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u76 Z2272 76),Z3758⟩,⟨⟨(R u1 Z398 1),(R (R Z5762 u109 109) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1407 28),Z6849,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2664 u116 116),Z4952⟩,⟨⟨Z679,Z5930,Z679,Z679⟩,⟨Z1712,Z7799,Z1712,Z1712⟩,(R u121 Z2949 121),(R Z5178 u114 114)⟩,⟨⟨Z941,Z6188,Z941,Z941⟩,Z1975,Z3373,Z5375⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5586 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1203,(R Z6524 u88 88),Z1203,Z1203⟩,(R u126 Z2391 126),Z3854⟩,⟨⟨(R u76 Z482 76),Z5800,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1504 62),Z7073,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u52 Z2684 52),Z4989⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5988 u88 88),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),Z2965,Z5222⟩,⟨⟨(R u28 Z975 28),(R Z6252 u88 88),(R u28 Z975 28),(R u28 Z975 28)⟩,(R (R Z2077 u100 100) u103 103),Z3446,(R (R (R Z5407 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5636,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1288,Z6615,Z1288,Z1288⟩,(R (R Z2480 u46 46) u64 64),Z4319⟩,⟨⟨(R u79 Z538 79),(R Z5833 u109 109),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R (R Z1579 u15 15) u63 63),Z7453,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,(R u126 Z2807 126),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6036,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u52 (R u36 Z1834 36) 52),Z3071,Z5296⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z6332,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,(R Z2162 u46 46),Z3534,(R Z5437 u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5736,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1359,Z6686,Z1359,Z1359⟩,(R u121 Z2550 121),(R Z4929 u109 109)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5858 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R Z7705 u88 88),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,(R u52 Z2885 52),Z5089⟩,⟨⟨Z882,Z6092,Z882,Z882⟩,Z1928,(R u126 Z3207 126),Z5330⟩,⟨⟨Z1067,Z6404,Z1067,Z1067⟩,Z2238,Z3642,Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5562 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1132 7),Z6492,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2284 76),Z3778⟩,⟨⟨(R u65 Z430 65),(R Z5775 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z6856,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,(R u52 (R u36 Z2669 36) 52),Z4968⟩,⟨⟨(R Z701 u94 94),Z5958,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,Z7812,Z1729,Z1729⟩,(R u121 Z2953 121),Z5184⟩,⟨⟨Z947,Z6202,Z947,Z947⟩,(R u7 Z1986 7),Z3384,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5611 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,Z6580,Z1235,Z1235⟩,Z2401,Z3873⟩,⟨⟨Z486,Z5812,Z486,Z486⟩,⟨(R u62 Z1513 62),Z7218,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2732,Z5019⟩,⟨⟨Z774,Z6000,Z774,Z774⟩,(R u36 Z1820 36),(R u62 (R u57 Z2972 57) 62),(R Z5241 u114 114)⟩,⟨⟨(R u52 (R u28 Z979 28) 52),Z6280,(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,Z2083,Z3469,Z5415⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6628,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,Z2498,(R Z4389 u109 109)⟩,⟨⟨(R u76 Z577 76),(R Z5841 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u79 Z1591 79),Z7549,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R Z2821 u114 114),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6052,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u52 (R u36 Z1838 36) 52),(R (R (R Z3123 u92 92) u116 116) u128 128),Z5305⟩,⟨⟨(R (R (R Z1022 u88 88) u92 92) u116 116),Z6352,(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,Z2187,Z3550,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5741 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1389 u92 92),Z6700,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2613,Z4935⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5862 u63 63) u114 114) u127 127),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1659,Z7769,Z1659,Z1659⟩,(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R Z5114 u63 63) u127 127)⟩,⟨⟨Z901,Z6116,Z901,Z901⟩,Z1953,Z3322,(R (R Z5339 u63 63) u127 127)⟩,⟨⟨(R Z1074 u69 69),Z6420,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2242,Z3707,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5573 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1141 7),(R Z6506 u88 88),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2310,Z3801⟩,⟨⟨(R u76 Z469 76),(R (R Z5782 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1469,Z6923,Z1469,Z1469⟩,(R u52 Z2675 52),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5968,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7845,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u121 Z2957 121),(R (R Z5191 u63 63) u127 127)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6212,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,(R u7 Z1995 7),Z3413,(R (R Z5391 u109 109) u114 114)⟩⟩,⟨⟨⟨Z87,(R (R Z5616 u63 63) u127 127),Z87,Z87⟩,⟨(R u121 Z1265 121),Z6588,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2427 u15 15) u63 63),Z3877⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5816 u63 63) u127 127),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u62 Z1519 62),Z7265,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2744 u54 54),Z5027⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z6008,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,(R u36 Z1825 36),(R u57 Z3033 57),Z5266⟩,⟨⟨(R u52 Z983 52),Z6300,(R u52 Z983 52),(R u52 Z983 52)⟩,(R u121 Z2112 121),Z3498,Z5422⟩⟩,⟨⟨⟨Z268,(R (R Z5649 u63 63) u127 127),Z268,Z268⟩,⟨Z1341,Z6638,Z1341,Z1341⟩,(R Z2505 u128 128),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u76 Z585 76),Z5848,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1609,Z7602,Z1609,Z1609⟩,Z2829,Z5060⟩,⟨⟨(R u65 Z851 65),Z6068,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1888,(R u62 (R u57 Z3131 57) 62),(R (R Z5312 u63 63) u127 127)⟩,⟨⟨Z1032,Z6374,Z1032,Z1032⟩,Z2198,Z3589,(R Z5467 u114 114)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5748,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1393,Z6759,Z1393,Z1393⟩,Z2655,Z4942⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R (R Z5868 u63 63) u127 127),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1692 65),Z7773,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2935 57),Z5146⟩,⟨⟨(R Z912 u114 114),Z6136,(R Z912 u114 114),(R Z912 u114 114)⟩,Z1961,Z3331,(R Z5344 u109 109)⟩,⟨⟨Z1079,Z6434,Z1079,Z1079⟩,(R u36 Z2247 36),Z3716,Z5510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,Z6460,Z1108,Z1108⟩,(R u36 Z2256 36),Z3739⟩,⟨⟨Z387,(R Z5755 u114 114),Z387,Z387⟩,⟨(R u28 Z1401 28),(R Z6835 u88 88),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R Z2661 u116 116),Z4948⟩,⟨⟨Z663,Z5890,Z663,Z663⟩,⟨(R u65 Z1701 65),Z7788,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2946 57),(R (R (R Z5171 u63 63) u109 109) u127 127)⟩,⟨⟨Z917,Z6176,Z917,Z917⟩,Z1969,Z3355,Z5350⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5583 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z6518 u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u126 Z2386 126),Z3830⟩,⟨⟨(R u76 Z479 76),(R (R Z5788 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1495 u94 94),Z7044,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u52 Z2681 52),(R Z4985 u114 114)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5980,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,Z1791,(R u121 Z2962 121),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z971,Z6240,Z971,Z971⟩,(R u36 Z2042 36),Z3428,Z5401⟩⟩,⟨⟨⟨Z141,(R (R (R Z5631 u63 63) u109 109) u127 127),Z141,Z141⟩,⟨(R u121 Z1276 121),Z6610,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2472,Z4201⟩,⟨⟨(R u79 (R u76 Z525 76) 79),(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),(R u79 (R u76 Z525 76) 79),(R u79 (R u76 Z525 76) 79)⟩,⟨(R Z1574 u15 15),Z7367,(R Z1574 u15 15),(R Z1574 u15 15)⟩,Z2770,(R Z5036 u114 114)⟩,⟨⟨(R u76 Z797 76),Z6026,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u36 Z1831 36),(R u121 Z3059 121),(R Z5288 u109 109)⟩,⟨⟨(R u52 Z989 52),Z6320,(R u52 Z989 52),(R u52 Z989 52)⟩,(R Z2157 u46 46),Z3519,Z5432⟩⟩,⟨⟨⟨Z293,Z5715,Z293,Z293⟩,⟨Z1352,Z6664,Z1352,Z1352⟩,(R u121 Z2544 121),Z4921⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5854 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 Z1623 28),Z7656,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),Z5086⟩,⟨⟨Z875,Z6084,Z875,Z875⟩,(R (R Z1922 u69 69) u109 109),(R u126 Z3198 126),Z5324⟩,⟨⟨Z1054,Z6390,Z1054,Z1054⟩,Z2223,Z3614,(R (R Z5480 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5549,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6476,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u76 Z2275 76),Z3759⟩,⟨⟨(R u65 Z415 65),(R Z5766 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1409 28),Z6851,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2665,(R Z4960 u114 114)⟩,⟨⟨Z683,Z5942,Z683,Z683⟩,⟨(R u36 Z1723 36),Z7804,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2950 121),(R Z5180 u114 114)⟩,⟨⟨Z942,(R Z6192 u88 88),Z942,Z942⟩,Z1976,Z3375,(R Z5376 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5602 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1205,(R Z6532 u88 88),Z1205,Z1205⟩,(R u126 Z2393 126),Z3861⟩,⟨⟨Z483,(R (R (R Z5806 u63 63) u114 114) u127 127),Z483,Z483⟩,⟨(R u62 Z1507 62),Z7137,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u52 (R u36 Z2685 36) 52),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5994,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u62 (R u57 Z2966 57) 62),(R Z5227 u109 109)⟩,⟨⟨Z976,Z6260,Z976,Z976⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3452,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5638 u114 114),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u28 Z1300 28),Z6618,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2485,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1580,Z7457,Z1580,Z1580⟩,(R u126 Z2812 126),Z5049⟩,⟨⟨(R u1 Z817 1),Z6040,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u52 (R u36 Z1835 36) 52),(R u52 (R u28 Z3091 28) 52),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1018 u88 88) u92 92) u116 116),Z6334,(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,Z2183,Z3545,Z5439⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5737 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1360,Z6688,Z1360,Z1360⟩,(R u121 Z2551 121),(R Z4931 u114 114)⟩,⟨⟨Z599,(R (R (R Z5859 u63 63) u114 114) u127 127),Z599,Z599⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z7708 u88 88),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,Z2888,Z5100⟩,⟨⟨Z891,Z6100,Z891,Z891⟩,Z1937,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5332 u109 109)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6408 u88 88),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2239,Z3645,(R Z5494 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5564 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),(R Z6500 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u76 Z2287 76),Z3780⟩,⟨⟨Z440,(R Z5776 u114 114),Z440,Z440⟩,⟨Z1447,Z6858,Z1447,Z1447⟩,(R u52 Z2671 52),(R Z4971 u109 109)⟩,⟨⟨(R Z702 u94 94),Z5960,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1743,Z7823,Z1743,Z1743⟩,(R u121 Z2954 121),Z5187⟩,⟨⟨Z952,Z6204,Z952,Z952⟩,(R u7 Z1990 7),Z3385,(R Z5384 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5612,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),Z6584,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2402,Z3874⟩,⟨⟨Z491,(R (R Z5813 u63 63) u127 127),Z491,Z491⟩,⟨(R u62 Z1515 62),Z7223,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2735,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z6002,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,(R u52 (R u36 Z1821 36) 52),(R u126 (R u121 Z2992 121) 126),Z5242⟩,⟨⟨(R u52 Z980 52),Z6284,(R u52 Z980 52),(R u52 Z980 52)⟩,(R u57 Z2086 57),Z3470,(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5643,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6632,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2501 u128 128),Z4405⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z7584 u88 88),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,Z2825,Z5054⟩,⟨⟨(R u65 Z845 65),Z6056,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,Z3124,Z5307⟩,⟨⟨Z1023,Z6356,Z1023,Z1023⟩,Z2188,Z3566,Z5462⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1390 u92 92),Z6708,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2626,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z623 u15 15),Z5864,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1666 1),Z7770,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2928 u88 88) u128 128),Z5118⟩,⟨⟨Z902,Z6120,Z902,Z902⟩,Z1954,Z3324,Z5341⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6424,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2243,Z3708,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5575 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1143 7),(R Z6508 u88 88),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2313,Z3805⟩,⟨⟨(R u76 Z470 76),Z5784,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1470,Z6937,Z1470,Z1470⟩,(R u52 Z2677 52),Z4981⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5970,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,(R (R Z1762 u100 100) u114 114),(R u121 Z2958 121),(R (R Z5192 u63 63) u127 127)⟩,⟨⟨(R Z967 u67 67),Z6218,(R Z967 u67 67),(R Z967 u67 67)⟩,(R u7 Z1996 7),Z3422,(R Z5393 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5619 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1268 121),Z6592,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u79 Z2434 79),Z3878⟩,⟨⟨(R (R Z516 u12 12) u15 15),(R (R Z5817 u109 109) u114 114),(R (R Z516 u12 12) u15 15),(R (R Z516 u12 12) u15 15)⟩,⟨(R u62 Z1520 62),Z7268,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2748,(R (R Z5028 u63 63) u127 127)⟩,⟨⟨(R u79 Z788 79),Z6010,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u52 (R u36 Z1826 36) 52),(R u121 Z3046 121),(R Z5271 u114 114)⟩,⟨⟨(R u28 Z984 28),Z6304,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2117 121),Z3500,(R Z5423 u109 109)⟩⟩,⟨⟨⟨Z269,Z5650,Z269,Z269⟩,⟨(R u28 Z1346 28),Z6642,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2506 u128 128),Z4595⟩,⟨⟨(R u76 Z587 76),(R (R Z5849 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1611 28),Z7605,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2837,Z5071⟩,⟨⟨(R u65 Z854 65),Z6072,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1893,(R u126 (R u121 Z3155 121) 126),Z5314⟩,⟨⟨Z1038,Z6376,Z1038,Z1038⟩,Z2207,Z3595,Z5468⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5749 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1395 28),(R Z6807 u88 88),(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2656,Z4943⟩,⟨⟨Z652,Z5869,Z652,Z652⟩,⟨(R u65 Z1694 65),Z7777,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2936 57),Z5155⟩,⟨⟨(R Z913 u114 114),Z6138,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1962,Z3341,Z5345⟩,⟨⟨Z1082,Z6440,Z1082,Z1082⟩,Z2248,Z3733,(R Z5513 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5541 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,Z6464,Z1109,Z1109⟩,(R u36 Z2259 36),Z3754⟩,⟨⟨(R u1 Z389 1),Z5757,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1403 28),(R Z6836 u88 88),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2662 u116 116),Z4950⟩,⟨⟨(R Z675 u46 46),Z5902,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),Z7791,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57),Z5176⟩,⟨⟨Z938,Z6180,Z938,Z938⟩,Z1971,Z3357,(R (R Z5351 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1187,(R Z6519 u88 88),Z1187,Z1187⟩,(R u126 Z2388 126),Z3833⟩,⟨⟨(R u76 Z480 76),(R (R Z5790 u109 109) u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1496 u94 94),Z7059,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u52 (R u36 Z2682 36) 52),Z4986⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5984,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,Z1805,(R u121 Z2963 121),Z5209⟩,⟨⟨(R u28 Z972 28),Z6244,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u36 Z2047 36),Z3443,(R Z5404 u114 114)⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z5632 u114 114),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨(R u121 Z1277 121),Z6612,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2475 u46 46) u64 64),(R Z4221 u109 109)⟩,⟨⟨(R u79 (R u76 Z526 76) 79),(R Z5830 u109 109),(R u79 (R u76 Z526 76) 79),(R u79 (R u76 Z526 76) 79)⟩,⟨(R (R Z1577 u15 15) u63 63),Z7373,(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,(R u126 Z2800 126),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u76 Z803 76),Z6028,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u52 (R u36 Z1832 36) 52),(R u121 Z3060 121),(R Z5290 u109 109)⟩,⟨⟨(R u52 (R u28 Z990 28) 52),Z6324,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,(R Z2159 u46 46),Z3521,Z5434⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5723,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1353,Z6672,Z1353,Z1353⟩,(R u121 Z2547 121),Z4923⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5855 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1630 u64 64),(R Z7697 u88 88),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2878,(R (R Z5087 u63 63) u127 127)⟩,⟨⟨Z877,Z6086,Z877,Z877⟩,(R (R (R Z1923 u69 69) u103 103) u109 109),(R u126 Z3204 126),Z5325⟩,⟨⟨Z1056,Z6392,Z1056,Z1056⟩,Z2236,Z3618,(R Z5486 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5550 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6480,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u76 Z2278 76),Z3762⟩,⟨⟨(R u65 Z418 65),Z5772,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1412 28),Z6852,(R u28 Z1412 28),(R u28 Z1412 28)⟩,(R u52 Z2667 52),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z689,Z5954,Z689,Z689⟩,⟨(R u36 Z1724 36),Z7808,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u121 Z2951 121),(R Z5181 u114 114)⟩,⟨⟨Z943,Z6199,Z943,Z943⟩,(R u7 Z1981 7),Z3376,Z5378⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5606,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,Z6572,Z1206,Z1206⟩,(R u126 Z2394 126),Z3866⟩,⟨⟨Z484,Z5809,Z484,Z484⟩,⟨(R u62 Z1509 62),Z7142,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u52 (R u36 Z2686 36) 52),Z5010⟩,⟨⟨(R u79 Z754 79),Z5996,(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z1817 u67 67) u103 103),(R u62 (R u57 Z2970 57) 62),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨(R u52 Z977 52),Z6268,(R u52 Z977 52),(R u52 Z977 52)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3454,Z5413⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5639 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1302 28),Z6620,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2489,Z4369⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u79 Z1582 79),Z7461,(R u79 Z1582 79),(R u79 Z1582 79)⟩,(R u126 Z2813 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6044,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1836 36),(R (R (R Z3119 u92 92) u116 116) u128 128),(R Z5301 u114 114)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z6340,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2185,Z3546,Z5440⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5738 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1384,Z6690,Z1384,Z1384⟩,(R u52 Z2576 52),Z4932⟩,⟨⟨Z609,(R Z5860 u114 114),Z609,Z609⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z7723 u88 88),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,(R u52 Z2897 52),(R (R Z5101 u63 63) u127 127)⟩,⟨⟨Z892,Z6108,Z892,Z892⟩,Z1951,Z3318,(R Z5334 u114 114)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6416,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2240,Z3647,(R Z5497 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1137 7),(R Z6502 u88 88),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2289 u100 100),Z3782⟩,⟨⟨Z459,(R Z5777 u114 114),Z459,Z459⟩,⟨Z1450,Z6864,Z1450,Z1450⟩,(R u52 (R u36 Z2672 36) 52),Z4975⟩,⟨⟨(R Z703 u94 94),Z5962,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,Z7827,Z1756,Z1756⟩,(R u121 Z2955 121),(R (R Z5189 u63 63) u127 127)⟩,⟨⟨Z958,Z6206,Z958,Z958⟩,(R u7 Z1992 7),Z3386,Z5386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),Z6585,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2406,Z3875⟩,⟨⟨Z493,Z5814,Z493,Z493⟩,⟨(R u62 Z1516 62),Z7258,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2740 u54 54),(R Z5023 u114 114)⟩,⟨⟨(R (R Z780 u12 12) u15 15),Z6004,(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,(R u36 Z1822 36),(R u126 (R u121 Z2997 121) 126),Z5245⟩,⟨⟨(R u28 Z981 28),Z6292,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u57 Z2089 57),Z3471,(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5646 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1339 u94 94),Z6634,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2503 u128 128),Z4453⟩,⟨⟨(R u76 Z581 76),Z5845,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1606,Z7598,Z1606,Z1606⟩,Z2826,(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6060 u88 88),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1879,(R u62 (R u57 Z3129 57) 62),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨Z1025,(R Z6360 u88 88),Z1025,Z1025⟩,Z2189,Z3570,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5744,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1391 u92 92),Z6755,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2631,Z4937⟩,⟨⟨(R Z625 u15 15),(R (R Z5865 u63 63) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1672 1),Z7771,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2929 u88 88) u116 116) u128 128),Z5125⟩,⟨⟨Z904,Z6124,Z904,Z904⟩,Z1957,Z3325,Z5342⟩,⟨⟨Z1076,Z6428,Z1076,Z1076⟩,(R u36 Z2244 36),Z3710,Z5506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),(R Z6512 u88 88),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2316 u46 46),Z3806⟩,⟨⟨Z472,(R (R Z5785 u63 63) u127 127),Z472,Z472⟩,⟨Z1471,Z7001,Z1471,Z1471⟩,(R u52 (R u36 Z2678 36) 52),Z4982⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5972,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R Z1763 u114 114),(R u121 Z2959 121),Z5195⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z6224,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,(R u7 Z1997 7),Z3424,(R (R (R Z5396 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5623,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1270 121),Z6600,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2448 u103 103) u109 109) u127 127),Z3879⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1553,Z7273,Z1553,Z1553⟩,Z2761,(R (R Z5030 u109 109) u114 114)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z6014,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,(R u36 Z1827 36),(R u121 Z3047 121),Z5275⟩,⟨⟨(R u52 Z986 52),(R Z6308 u88 88),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u121 Z2119 121),Z3501,Z5427⟩⟩,⟨⟨⟨Z270,(R (R Z5651 u63 63) u127 127),Z270,Z270⟩,⟨(R u28 Z1347 28),Z6644,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2509 57),Z4906⟩,⟨⟨(R u76 Z590 76),Z5850,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1612 28),Z7608,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2852,(R (R Z5072 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6074,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1903,(R u126 (R u121 Z3157 121) 126),Z5316⟩,⟨⟨Z1044,Z6380,Z1044,Z1044⟩,Z2212,Z3596,Z5471⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5750,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1396 28),Z6811,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2658,(R Z4944 u109 109)⟩,⟨⟨Z653,(R (R Z5870 u63 63) u127 127),Z653,Z653⟩,⟨(R u65 Z1695 65),Z7778,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2942 57),(R (R Z5156 u63 63) u127 127)⟩,⟨⟨(R Z914 u114 114),Z6154,(R Z914 u114 114),(R Z914 u114 114)⟩,Z1963,Z3351,(R Z5346 u114 114)⟩,⟨⟨Z1088,Z6448,Z1088,Z1088⟩,(R u36 Z2250 36),Z3735,Z5517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5545 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1121,Z6468,Z1121,Z1121⟩,Z2271,Z3756⟩,⟨⟨(R u1 Z392 1),Z5759,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1405 28),Z6848,(R u28 Z1405 28),(R u28 Z1405 28)⟩,(R Z2663 u116 116),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R Z678 u46 46),(R Z5910 u88 88),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1706,Z7798,Z1706,Z1706⟩,(R u57 Z2948 57),(R (R Z5177 u63 63) u127 127)⟩,⟨⟨Z940,Z6184,Z940,Z940⟩,Z1974,Z3372,Z5371⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5585 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,(R Z6522 u88 88),Z1197,Z1197⟩,(R u126 Z2390 126),Z3837⟩,⟨⟨(R u76 Z481 76),(R Z5794 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1498 u94 94),(R Z7071 u88 88),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u52 (R u36 Z2683 36) 52),Z4987⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5986 u88 88),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u121 Z2964 121),Z5220⟩,⟨⟨Z973,Z6248,Z973,Z973⟩,Z2070,Z3445,(R Z5406 u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5634,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u121 Z1279 121),Z6614,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2477 u46 46) u64 64),(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z7440 u88 88),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,(R u126 Z2806 126),(R Z5045 u114 114)⟩,⟨⟨Z811,Z6032,Z811,Z811⟩,(R u36 Z1833 36),(R Z3069 u127 127),(R (R (R Z5291 u63 63) u109 109) u127 127)⟩,⟨⟨Z999,Z6328,Z999,Z999⟩,(R Z2161 u46 46),Z3531,(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5730 u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1358,Z6680,Z1358,Z1358⟩,(R u121 Z2548 121),Z4924⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5856 u63 63) u114 114) u127 127),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z7701 u88 88),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,(R u52 Z2884 52),Z5088⟩,⟨⟨Z879,Z6090,Z879,Z879⟩,Z1924,(R u126 Z3205 126),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨Z1058,Z6400,Z1058,Z1058⟩,Z2237,Z3620,(R (R (R Z5487 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5558 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6484,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u76 Z2281 76),Z3763⟩,⟨⟨(R u65 Z422 65),(R (R Z5773 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6853,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R u52 Z2668 52),Z4966⟩,⟨⟨(R Z699 u94 94),Z5956,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1726 36),Z7809,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u121 Z2952 121),(R (R (R Z5182 u63 63) u114 114) u127 127)⟩,⟨⟨Z945,Z6200,Z945,Z945⟩,(R u7 Z1984 7),Z3382,Z5380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5610,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1207,Z6576,Z1207,Z1207⟩,(R Z2396 u109 109),Z3868⟩,⟨⟨Z485,(R (R Z5810 u63 63) u127 127),Z485,Z485⟩,⟨(R u62 Z1510 62),Z7193,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2731,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z758,Z5998,Z758,Z758⟩,(R u36 Z1819 36),(R u62 (R u57 Z2971 57) 62),(R Z5239 u109 109)⟩,⟨⟨(R u28 Z978 28),Z6272,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3456,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5641 u114 114),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1313,Z6626,Z1313,Z1313⟩,Z2491,Z4377⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u79 Z1585 79),Z7536,(R u79 Z1585 79),(R u79 Z1585 79)⟩,(R u126 Z2818 126),Z5052⟩,⟨⟨(R u65 Z840 65),Z6048,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u52 (R u36 Z1837 36) 52),(R (R Z3120 u92 92) u128 128),(R (R (R Z5302 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z6348,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,Z2186,Z3547,Z5441⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5740 u114 114),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1388 u92 92),Z6692,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2585 u54 54),Z4933⟩,⟨⟨(R Z620 u15 15),(R (R (R Z5861 u63 63) u114 114) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z7729 u88 88),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,(R (R Z2925 u116 116) u128 128),Z5108⟩,⟨⟨Z895,Z6112,Z895,Z895⟩,Z1952,Z3320,Z5336⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z6418,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2241,Z3666,(R (R (R Z5498 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5571 u63 63) u127 127),Z35,Z35⟩,⟨(R u7 Z1139 7),(R Z6504 u88 88),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2308,Z3783⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1461,Z6892,Z1461,Z1461⟩,(R u52 (R u36 Z2674 36) 52),Z4977⟩,⟨⟨(R Z704 u94 94),Z5964,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7843,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R u121 Z2956 121),Z5190⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6208,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u7 Z1993 7),Z3388,Z5388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1248 57),Z6587,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2412,Z3876⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5815 u63 63) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u62 Z1518 62),Z7261,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2743 u54 54),Z5025⟩,⟨⟨(R (R Z783 u12 12) u15 15),Z6006,(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,(R u52 (R u36 Z1824 36) 52),(R u126 (R u121 Z2998 121) 126),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z982,Z6296,Z982,Z982⟩,(R u57 Z2095 57),Z3472,Z5418⟩⟩,⟨⟨⟨Z267,Z5648,Z267,Z267⟩,⟨(R (R Z1340 u92 92) u94 94),Z6636,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R Z2504 u128 128),Z4457⟩,⟨⟨(R u76 Z583 76),(R (R Z5846 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1608,Z7601,Z1608,Z1608⟩,Z2828,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6067,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1885,(R u62 (R u57 Z3130 57) 62),Z5310⟩,⟨⟨Z1027,Z6368,Z1027,Z1027⟩,Z2196,Z3583,Z5466⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5745,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1392 u92 92),Z6757,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2632,Z4939⟩,⟨⟨(R u79 Z628 79),Z5866,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1689 65),Z7772,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2930 u88 88) u116 116) u128 128),(R (R Z5126 u63 63) u127 127)⟩,⟨⟨Z907,(R Z6128 u88 88),Z907,Z907⟩,Z1959,Z3326,Z5343⟩,⟨⟨Z1077,Z6432,Z1077,Z1077⟩,Z2245,Z3713,(R (R Z5508 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5580 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z6514 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2318 u46 46),Z3808⟩,⟨⟨Z476,Z5786,Z476,Z476⟩,⟨Z1472,Z7006,Z1472,Z1472⟩,(R u52 Z2679 52),(R Z4983 u109 109)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5974,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R (R Z1764 u100 100) u114 114),(R u121 Z2960 121),(R Z5200 u109 109)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6232,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2030,Z3425,(R Z5397 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5625 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1271 121),Z6602,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2454,Z3881⟩,⟨⟨(R Z519 u15 15),(R (R Z5824 u109 109) u114 114),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1554,Z7298,Z1554,Z1554⟩,Z2766,(R Z5032 u109 109)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z6018,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,(R u52 (R u36 Z1828 36) 52),(R u121 Z3048 121),(R Z5277 u109 109)⟩,⟨⟨(R u28 Z987 28),Z6316,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2123 121),Z3503,Z5429⟩⟩,⟨⟨⟨Z291,(R (R Z5652 u63 63) u127 127),Z291,Z291⟩,⟨(R u28 Z1349 28),Z6652,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2512 57),Z4914⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z5851 u63 63) u127 127),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1614,Z7613,Z1614,Z1614⟩,(R (R Z2872 u103 103) u127 127),Z5073⟩,⟨⟨Z859,Z6076,Z859,Z859⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5318⟩,⟨⟨Z1046,Z6382,Z1046,Z1046⟩,Z2217,Z3609,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5752 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1398 28),Z6813,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2659,Z4945⟩,⟨⟨Z654,(R (R Z5871 u63 63) u127 127),Z654,Z654⟩,⟨(R u65 Z1698 65),Z7779,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2943 57),Z5158⟩,⟨⟨(R Z915 u114 114),Z6168,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1965,Z3352,Z5348⟩,⟨⟨(R Z1098 u54 54),(R Z6452 u88 88),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u36 Z2253 36),Z3737,Z5519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19312 ok19312)
