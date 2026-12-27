import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33850 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 123159530176596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295801989) (lf 8191210134026410508308) (lf 14295801989) (lf 14295801989)) (lf 128108608413863)) (node (node (lf 80999653353768227677749252) (lf 1106046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292772) (lf 918839885556187200) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989769868) (lf 909828290133966874) (lf 990906280989769868) (lf 990906280989769868)) (lf 1728691)) (node (node (lf 14161191059) (lf 1008892084880998428) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 7231790286609372577804) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352199) (lf 936849888569327652) (lf 14564352199) (lf 14564352199)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 116559775957036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691405495) (lf 7674755338759085572108) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 909831590682116158) (lf 14832803997) (lf 14832803997)) (lf 3277119))) (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 801734203301724323) (lf 8264979114614571089974) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 48933703852103) (lf 7453178242589612261398) (lf 48933703852103) (lf 48933703852103)) (lf 8121032745)) (node (node (lf 253969) (lf 105562176553024) (lf 253969) (lf 253969)) (node (lf 846771849111306380) (lf 116556688949320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966989007) (lf 6125057710773940551712) (lf 14966989007) (lf 14966989007)) (lf 2023607)) (node (node (lf 116558702747794) (lf 1008900880973791272) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015642742935) (lf 6125012663782550487052) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878626533526) (lf 936849888703545382) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162391)) (node (node (lf 121506840682637) (lf 9150449846254446313516) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 8559964871516177481748) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 1044946176573243466) (lf 15101321375) (lf 15101321375)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8043699250522946633782) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175202411205714526218) (lf 855785094336987158) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7449927727)) (node (node (lf 1695883) (lf 1035951068658057312) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 666609718516678668) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751244) (lf 972878685319921696) (lf 123159329751244) (lf 123159329751244)) (lf 1153058410315055288)) (node (node (lf 270357) (lf 864791188308672552) (lf 270357) (lf 270357)) (node (lf 1531963) (lf 7969714092754625363980) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 8560289140584953397286) (lf 15101272277) (lf 15101272277)) (lf 3440925)) (node (node (lf 6375596059) (lf 12214845494) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 8560009907512451268628) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 7969885260326791331908) (lf 123710025113761) (lf 123710025113761)) (lf 3342673))) (node (node (node (lf 598021) (lf 1008900880973791243) (lf 598021) (lf 598021)) (node (lf 10994520702001000833034) (lf 9150449853951027707962) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 42336231399437) (lf 7969930271034297679894) (lf 42336231399437) (lf 42336231399437)) (lf 1657385143260479536)) (node (node (lf 5436088337) (lf 119857237147676) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 936845487771353136) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 8191291205416773091360) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102)) (node (node (lf 102814874558611) (lf 1035933474257109032) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 828759097855049740) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 999900284157935664) (lf 122610245066907) (lf 122610245066907)) (lf 3244331)) (node (node (lf 53328528793629) (lf 136352327729216) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 7969759133148945661972) (lf 13624713411) (lf 13624713411)) (node (lf 1900740) (lf 8781650087062056714310) (lf 1900740) (lf 1900740)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3424633) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 123159932829786) (lf 1335331) (lf 1335331)) (node (lf 1468216364308684866) (lf 7674737328758622568468) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 135805189808295)) (node (node (lf 95118293082253) (lf 100064618414134) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 954868682575216704) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 7674701303260138422298) (lf 5436465227) (lf 5436465227)) (lf 2023543)) (node (node (lf 12013756563) (lf 954848891365916700) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 7969660049559096819724) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967054487) (lf 7969930278730879074340) (lf 14967054487) (lf 14967054487)) (lf 3326217)) (node (node (lf 88521223397525) (lf 11543756844) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 8781559983183671934988) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034767) (lf 891820490707484740) (lf 53332690034767) (lf 53332690034767)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 864791188845625398) (lf 11611185285) (lf 11611185285)) (node (lf 7047028807) (lf 7674566193072293806102) (lf 7047028807) (lf 7047028807)) (lf 16644907238)) (node (node (lf 647179) (lf 112155286896651) (lf 647179) (lf 647179)) (node (lf 3288719399) (lf 136347898544200) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 828753601639006240) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583256)) (node (node (lf 1237015) (lf 12214255656) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 7305604284502109274124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 1071957877524906022) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293463)) (node (node (lf 8117288054694580748428) (lf 7822338316140471222316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421873) (lf 7453178241490100633620) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 1071971072872398928) (lf 1843297) (lf 1843297)) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1105960) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 954863185017077814) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 972878684648833046) (lf 13893214411) (lf 13893214411)) (lf 16040911023)) (node (node (lf 1433759) (lf 10469310492) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 936825696159399948) (lf 12819226791) (lf 12819226791)) (node (lf 123159329751184) (lf 7674701306558673305632) (lf 123159329751184) (lf 123159329751184)) (lf 1007675)) (node (node (lf 1261056276323024916) (lf 1116992771199516712) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11585104751532957843482) (lf 8560027917512914272268) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007636) (lf 891813892698193962) (lf 136354476007636) (lf 136354476007636)) (lf 3178785)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 7969732111551181389844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 7969930296323065118788) (lf 123709890896033) (lf 123709890896033)) (lf 3490133))) (node (node (node (lf 1188989886728896516) (lf 12885426187) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11611234467) (lf 918836587021303866) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386380) (lf 6051252716781923729434) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 974965)) (node (node (lf 14026940557) (lf 10470015004) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 118759604838488) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308434414017740820) (lf 7305658340891777351716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 141303889002688)) (node (node (lf 120409073901723) (lf 8456306728) (lf 120409073901723) (lf 120409073901723)) (node (lf 12684992669) (lf 882806691430170636) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 7674701315354766327856) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506477)) (node (node (lf 53328528777233) (lf 14630469704) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 8560081965106489327636) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 8191327260602071187536) (lf 1892455) (lf 1892455)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 136354475212896) (lf 3422904355) (lf 3422904355)) (node (lf 1468229558850871362) (lf 7969903248337021779988) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1108013067185733798)) (node (node (lf 112710479093893) (lf 1116992772206690358) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059277) (lf 1008911878103760960) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 7969885237237047148570) (lf 5302214727) (lf 5302214727)) (lf 8523800679)) (node (node (lf 1946329107) (lf 11543085096) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091735) (lf 5682272791614206427148) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 7305703377987562766374) (lf 14967005383) (lf 14967005383)) (lf 3260685)) (node (node (lf 86322065875085) (lf 7822239236948668891180) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327646) (lf 5903633724897170210836) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12913153249393756454942) (lf 1044942878038360132) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522881))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 56628540153895) (lf 8265006136212335362102) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028805) (lf 6493992586751244533782) (lf 7047028805) (lf 7047028805)) (lf 15973564586)) (node (node (lf 9961593105864873607178) (lf 9060728904) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 4228243499) (lf 1008918475173527628) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 828759099197227040) (lf 1712209) (lf 1712209)) (lf 136905775456473)) (node (node (lf 12282224791) (lf 13690830888) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 8191048000041778364428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 7969876236634862157862) (lf 6510288981) (lf 6510288981)) (lf 3162395)) (node (node (lf 8117414157133615890572) (lf 102266795671606) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744825) (lf 6493974571253223391252) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457315872) (lf 1044957171689521246) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342667))) (node (node (node (lf 13221601413) (lf 100059182333963) (lf 13221601413) (lf 13221601413)) (node (lf 3288670247) (lf 1035927978309894198) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 7674701301061115166742) (lf 120410416439491) (lf 120410416439491)) (lf 7449944145)) (node (node (lf 1187857) (lf 94568469331996) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 909811794976522266) (lf 26941189365801) (lf 26941189365801)) (node (lf 1745107) (lf 7674728328156437577760) (lf 1745107) (lf 1745107)) (lf 2105533)) (node (node (lf 50031738724379) (lf 918836583665713192) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911211163) (lf 7453232280287582666764) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696389844703002650) (lf 999900283755282474) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162407)) (node (node (lf 10671579287) (lf 136351925076026) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 7231871355800711905300) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 8560289157077627813956) (lf 141302345375905) (lf 141302345375905)) (lf 3490139))) (node (node (node (lf 352267) (lf 13690830859) (lf 352267) (lf 352267)) (node (lf 12550758563) (lf 1008908579568877626) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 7969714100451206758426) (lf 121509793849541) (lf 121509793849541)) (lf 974931)) (node (node (lf 936845490254913676) (lf 8264979100320919928860) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3959873587) (lf 5682263784414951669772) (lf 3959873587) (lf 3959873587)) (node (lf 121510599237829) (lf 828755800930730020) (lf 121510599237829) (lf 121510599237829)) (lf 3252619)) (node (node (lf 8043618172539944263818) (lf 1117012562409111592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738356244511) (lf 972878683977744396) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 7969876242132420296752) (lf 15101305051) (lf 15101305051)) (lf 3424567)) (node (node (lf 87046201075363972919820304) (lf 1032264) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 909828289731313684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 8781695128555888640080) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 16644030584) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177349128326) (lf 8781587009179482718228) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7047274569)) (node (node (lf 7527046280383705464964) (lf 918836587893719098) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 981896874993221704) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 8560226083593100328986) (lf 7449731143) (lf 7449731143)) (lf 2040055)) (node (node (lf 117108525670547) (lf 94562832187432) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 828744804203675660) (lf 135802102669463) (lf 135802102669463)) (node (lf 14966907031) (lf 855785095410728998) (lf 14966907031) (lf 14966907031)) (lf 3244303)) (node (node (lf 88521223348365) (lf 837764097147093036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 7231799298206673846292) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 999907981276201030) (lf 15101321435) (lf 15101321435)) (lf 3227973))) (node (node (node (lf 106501) (lf 10470121500) (lf 106501) (lf 106501)) (node (lf 10847144912193109426215) (lf 918834384642572342) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7047159881) (lf 8191102048734865047574) (lf 7047159881) (lf 7047159881)) (lf 892973)) (node (node (lf 1433745) (lf 112158642372619) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 1117009264277127252) (lf 7449600047) (lf 7449600047)) (node (lf 6510223433) (lf 882806692772347936) (lf 6510223433) (lf 6510223433)) (lf 141303956054201)) (node (node (lf 5972877333) (lf 15435874344) (lf 5972877333) (lf 5972877333)) (node (lf 136352328261814) (lf 6272613637970259607564) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769417) (lf 8560181054193896308774) (lf 66526963769417) (lf 66526963769417)) (lf 3293467)) (node (node (lf 4228128799) (lf 116560447045686) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 7305631310497920057364) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025212065) (lf 7969885257028256448574) (lf 123710025212065) (lf 123710025212065)) (lf 3490125))) (node (node (node (lf 1237127) (lf 123151745089547) (lf 1237127) (lf 1237127)) (node (lf 7046832169) (lf 7822284280641524072506) (lf 7046832169) (lf 7046832169)) (node (lf 8043708269824413548682) (lf 8560172038198548529174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315726385)) (node (node (lf 270353) (lf 105563585773596) (lf 270353) (lf 270353)) (node (lf 4362477613) (lf 909815093511405600) (lf 4362477613) (lf 4362477613)) (node (lf 1794259) (lf 7969885240535582031904) (lf 1794259) (lf 1794259)) (lf 69826438225983)) (node (node (lf 85232590957989897410068490) (lf 102263037575208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 7305676342096147333132) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350171) (lf 891813893100847152) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 14966579351) (lf 116561118134336) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 7969741118750436147220) (lf 6644342851) (lf 6644342851)) (node (lf 9445746397716005126304) (lf 8781587036667273412678) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244383))) (node (node (node (lf 1400971) (lf 14630469643) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1008911876090298432) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 7969759136447480545306) (lf 121510062301325) (lf 121510062301325)) (lf 679987)) (node (node (lf 1812127763) (lf 7822284264148849655836) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 6272559594774731063308) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217476) (lf 7969786163542802956324) (lf 990910679573217476) (lf 990910679573217476)) (lf 3449251)) (node (node (lf 18143888236565) (lf 136347898544168) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216705591) (lf 7969849200743446724620) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 8560226095687728234544) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 106113677893777) (lf 126457528238156) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295802051) (lf 1044936278552674324) (lf 14295802051) (lf 14295802051)) (lf 131407277777095) (lf 3441009))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 126458065109076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 954875284410613892) (lf 8560145015501272629268) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805726941383)) (node (node (lf 81000833945388945089052676) (lf 1032203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532859376786292748) (lf 8043735284817523802176) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990904631520952460) (lf 936849887898239002) (lf 990904631520952460) (lf 990904631520952460)) (lf 16510501042)) (node (node (lf 10403111059) (lf 85770363273244) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 7305577262904345001996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 972878685588357156) (lf 14564352151) (lf 14564352151)) (lf 3178761)) (node (node (lf 1279039888305635340) (lf 119858310889516) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405487) (lf 7969903243938975268876) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 936853188446388286) (lf 14832738461) (lf 14832738461)) (lf 3309887))) (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 8486340043499488362550) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 7969687076654419230742) (lf 57729796874311) (lf 57729796874311)) (lf 7047028777)) (node (node (lf 647185) (lf 918839882200645643) (lf 647185) (lf 647185)) (node (lf 846773498580074636) (lf 119855223881800) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 6493992592248802672672) (lf 16040730831) (lf 16040730831)) (lf 2039929)) (node (node (lf 116558232961156) (lf 1035922479140667432) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802505322663) (lf 6272586616372495335436) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621060246) (lf 972878685722574886) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211543)) (node (node (lf 103914386137229) (lf 864785694911365164) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 6051225691885624573972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070927) (lf 972891881070067792) (lf 14967070927) (lf 14967070927)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 8265060179407863906358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500821782538) (lf 882806692101259286) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 8523735087)) (node (node (lf 1302663) (lf 1117015861950873696) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 666609718919331852) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 999900283084193824) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1121531562716496056)) (node (node (lf 5972959253) (lf 100060390408232) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 6125057699778824273932) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 8781650069469870669862) (lf 16711885013) (lf 16711885013)) (lf 3473693)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 6125057704176870785044) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 8560181070686570725444) (lf 141302345490593) (lf 141302345490593)) (lf 3375445))) (node (node (node (lf 335889) (lf 1116987274916986924) (lf 335889) (lf 335889)) (node (lf 10994520702000933650442) (lf 954865381221662778) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388872717) (lf 8191291199919214952470) (lf 44535388872717) (lf 44535388872717)) (lf 1657385143260282928)) (node (node (lf 5436219409) (lf 123155772080156) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 104465953628222) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 8560226086891635212320) (lf 1744981) (lf 1744981)) (lf 17249018081)) (node (node (lf 120407060603027) (lf 1116998268757737512) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 7453277316283856453644) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 1044936280431722544) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 4362346527) (lf 12885934144) (lf 4362346527) (lf 4362346527)) (node (lf 14161584323) (lf 828759098391920660) (lf 14161584323) (lf 14161584323)) (node (lf 1900708) (lf 7969930299621600002122) (lf 1900708) (lf 1900708)) (lf 3408225)))) (node (node (node (node (lf 286731) (lf 3449251) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 136354072559706) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106405347394) (lf 7969885233938512265236) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1108016365787996358)) (node (node (lf 112710479126669) (lf 1008906381149601846) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 9150566950839874437184) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7969849208440028119066) (lf 5436465223) (lf 5436465223)) (lf 8523817079)) (node (node (lf 14161240211) (lf 8486511165991677591580) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 8191020978444014092300) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667271) (lf 828755801064947750) (lf 16577667271) (lf 16577667271)) (lf 3178765)) (node (node (lf 88521223397517) (lf 6863008545114027376684) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 7969930265536739541004) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701915) (lf 936856486981271620) (lf 69825498701915) (lf 69825498701915)) (lf 3440961))) (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 7527136373262611120182) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852101) (lf 7969714098252183502870) (lf 48933703852101) (lf 48933703852101)) (lf 16040681643)) (node (node (lf 385055) (lf 123154362794056) (lf 385055) (lf 385055)) (node (lf 4228259887) (lf 954875279644983372) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7674593220167616217120) (lf 14966972615) (lf 14966972615)) (lf 1693419988130267224)) (node (node (lf 3691241495) (lf 12482723880) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 7453178237092054122508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8560145025396877279270) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 8117414157133615939732) (lf 8265060173910305767468) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421857) (lf 7969687075554907602964) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018385) (lf 999917876880851032) (lf 53332690018385) (lf 53332690018385)) (lf 3162443))) (node (node (node (lf 4630814725) (lf 327691) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150566945342316298294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 999900282413105174) (lf 120410282221763) (lf 120410282221763)) (lf 131407076245678)) (node (node (lf 1695903) (lf 864776894657396764) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 909808496441638932) (lf 16040452263) (lf 16040452263)) (node (lf 123159329734800) (lf 7969849211738563002400) (lf 123159329734800) (lf 123159329734800)) (lf 1007725)) (node (node (lf 1269787) (lf 100064014286888) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 6272640659568023879692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1794139) (lf 909828291207708714) (lf 1794139) (lf 1794139)) (lf 3277089)) (node (node (lf 10805829783) (lf 119859250413626) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 8191093040436098662420) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441489) (lf 8191291225207982391364) (lf 141302345441489) (lf 141302345441489)) (lf 3359067))) (node (node (node (lf 1138699) (lf 1105992) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 8265096210403906191418) (lf 12550774955) (lf 12550774955)) (node (lf 12249124497688531337228) (lf 6125039693076896153626) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 958547)) (node (node (lf 11879587985) (lf 7822239228152575868956) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 1044949470611832912) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486509076) (lf 7674593222366639472676) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3187075)) (node (node (lf 120409073868947) (lf 1008918473160097832) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 891813890684928012) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253801626) (lf 8560145030894435418160) (lf 999920078253801626) (lf 999920078253801626)) (lf 3178801)) (node (node (lf 53330676293661) (lf 15033172040) (lf 53330676293661) (lf 53330676293661)) (node (lf 945866985711370435) (lf 855785094202769428) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 61029942616135) (lf 8560262142076933308496) (lf 61029942616135) (lf 61029942616135)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 15033417824) (lf 6644129827) (lf 6644129827)) (node (lf 13893165251) (lf 7969930269934786052116) (lf 13893165251) (lf 13893165251)) (lf 1108016365720617126)) (node (node (lf 112711552966797) (lf 102263641669690) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 1035933475868033088) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 7674755346455666966554) (lf 6375989323) (lf 6375989323)) (lf 8523800631)) (node (node (lf 46731190509587) (lf 819749693805658152) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505339063) (lf 6051207673089068548108) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967005335) (lf 7674638259462424887334) (lf 14967005335) (lf 14967005335)) (lf 3326221)) (node (node (lf 103914386186389) (lf 819749698637578284) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144299262110) (lf 6124994653782087483412) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424664121374) (lf 1071964475802632260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567))) (node (node (node (lf 1597603) (lf 9060024331) (lf 1597603) (lf 1597603)) (node (lf 10846928735012546469922) (lf 8486367065097252634678) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57730333810761) (lf 828753600967917590) (lf 57730333810761) (lf 57730333810761)) (lf 1654954)) (node (node (lf 1187979) (lf 981896874993221643) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1117004866230616140) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 7969786161343779700768) (lf 53331750395977) (lf 53331750395977)) (lf 136905775456441)) (node (node (lf 819742003734659206) (lf 14227767336) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 8781343810401557757964) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426865737) (lf 7674737338654227218470) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 828750302298767380) (lf 106115691323553) (lf 106115691323553)) (node (lf 1585320401457250336) (lf 7305793463174249873470) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375437))) (node (node (node (lf 11074183301) (lf 9060286504) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 1116992771602710582) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 7969849206241004863510) (lf 13893198019) (lf 13893198019)) (lf 7449944113)) (node (node (lf 139277) (lf 7822194192156302082076) (lf 139277) (lf 139277)) (node (lf 3288719401) (lf 792721503199559712) (lf 3288719401) (lf 3288719401)) (node (lf 14698586323) (lf 7969876233336327274528) (lf 14698586323) (lf 14698586323)) (lf 1810621)) (node (node (lf 50031738740763) (lf 954865381221548072) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816351084699) (lf 8560036924712169029644) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844702937114) (lf 7969930282029413957674) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211559)) (node (node (lf 12819095707) (lf 12483280954) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 7305658332095684329492) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 7969930297422576746566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539291))) (node (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 6862972516324592599178) (lf 1035930177333149754) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 7969732114849716273178) (lf 112713566560397) (lf 112713566560397)) (lf 974899)) (node (node (lf 1204243) (lf 9150422815860589019164) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 5903624713299868942348) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237781) (lf 7969759141945038684196) (lf 121510599237781) (lf 121510599237781)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 119855223881768) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823350956091) (lf 999900281742016524) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 7969903263730184568880) (lf 14832853205) (lf 14832853205)) (lf 3522871)) (node (node (lf 106113677910173) (lf 116561923440716) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953832472922519257092) (lf 936849887495585812) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 8781695132953935151192) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 837769591081353270) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 8191327227616722354196) (lf 44535120453701) (lf 44535120453701)) (lf 7047274537)) (node (node (lf 7527046286980976582794) (lf 954865381221548043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 846773498580123812) (lf 1117004865827602504) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 8781587012478017601562) (lf 7449862223) (lf 7449862223)) (lf 16712130743)) (node (node (lf 117108525670533) (lf 918828887084204072) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 7453160222693544607756) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716375) (lf 882806693175001126) (lf 16577716375) (lf 16577716375)) (lf 3260687)) (node (node (lf 103914654638229) (lf 864785691287486508) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356162593) (lf 7305586274501646270484) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025195727) (lf 1044943977549987910) (lf 123710025195727) (lf 123710025195727)) (lf 3342661))) (node (node (node (lf 172037) (lf 819740897712504843) (lf 172037) (lf 172037)) (node (lf 10847144912193109418018) (lf 1008906378532159542) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754527527676485877828) (lf 6494019608349008805910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315497005)) (node (node (lf 1695889) (lf 116556688949259) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 9150621008329054142554) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 891813892027105312) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 136904835801273)) (node (node (lf 270359) (lf 16643981352) (lf 270359) (lf 270359)) (node (lf 16644513974) (lf 6493974566855176880140) (lf 16644513974) (lf 16644513974)) (node (lf 6510288969) (lf 7969930279830390702118) (lf 6510288969) (lf 6510288969)) (lf 3326235)) (node (node (lf 6375612447) (lf 119858981978166) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 7674566191972782178324) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179345) (lf 7969930293024530235454) (lf 123710025179345) (lf 123710025179345)) (lf 3178833))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8043645209526441345082) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 7674737329858134196246) (lf 1679437) (lf 1679437)) (lf 7315529777)) (node (node (lf 401425) (lf 10469572636) (lf 401425) (lf 401425)) (node (lf 4362477609) (lf 936838890701586468) (lf 4362477609) (lf 4362477609)) (node (lf 1728707) (lf 8560181050895361425440) (lf 1728707) (lf 1728707)) (lf 14093884496544902529118)) (node (node (lf 87421711769747) (lf 954868679756480552) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 7453250294686092181516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 121510733439179) (lf 909828291610361904) (lf 121510733439179) (lf 121510733439179)) (lf 3326247)) (node (node (lf 14966841503) (lf 119859653066816) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8191102047635353419796) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397715736690848) (lf 8191327255104513048646) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3277151))) (node (node (node (lf 1663115) (lf 15435874315) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1116998268757803072) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 828759098794573850) (lf 121509793800333) (lf 121509793800333)) (lf 111830139851395718072385586)) (node (node (lf 10134659219) (lf 9150449837458353291292) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 6493920523659648335884) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217428) (lf 8560081973902582349860) (lf 990910679573217428) (lf 990910679573217428)) (lf 3482023)) (node (node (lf 18143888236557) (lf 105564659515436) (lf 18143888236557) (lf 18143888236557)) (node (lf 96111964126363120197550110) (lf 7453376395475658784780) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 8560262124484747264048) (lf 15101305037) (lf 15101305037)) (lf 3506491)) (node (node (lf 123705863938193) (lf 136353133035596) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 1071957876316946452) (lf 14295867589) (lf 14295867589)) (lf 131407277777063) (lf 3457393))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (node (lf 1008911880453079184) (lf 136353669906516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 7674728321559367811092) (lf 1630279) (lf 1630279)) (lf 135805726941351)) (node (node (lf 81000834017446539126980612) (lf 1138814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532857727317475340) (lf 8265096213702441074752) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280989720716) (lf 972878684917268506) (lf 990906280989720716) (lf 990906280989720716)) (lf 991349)) (node (node (lf 12013723795) (lf 7822338307344378200092) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 7453151215494289850380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054535) (lf 1044936279626416164) (lf 14967054535) (lf 14967054535)) (lf 3211529)) (node (node (lf 1279038238836817932) (lf 123156845821996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 8191264172823892541452) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265136760400524181660) (lf 972881985465417790) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 9150422830154240180278) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5436416071) (lf 828750302432985110) (lf 5436416071) (lf 5436416071)) (lf 66527500509225)) (node (node (lf 253963) (lf 981890277923356683) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1117015860944044104) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 7969732118148251156512) (lf 13893198023) (lf 13893198023)) (lf 13872496543863466164312)) (node (node (lf 954848892909928580) (lf 1116987273641295912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322647) (lf 828747003226963980) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004269683425430) (lf 999900283486847014) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227927)) (node (node (lf 121506572181645) (lf 918828887084433452) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 6125012668180596998164) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 999913478834339920) (lf 14967070879) (lf 14967070879)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 1008892084880637963) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 918834387998048310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 891813891356016662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13503584176538181550126)) (node (node (lf 1433735) (lf 123153758814219) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 909804098395127820) (lf 12819226795) (lf 12819226795)) (node (lf 114912791199888) (lf 1044936279357980704) (lf 114912791199888) (lf 114912791199888)) (lf 1040507)) (node (node (lf 729109) (lf 954863182198259752) (lf 729109) (lf 729109)) (node (lf 11585104751532957909034) (lf 828752500785184780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711950553) (lf 828759099868315690) (lf 16711950553) (lf 16711950553)) (lf 3490077)) (node (node (lf 6375596055) (lf 12482838586) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 6493992585651732906004) (lf 141300197630113) (lf 141300197630113)) (node (lf 123709890961617) (lf 7674755369545411149892) (lf 123709890961617) (lf 123709890961617)) (lf 3391829))) (node (node (node (lf 598033) (lf 12214255627) (lf 598033) (lf 598033)) (node (lf 11745468587) (lf 1008908577555415098) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 8560226081394077073430) (lf 59928820162573) (lf 59928820162573)) (lf 1657385142991847472)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (node (lf 105564995961004) (lf 104465953677374) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623812) (lf 6494001601647080685604) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17249018049)) (node (node (lf 120409073885339) (lf 105561572507688) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559213) (lf 7969786150348663422988) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 1071957878195994672) (lf 120410684874907) (lf 120410684874907)) (lf 3391789)) (node (node (lf 4362346525) (lf 13690830920) (lf 4362346525) (lf 4362346525)) (node (lf 13624729795) (lf 7674638249566820237332) (lf 13624729795) (lf 13624729795)) (node (lf 15570862244) (lf 8560226109981379395658) (lf 15570862244) (lf 15570862244)) (lf 3440993)))) (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 14630764634) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558448218178) (lf 8191246162823429537812) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1108016365787996326)) (node (node (lf 112711552868493) (lf 1008906378532012043) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915460059301) (lf 981890280339488832) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 7674728324857902694426) (lf 6376005711) (lf 6376005711)) (lf 8121147495)) (node (node (lf 7748434236364146507923) (lf 9150593952646429409308) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8559955859918876213260) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564253847) (lf 828759099599880230) (lf 14564253847) (lf 14564253847)) (lf 3195149)) (node (node (lf 103914654638235) (lf 7084369473998944649260) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 8560262104693537964044) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034719) (lf 972885284000301124) (lf 53332690034719) (lf 53332690034719)) (lf 3473729))) (node (node (node (lf 1597579) (lf 3473791) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 8560009908611962896406) (lf 5436416069) (lf 5436416069)) (lf 1949898)) (node (node (lf 647199) (lf 126452897726536) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8486511192379956658252) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 7969741125347505913888) (lf 16040714439) (lf 16040714439)) (lf 141303956300009)) (node (node (lf 1252030385236402194) (lf 12885426216) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9076626847213796245654) (lf 7674539165976971395084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 7305793449980110340134) (lf 53332287332425) (lf 53332287332425)) (lf 3424537)) (node (node (lf 8117414157133615939724) (lf 9150503889449974857772) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389105) (lf 6051252713483388846100) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1044953873154637912) (lf 53332689952801) (lf 53332689952801)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 1138728) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 981884782781349942) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758980291) (lf 1044936278686892054) (lf 13758980291) (lf 13758980291)) (lf 7449976937)) (node (node (lf 1695919) (lf 1008892084880736284) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 909809595953266710) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 8560145022098342395936) (lf 1728595) (lf 1728595)) (lf 208915397509228)) (node (node (lf 32437673631771) (lf 864793387331960872) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276715) (lf 828753600296828940) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 936849888971980842) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 6494001592850987663380) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 8560226106682844512324) (lf 123709622460577) (lf 123709622460577)) (lf 3391835))) (node (node (node (lf 106507) (lf 589835) (lf 106507) (lf 106507)) (node (lf 102816082649251) (lf 954865384040333370) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082885) (lf 828750302701420570) (lf 114912724082885) (lf 114912724082885)) (lf 958515)) (node (node (lf 14027071633) (lf 8264961085922410414108) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 1044949471014486096) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530389) (lf 7969741127546529169444) (lf 119311307530389) (lf 119311307530389)) (lf 3195139)) (node (node (lf 6862900449933387776138) (lf 112158642372648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 909828289194442764) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 7305793455477668479024) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211569)) (node (node (lf 4362346513) (lf 15435874376) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 882806691967041556) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 8781623070961850581072) (lf 61029942616103) (lf 61029942616103)) (lf 3539297)))) (node (node (node (node (lf 9518817198302440800260) (lf 3219847) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11208532131) (lf 136354877866086) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 8191291198819703324692) (lf 15503777987) (lf 15503777987)) (lf 1908841)) (node (node (lf 6346382602072256233604) (lf 918836587625283642) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 1116998269160849472) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7969903251635556663322) (lf 7449731147) (lf 7449731147)) (lf 7986798647)) (node (node (lf 5704491029) (lf 837764092583575592) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 6272568601973985820684) (lf 101717107859607) (lf 101717107859607)) (node (lf 14161600663) (lf 7969786164642314584102) (lf 14161600663) (lf 14161600663)) (lf 3162383)) (node (node (lf 121506572230805) (lf 7084387488397454164012) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144030826654) (lf 6493929535256949604372) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913288357932668928030) (lf 936857586492899398) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 10470088732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794660253730) (lf 9150449851752004452406) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5973352521) (lf 7674593214670058078230) (lf 5973352521) (lf 5973352521)) (lf 15973564586)) (node (node (lf 1187975) (lf 1008918473160097803) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 981901275455766612) (lf 4228243495) (lf 4228243495)) (node (lf 5436448841) (lf 8560081971703559094304) (lf 5436448841) (lf 5436448841)) (lf 141303956185305)) (node (node (lf 2214780949) (lf 14630469672) (lf 2214780949) (lf 2214780949)) (node (lf 12886417590) (lf 6051252709085342334988) (lf 12886417590) (lf 12886417590)) (node (lf 5973385289) (lf 7969885243834116915238) (lf 5973385289) (lf 5973385289)) (lf 3244315)) (node (node (lf 2214846491) (lf 12214403126) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 7010483405318030360596) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401054597152) (lf 7969876249829001691198) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 116553870016523) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 864793387868880954) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 7305793441184017317910) (lf 14698537163) (lf 14698537163)) (lf 7449747505)) (node (node (lf 3288473613) (lf 100066027552796) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 792721503602212896) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 8560172043696106668064) (lf 14295916739) (lf 14295916739)) (lf 17181671612)) (node (node (lf 85231410240267290920763402) (lf 981886979388424232) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221098) (lf 8781397853597086302220) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765696388194831515674) (lf 855785096081817648) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3227943)) (node (node (lf 14966579355) (lf 12885491776) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 7453232284685629177876) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 8191291226307494019142) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3162463))) (node (node (node (lf 1155211) (lf 14227767307) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 1116994970625966138) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 828753601236353050) (lf 121510062301381) (lf 121510062301381)) (lf 1007699)) (node (node (lf 1543675923) (lf 837755301054070812) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 6051198665889813790732) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 828759099465662500) (lf 119311307415701) (lf 119311307415701)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 1117015860944044072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956087) (lf 1071957875780075532) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853197) (lf 7969930285327948841008) (lf 14832853197) (lf 14832853197)) (lf 3359035)) (node (node (lf 123705863954589) (lf 119860458373196) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111747289283) (lf 972878684514615316) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118569510) (lf 8781695136252470034526) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 7527109351664846848054) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964805) (lf 8781623037976501747732) (lf 48933166964805) (lf 48933166964805)) (lf 57731273269289)) (node (node (lf 7527046286980775231620) (lf 981886979388424203) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 112158642372680) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 8191327230915257237530) (lf 14027448523) (lf 14027448523)) (lf 2023655)) (node (node (lf 85771907383428) (lf 954857684640038952) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841239) (lf 5903651734897633214476) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577519767) (lf 891813892429758502) (lf 16577519767) (lf 16577519767)) (lf 3293455)) (node (node (lf 121506840682645) (lf 8265006130714777223212) (lf 121506840682645) (lf 121506840682645)) (node (lf 175926223028272) (lf 7674521155976508391444) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 1071965575314260038) (lf 123710025195679) (lf 123710025195679)) (lf 3162439))) (node (node (node (lf 303109) (lf 837755296490422283) (lf 303109) (lf 303109)) (node (lf 100617059360931) (lf 100064014434358) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 828759098526138390) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 1302667) (lf 1008926169741606923) (lf 1302667) (lf 1302667)) (node (lf 11879702695) (lf 1117012562812010586) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 909828290536620064) (lf 123709085573325) (lf 123709085573325)) (lf 1153058410315186392)) (node (node (lf 5972959255) (lf 1032232) (lf 5972959255) (lf 5972959255)) (node (lf 136352328261814) (lf 828750301761896460) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120967257) (lf 8560226090190170095654) (lf 8120967257) (lf 8120967257)) (lf 3375389)) (node (node (lf 2080595991) (lf 123157516910646) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 7969714097152671875092) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490649) (lf 8560226103384309628990) (lf 141302345490649) (lf 141302345490649)) (lf 3211601))) (node (node (node (lf 1630343) (lf 126453166161960) (lf 1630343) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 8265006138411358617658) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 8191246163922941165590) (lf 44535388921925) (lf 44535388921925)) (lf 7047094321)) (node (node (lf 663569) (lf 112160655638556) (lf 663569) (lf 663569)) (node (lf 91880723694654925561987088) (lf 101166881873968) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728659) (lf 7969903254934091546656) (lf 1728659) (lf 1728659)) (lf 14093884496544902529086)) (node (node (lf 102815008792731) (lf 981890277923356712) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 7969759128750899150860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439131) (lf 936849889374634032) (lf 121510733439131) (lf 121510733439131)) (lf 3162411)) (node (node (lf 1318945) (lf 123158187999296) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 8560036929110215540756) (lf 5570617411) (lf 5570617411)) (node (lf 9445746396616225063072) (lf 8560262136579375169606) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3318163))) (node (node (node (lf 1155085) (lf 16643981323) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 105561572573248) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 7674638252865355120666) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023635)) (node (node (lf 10403094675) (lf 864776898818342940) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 828743704692031500) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 972894631594852500) (lf 855785095276511268) (lf 972894631594852500) (lf 972894631594852500)) (lf 3514795)) (node (node (lf 15944730714125) (lf 11543314476) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 8560181039900245147660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 8781623053369664536624) (lf 15101304989) (lf 15101304989)) (lf 3522875)) (node (node (lf 123708011454621) (lf 13691240524) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 7674701299961603538964) (lf 117111747289221) (lf 117111747289221)) (lf 135805324288199) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (node (lf 1008911880453062800) (lf 14228111444) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630151028807) (lf 7969876226739257507860) (lf 56630151028807) (lf 56630151028807)) (lf 131407143297191)) (node (node (lf 86321394720901) (lf 837769590141796363) (lf 86321394720901) (lf 86321394720901)) (node (lf 11068532859376786243596) (lf 9150539929242110165056) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 1044936278955327514) (lf 1695823) (lf 1695823)) (lf 958549)) (node (node (lf 14161207443) (lf 8265096193911231774748) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 7674512144379207122956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716441) (lf 1071957877390688292) (lf 16577716441) (lf 16577716441)) (lf 3227913)) (node (node (lf 1279039888305586188) (lf 136350985551916) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691372703) (lf 8560199054298754662412) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 1071961177267748926) (lf 1826911) (lf 1826911)) (lf 3375425))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 837769594705231926) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 7231844335302459260950) (lf 5973286983) (lf 5973286983)) (lf 16712016103)) (node (node (lf 385035) (lf 1008911876090232843) (lf 385035) (lf 385035)) (node (lf 3288719403) (lf 123153758814280) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 6494001599448057430048) (lf 14966972619) (lf 14966972619)) (lf 1693419988264583272)) (node (node (lf 116558702747780) (lf 94566456066088) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 7010456379322219577356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568620961942) (lf 1044936279760633894) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3277079)) (node (node (lf 6936696433977169445004) (lf 954857684640268332) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421881) (lf 828747003763834900) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 1044949475108126800) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 85770362912779) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 8043735279319965663286) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 936849887629803542) (lf 120410416455883) (lf 120410416455883)) (lf 16040911055)) (node (node (lf 1695879) (lf 136348502573176) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 909804098797781004) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322190992) (lf 1071957877122252832) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1007707)) (node (node (lf 729121) (lf 1035927976698888232) (lf 729121) (lf 729121)) (node (lf 11585104751532957909018) (lf 7969732107153134878732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930389) (lf 7969786166841337839658) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 6375858207) (lf 112162668904506) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 7674584206371291693076) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890961569) (lf 8560199085085080240196) (lf 123709890961569) (lf 123709890961569)) (lf 3424597))) (node (node (node (lf 598057) (lf 12482723851) (lf 598057) (lf 598057)) (node (lf 102815948431523) (lf 102263037689914) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 8560289131788860375062) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1657384043480219696)) (node (node (lf 11879456909) (lf 136349911810076) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 114361558327376) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486623764) (lf 828753601907441700) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17248821441)) (node (node (lf 120407194820755) (lf 136347495497768) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559197) (lf 855785093665898508) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 7231979457584931782704) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457325)) (node (node (lf 6509830173) (lf 14227767368) (lf 6509830173) (lf 6509830173)) (node (lf 14161600707) (lf 7969786154746709934100) (lf 14161600707) (lf 14161600707)) (node (lf 1605796) (lf 8781623067663315697738) (lf 1605796) (lf 1605796)) (lf 3473761)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 2886000675) (lf 126458870415456) (lf 2886000675) (lf 2886000675)) (node (lf 1468229558850879559) (lf 7674755343157132083220) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1071984270166769830)) (node (node (lf 95118293049477) (lf 1035927978913873974) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 9150593972437638709312) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8560172040397571784730) (lf 7449747535) (lf 7449747535)) (lf 8121147447)) (node (node (lf 1220629) (lf 1008892086894460956) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 8781316788803793485836) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667223) (lf 7010555472807673069606) (lf 16577667223) (lf 16577667223)) (lf 3244301)) (node (node (lf 121506840682651) (lf 7527091331768779194412) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144299327662) (lf 8781695091172493295628) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 999906881764573252) (lf 69825364451407) (lf 69825364451407)) (lf 3506497))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8043645207327418089526) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286981) (lf 6272631657866327261206) (lf 5973286981) (lf 5973286981)) (lf 1949866)) (node (node (lf 647215) (lf 136348502523976) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 828755800662294560) (lf 16040845519) (lf 16040845519)) (lf 141303956299961)) (node (node (lf 12282159251) (lf 589864) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 7969687071156861091852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 7674728331454972461094) (lf 66526963769429) (lf 66526963769429)) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 954857687458938924) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389089) (lf 6125039689778361270292) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457315920) (lf 1071975470918910040) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 100064618266664) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 1008906380545622070) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 1071957876451164182) (lf 14698520779) (lf 14698520779)) (lf 7449976881)) (node (node (lf 7600842271574581133446) (lf 85770363011100) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 765696606900404250) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7305793446681575456800) (lf 6107603027) (lf 6107603027)) (lf 2105565)) (node (node (lf 32437539397651) (lf 102259413696552) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015911276699) (lf 7305658327697637818380) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844703002698) (lf 972878685991010346) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227941)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 828753600833699860) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441441) (lf 8560262135479863541828) (lf 141302345441441) (lf 141302345441441)) (lf 3440987))) (node (node (node (lf 221195) (lf 1138760) (lf 221195) (lf 221195)) (node (lf 12550791339) (lf 981886981804605498) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082829) (lf 7674566195271317061658) (lf 114912724082829) (lf 114912724082829)) (lf 1007735)) (node (node (lf 14027202705) (lf 7822257242551085383708) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 5534689831825006821388) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 8560036937906308562980) (lf 117112149942421) (lf 117112149942421)) (lf 3219847)) (node (node (lf 8043492070650799079562) (lf 116556688949288) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356244535) (lf 936849886958714892) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 7674728336952530599984) (lf 999919527894007962) (lf 999919527894007962)) (lf 3359031)) (node (node (lf 6510092321) (lf 16643981384) (lf 6510092321) (lf 6510092321)) (node (lf 46734412161093) (lf 891813891221798932) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 8560289163674697580624) (lf 57731273252903) (lf 57731273252903)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 15436071014) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 8560226080294565445652) (lf 15503843527) (lf 15503843527)) (lf 8121032807)) (node (node (lf 7526974222789667537028) (lf 918836583665713163) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511117) (lf 954875276826345544) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 7969930273233320935450) (lf 6375989319) (lf 6375989319)) (lf 16712130791)) (node (node (lf 46731190509573) (lf 864785690750451752) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802102669479) (lf 6493929530858903093260) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716423) (lf 8560081975002093977638) (lf 16577716423) (lf 16577716423)) (lf 3211535)) (node (node (lf 121506572230797) (lf 7822257251347178405932) (lf 121506572230797) (lf 121506572230797)) (node (lf 860289795624386718) (lf 828744804740546580) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913288357382577569822) (lf 972886383511928902) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195205))) (node (node (node (lf 1089541) (lf 10469212171) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 864791192469504054) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7047094345) (lf 7969741119849947774998) (lf 7047094345) (lf 7047094345)) (lf 893005)) (node (node (lf 1302673) (lf 1117004866834595916) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1008922873220038740) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 855785095008075808) (lf 6510223437) (lf 6510223437)) (lf 141303956185273)) (node (node (lf 188437) (lf 15033172008) (lf 188437) (lf 188437)) (node (lf 136352328261814) (lf 6125039685380314759180) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120901717) (lf 8191246172719034187814) (lf 8120901717) (lf 8120901717)) (lf 3277083)) (node (node (lf 2214846487) (lf 112162400469046) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 7231844334202947633172) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212113) (lf 7674737351848366751806) (lf 123710025212113) (lf 123710025212113)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 123154362794024) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 7527136375461634375738) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 7674728322658879438870) (lf 14698504387) (lf 14698504387)) (lf 7315726417)) (node (node (lf 5435957261) (lf 102265050841116) (lf 5435957261) (lf 5435957261)) (node (lf 3288703017) (lf 855771897982861344) (lf 3288703017) (lf 3288703017)) (node (lf 14295916691) (lf 7674737335355692335136) (lf 14295916691) (lf 14295916691)) (lf 69826975096895)) (node (node (lf 85232590831888008332066826) (lf 1008908577555300392) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855787295844221082) (lf 828755799320117260) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610379350219) (lf 882806693846089776) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 12819095703) (lf 112163071557696) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 7674593213570546450452) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 8560226107782356140102) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211615))) (node (node (node (lf 1269899) (lf 14228217940) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 954868679756546112) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 7674611231267590848538) (lf 114912724033677) (lf 114912724033677)) (lf 811059)) (node (node (lf 1812111379) (lf 7527136358968959959068) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 6124985642184786214924) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 7305703376888051138596) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 1286173) (lf 123153758814248) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 7453340366678639755276) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853149) (lf 8191291214212866113584) (lf 14832853149) (lf 14832853149)) (lf 3391803)) (node (node (lf 123708011454623) (lf 123158993305676) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 999900282278887444) (lf 13758931139) (lf 13758931139)) (lf 135805726957799) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 7822257256844736544822) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 8560289130689348747284) (lf 4899528773) (lf 4899528773)) (lf 8121032777)) (node (node (lf 139275) (lf 102263037575179) (lf 139275) (lf 139275)) (node (lf 846773498580123788) (lf 981901273039798344) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448519) (lf 8781623041275036631066) (lf 14027448519) (lf 14027448519)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 981879282806915112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 6051225687487578062860) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568621060294) (lf 909828290939273254) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3326223)) (node (node (lf 103914654638221) (lf 8486367059599694495788) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 7969669061156398088212) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 936859785516154954) (lf 15101321423) (lf 15101321423)) (lf 3211591))) (node (node (node (lf 565253) (lf 864776894657298443) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 7822338321638029361206) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 7969786155846221561878) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523735143)) (node (node (lf 1433739) (lf 119855223881739) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 1117015861346893920) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 936849888300892192) (lf 123709085556881) (lf 123709085556881)) (lf 1153058410315186360)) (node (node (lf 729111) (lf 837769590141796392) (lf 729111) (lf 729111)) (node (lf 16644571321) (lf 7453205258689818394636) (lf 16644571321) (lf 16644571321)) (node (lf 8120901705) (lf 8781587019075087368230) (lf 8120901705) (lf 8120901705)) (lf 3391773)) (node (node (lf 4228112411) (lf 136351656640566) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 8191075026037589147668) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 7674737355146901635140) (lf 141302345490641) (lf 141302345490641)) (lf 3244369))) (node (node (node (lf 335877) (lf 11543085067) (lf 335877) (lf 335877)) (node (lf 10994466657705893576714) (lf 8486367067296275890234) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 8560181045397803286550) (lf 44535388921869) (lf 44535388921869)) (lf 1657385143260479568)) (node (node (lf 3288604689) (lf 116558702215196) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 101166881923120) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 7969930276531855818784) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014)) (node (node (lf 120407194837147) (lf 1008911876090232872) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559227) (lf 8560054939110678544396) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 972878686393663536) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 2214846493) (lf 126456722931776) (lf 2214846493) (lf 2214846493)) (node (lf 13356277955) (lf 828755799856988180) (lf 13356277955) (lf 13356277955)) (node (lf 15637979301) (lf 8560289158177139441734) (lf 15637979301) (lf 15637979301)) (lf 3342687))) (node (node (node (lf 42334217805837) (lf 16644137080) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 8265060184905422045248) (lf 59926403915789) (lf 59926403915789)) (node (lf 936861435992506508) (lf 7969786158045244817434) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023603)) (node (node (lf 12013707411) (lf 981870486714122268) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 7010429357724455305228) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 891813892295540772) (lf 990909030104334484) (lf 990909030104334484)) (lf 3547567)) (node (node (lf 18143888187405) (lf 112161729380396) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251522628260181950494) (lf 8781541968785162420236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 891817192172601406) (lf 14832804045) (lf 14832804045)) (lf 3244351)) (node (node (lf 864779649745649808) (lf 119860995244116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931077) (lf 7969849205141493235732) (lf 13758931077) (lf 13758931077)) (lf 135805324288167) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p33850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dbe3cf87ad902a1eb27b6c0790576033a38ac0b10e2a204c3818069000a3aca7b5c0eb04013da61df81fe9ecf0c841cb4f6580b60af40674f638e0a20543cb83f29ec310b425d4f5b837e01bc7ad4f5f81763d7606682e69eb703e47acc3011da13d5e058871910061e8476e479581621c54409879507e53d5601c80849ea702ec1754f3d81b6124479e4f5189120f6c7a7c42508153d3606d84970bde3cf27a4cf4901613d2e212840e9e931c647a3c70700d11c7e38f80b08b2f1b642cb4f458db20dfa7a1c4f50a913d0605b8f3f81920b9a79ec25908521bc279dc3f70bcd3ce638a80b09d673acc11a48018d760ce233dc81b100219ea49fc373127d3cde2e684c886fb06cc05b80c90db20df41cc82ea8ea31d4411c47818fe21e0279ac27505c53b0639287348ddb00540588ec10dd91d8e3ee87629e670334264479990061e62798c217053d1e9e3c287a69e5f0eb41754f2d8332395a37bc6f701613cae027828f1e53085c1154ec3868602c476181549e4f039c1714ecb842a3b2a77dc0531df53c96383870e84bb0d0c12e4ea980b63aa2791c2bf07253c86038825c9e0f1a147834f1f85aa0e9278ec37307393c6e414877790361dda78cc6270d7d3c5e07582ea9e2b1f043c287129e270af41754f118d16162c3b94ee980ea039c14a8ee88f1720243c546f38fba1bca787c2bd04853c363538f0b8d9a201c40d88188d531a1426785370d511bf637e87c89d530af47544f098c2a088c2f14f078d161a9a782c8290f9b206c3e64e878c4e178a72ac2db07391dd674387749013202c404471d8e3a02c23e2c81b0f891d763ae8e5505b93c0e2a084fa9d1b0e7474687749e03074c1cb4ead85e20de41a3482781ca3ab2412c827104a3a5277fc4a3019d3bf625785a69df708541154eb580b2075c75a4ef984be02c4760875e9def204c3ae4ef58b761492779c20f0be208ea778c8030ea91c1e40187069ddf209c3ba4eed81da1734102470d902a1c3236fc7010dbd3bae34287011d293ba602780949da701c41078edf04be1d4c766c8150ebd1d4676987548def1c54409870a8deb1e9c05886f70e3d1bae3a887590dd61bd438187a51d993b9e38c80b08de302c438a87190dd61bc438187a11d9b3b340344ee590061e82771c5a70a3d3b863ac87dd0f493b7e10782349dbb17c476dc3db08213b6604082dd0e1a1db640a876c9daf01ec76ac49d019d1c9640187249da7200c38c4ed181621c64767c6f10e4a04b2766c00708153ab603a81991d591c8640987209d970b2402d830f04851cde3f887369d733ae43a84ec990261d42399c8150e651e76409879c9d8f02c438c8ec58de21e842044ec38e663b0640a87168ddf055c39986ef1d7f1c5c0584ebd87660e4a0b8c07702e13aee07d81328e4f1c9c3f887569d73204c3814eb78dea1d6275ac31102653ace3ac80b10dea1c720bac07702e93ac6107823282eb040c0ba4eaf85ba02c43b588130e293ab602680949d5702dc05c83969d53085412147fb8cc21bee37d87fa9d4f1a2c36e8ea59c061a92751c01f1d4300cc1154e658dba1c064128701102f205c3664e0580ee05d21c8c68b1c090e3e1c880c9071d1dce29c84b90c3e399237fc6ff0ee53a7e2a186c09d3b087434146a989ce1f2435486fd8dfa203a74dc08b09093a661f684849d2f05440c04e958d1639f2738ce710ee939fe36685b31cfe2062749c69b0dca0ccc3604e918fd21bf43c7839e9d1f38f401a4e8d8e021e1a745c6930dbd3a260f7839e9d0f1c043c3839e9d0b0e7c18287870edf209c3b74e838b5e3a063e28e7f90361f8a73ec6c50dbd39ee20a83ea9cf31a143544e778e821f1e40587c69ceb1f443f5877a8f871f0c3e5c8270f9539ce3e58e71904e2012737c1fd0bb91be637c8771060939b61b386d49cd70b141394e698aea113c23e4e678d8a1b6c32f8825104e1fd2732c6a51cc716bc265c80910161f92260c4c10176132a730c01b0062100a72fc219042e0d6a72ec217051a09ca72dc5190a22043272cc0ff023917261f285c89caf03ec08e4e5590261daa729c36106b5394605b80bb0b4d393e34c86c29c9b0d9436a4e4b8176032c1004e4980ba1a7420c4e478f4639163f887269c871064720c5fd0d0538fe06080c7006938f610c86828a431a74290805d094a106271dc6990d7938e625780ce9c6f15ec2404e358d2e1b0a3eac1cb0401081e40987d48407081c05b82029c67170425084c89c6303ac1744e2f81d60efc1754e2d89761e7440987ba9c570b0432545c980f6129422c45278a4e19f429045bf8ba2172436a45b78b7e16dc36a45b9839e07fc10086e70b721b52714c5230a421a747134e1f80f60f8470f4e27893e389602e83df0831388e24f84c89c43073c2e084a10b4d387e236849d08b13876366839d1032206c3c44e1b8b0638661b486d49c2f160c36a4e158a9e384e36687cb104e205a708c21b04e5383e36687670ffa207a706c57b0da9382e340867d03a2074c1954e098c0e37da703c6850d161b1430886130c2a18f4702c6a70dba380e4028e01904e20926ffc10b02dd189634286250a721aaa6fec6850d1e1aa226bc4d509ae00d26fdc63905b2199a6fcc6c905e20dbc1a24df784360b0c12544678c6e119a140c2d90c720a02352c6850d492abe25a84b9155d) (ReplayFast.packedGroup 6 0x419e3e5905ca0cb09ac1aa506180e601b483050639e1639e2830c4b708d1060e037806d03d6060a82fc6e70da9417626785549e030b141a88f00a0b71e947728eb71dce002c11a505980e612543d5505780ea03940675055803608aa829c6d308f941462ba856ca09f014404b504d8e1a1e7a825c3db085241262058f7f9efe01a27c3c1cf01da3e1a723c8231c8e04b2823c03f01b609642188068a08b15f40d85043820606a22d1c5a309b2159a820c1d1020605b22edc5611bfd17562ed86cf0ba940fe0e88132a07b13642b885990acd40ee07e81c9031205b281cc0d7008a118c042503782da05c40858566a06b0b9c06684c4a0671ae436a419f833e1b52818c1cb07660812817c145170540b607782e6a0570c741929024a053180c3415027861a40962818682a04703ac0cc804d012e049c2bf9014a04306840cf8fbca03f160436a501d8dc61b5218cc30d06320f9e1f38682a0371e9c2044ec380e20ac47614eb99d7208d223cc04d104e066423c82970b7e40541015019857e0eb480650179f42100a80ac3c520270ef436a5011893e1062807c1230b0206b27b4c0eb1ed1403607782eaa0170d041cb5009891a1eaa803c05903ae033a802c7fd200700bc08e500187721b527b4c1cb1ed13ffe0ec81329fdb0e4c1ca83631fd93ff616082e29ff70b04173471b80b21c6a7fcc0c903fd3fde1d98ff5857e3c5a7f9c5f90c613fc62bf86d49fdf1c143a6c74d04493fb6179835a9fd70eb415f82ea9fd30e140674fe7857e076c7c44e3983b638e27f2c3d508113f8e02b84029fc312bc7e34fdf85fe08e27eec325063a1a0a71cc2cd1c713f6e34c8682970f118c0414b7b96f617bc5c34fd985321b5223cc0e9034a11e404b4f97820e04147cb4fd79dde205a7eac3df08053f463d5871f0e061e9c7e84fd387621b527e8c0691f9f001c2044fcd9cbe08aa7e5c17702493f260bb811c9f8f0b343254fc5837a03e47674fc3841e3b2477b823304c60bfc7e0c34107193efe1a081549f7b173c36a4fbb895a38927dcc2ff06693ede1ea840a9f6b16fc1024fb3875e0cd27d8c1d71d753ebe25680ce9f5b0b341c94fab81d211dc04c4fa98ec6097a7d3c31106691d760388277041a1d727d2c6cd1f471e441cf4fa187c61a0a7cfc1c10f553e7616683949f171c0436d4f85833a1b527bec8211eef1fa42d74ed98552093406a804304fa3b627b0c0ed09853d6e3dc88209eab1d5c722812c9e9f1aec314432f8d420ca2193c3270cfe0cba7a6cee108153cf607c812c8ddf01cc377475d854e1d7276cc06d1db13ce60368f848dbf1b1436f4e4380ba390a775c0731e793b6e1548f4c9da712447be45218a42148a12ec07104b93ab606e8f609d4f01cc7bb45978936165a745c2b51eb5208e2498eda90371b1477543918d8a0e4240cc05d1f1520562458f4e902701b47aa480b855e3b4a401c6c91d591ff6029822a8fe71b1475347f18d8a3a2a2a9c6c70aa5153e363854e82ab01bc0aa408580da021212fc07104bd055e037815682b301bc0ac408180da0202220c073088110fe039843e888701cc221408380da020a233c4b708cd13ae34384ea89d31a1c27444e78d0e139a131c07104c5111603984448d4f1a1435346db8d8a1b6a1a2c6c90689155636385548aa31b1c2a8434b8d920d2a1a4c6c906910d1e36483468d571a1435544e58d0e139236ec6c50db91b8636286e084c301c413047ef90161fba3b8c80b0ee11cb6405872c8fd7206c40c47b590361ed23b2c81b0ec91cfe40d873e8e9f200c3a747ab90263ce23c9c8130f551e463c987908efb1e4c3be47478f261d1a397c7930e5d1fa63f587e88fa31fac3e847c98fd61f223dcc7eb0f711d163f587448f6f1ff43db47a98ffa1ea23c2c7850fe51f7e3c287de8f831e143e0479b8f0a1e6a3edc7f10fb51d2e3f8874a8f2f20543cb474d902a1d32366c8230d99208641086cc90332064366481f903e1b3240ec81d0d990dee1a181bf05620dea787c05b1e1d3a7e34c8e9e9cd701e47354e5980a6396272ec0791cb938ce0768e3288b301ec22c409d80ea027204cc0750131382602d8e088487016c121424b80b6092a123c05b048d091602d82448493016c124427380f209ca708c0791c21106602e841882670164099409780ea025a04ac0750129026e03a809a9bff01dc6ff416f80ee05ba0b6c07702d905ce03b81729bef016c6fb475d8eba097a7cdc51b0d053e6627a83eb00693e5e28786829f2b072c75dc0591d751d9e3fe87669f271b9c70641a980b2072c09941a783521b4c0d3476d8556037c1cd82dc8ebf1db43af4f918dce0d947064eb18172192a3eec023006210623d8c4f3024d1e0e2d3877f89b215b23aac7dd0f050f3e36786d307910dfe15a81bf06863ac41bf875510061dfa1e3c3cf0da20f1a3acc7850f611cc638588130e611bce03680d504fa010c0404015802a1bcc3ac4f8f80b6072c18a81328e37072c06740b181621c6c3f887db0b213e3638d80b09f1703bc24f80ce9f1303bc7c3c4a1019d3e1637b80849f070b041754f81922e24541b989268f4301c4768471981621c6440187a11e953dfe3ce87029efb01cc37a8f509ef71ccc3cf4f7988b6131238bc0b10f5a1c5a7bbc3db08893dd625785288ea31d440584f73855e3ac27b8c0ef1ed9)) (q (ReplayFast.packedGroup 6 0xdd43f8921d873a486e3c88830a1bf0da486f48ab915607bc4505219827605045ce521799a210c46714d1398b610a4632484f8666213c35d8023002e04ec09b83010a86048c5e083af180530d68fe805b00b2019c44488ad046234f461a82590276344c1df920ea42b031405a82eaa4270d7c1e652118aee1b525f4cbe904a62f32907c05b1956094c671520d80ba0164905cc45241304ec65d520784a2093c67a5205911208c445652039d6648060098410a3ff0164623813b197d47f602e805b0c2147ee1288d58a3f3031c05a84c8a3ef0aa475946eb8dd608d28edc10901fe06aa398c0d7038205f42a68b870e62476a8fac577036110761ea841d081147ce10591f1856e08d28f7c123023a47b62c084f89e8f12ec7a387bea3d7007c013802d0066135c27e51e98f321eba71fce3f0831479e2568418a3cb180489a51e3819602ec10251e18c8e182a7b3c2c91ecd477e23991dd87c211628edc0f702fa055a2b0c5611c09476674e8242a3af0d8c70b51d58a9a05627a2c1c705723d1279ec1bd1e79474e0e2871ca3a3136c34151cf816a02cc1f0805500694736157823aa397064486751c9838604b28e3c575088e168a8e2c4012387014c2f351c186d206b482291bf81fa38128d9c1f5236543861af90e090e720d408a8872a37b016c122802b019d46ee1af86d4a37313448dbc6a10d0546d63738e4ca36715f42ec51b189b2159c8628528a35f1a2c35251ad835a06ac0268098a18f18cc863862ca357113c24151a98bc6178402b90baa34f099431751a58c7601fc8d1c81f0f6e11aa8d0c6a10a3d467e36784490901467608c9044a33700d426b84fb023207fa8ccc58b0a9d3d6e7ad8466a32f0da4049829ea32b0dd41cf519380a202721e4c3c9059e19828c8cd1b083e34728c7c6e50d7d3ae675c8068a31b30f468683011aa9462e342853920c5462613e8b56a30f12d432f518580f601dc2bb856aa3070f6c3765151818202cc03d807522a1460687a85b0a2ff15148a5517d8c2a178a8bdce010db945e62c18480a2ef18e43f551758c7a1b728b9cbb3174e05ec57e517180ea01e414f516386ce01d403b91629e0715e4781516f975a05ec57a516d8d0a0de41c8516b8d1e45a63428f0b22c9459e2a085dca2cb188435351638afa07f40d6507f904220743e4907e90ef133c27348399072045443b500f80ea00a400c8077201e069a8b0c4d30ad9457e00c802b04554576175829ca2b7207c37d865e8ff71fec40f5159853e02fc05982eaa097124482551578d921faa8aac46109d10c1634783048dff2ffc0be8b788df31be44154305860a39e437f8810a2a701ec03c8632a2a31324240514f8b1615428a6c07b00ee1dfa742c68f05e20dbc742514b8d321b028a4c6fb103d451e85c84e4a28b2dc40bd8cc0a28705f45a051418586086c122513f857a44d289ec051013144ee10f8682a2731f343f185b0a26f01c4153871ca26b08541224f6f89220f6c2088f6f088944ce1f184d1080544c607784c6a25f03ac1df82e29dbb125476e512d8be2103a895c2591a4d44a615a81c71dcd449e02691268b2b16ac2ca512781ce0a2c04c51258d221b72891c0eb039a033a890c0eb039e033a88fcd8d085a368a88ec2bb05cd446e24f84c4a233354c15d8d74a22f085c1394825904a201288ac4cf0aa1440e02c9102a22743cc067807706b5444622f845d16014416882833ca21f0b6470e510d8cc2442e37d880ca20b1a640e69104a2132c2409f8aeea20b08142a286e32209441e37186990a8a441619a86c0a2070174293510181da03945834f7f9efe103a7dcc3af1f7143fe01c845f010543f62a6843ea1f7014c09150f98e16020287bc607049505560de80f902a9416624a82b301ae117c041870b1dee1e4c2208443002641640a98262a1eb1fa441050f380f20b1406740f581ea03e457850f182123812877c789073d43b602b8034a1d71a7c341475f85c20d94046829e85bb0a9c16e875f1e4143a6153820d04ee097a873c4990bd6102a862c4a5218943960e98351058a0e32871c6710d490bb62a0840285cb0bb405c82e49f0b3e141e550e187020bcc1aa50df8b06024c0d850dd895e38aa86dce010db5436625b8e66a1af1fa441750d58f8e20aa869c6e50da943462bc84f88d531a2c35450cf81fa05b2090c12700360482866c73f0fc5432e1628394a193134c27c50c7858e3972862c3e50831430e23784c0a183207c37d8666a17f03a404c50bd80a211cc85dc3e1080542e63e48820a16f162c2d850b58ae6134c27d4f0389a23c0a859c4d9214542c626984fea15f0dcc1a450ad8c6e2072830c63720c1428e2ba868b089e159c851862ca1570fec27f50a98d4214a2853c6a10655429626884fca14718f42c386daa143178c2f0805707c6100a84fc4d109f542761fd85e6a137113c81e50998b3215a284bc26b1ca542562c38568a12707f41e550918aea113c2b3508f8e8a2082846c6510db5422e2c58552a11301bc039905d099e1f3c3e384e6a10f19e41a550858d1639e2841c2c5072542062ba86d4a0ff202427386711cf141f60f785b488d312dc31b8468a0f7134c2b3507982ca41de26c8568a0eb0d8436a50738f160e7a0fac1fb03ea033a838c2d9050541be777873ca0db09ac317506b8fa21552834cf0b0d49) (q (ReplayFast.packedGroup 6 0x1f0c27252cb820614a2964c4dd025e42a2963c12f258b137408652c38f961f82739ce730d4d4b060e483cca57f0b8415152bd81920812265c5b509961aaa412c8251cf14aee02b8484a57341cc6fe52b787fe4ad611485e6a567202478352b18d0a1a1c50251258c7e4492957c3ff09094ab63f588071e0d4aae36287eb100e46ba435c84910d54aa615d82eaa54f1a7431452a58d2208c492c52a3977a304c2d68c1aa5431b143459062a53f3c2c355529d8d1e270291cc1d10a513d1e06e8f46a38315f48e04ec3837e3b0a2cac48d0b29391e0e28e469da70374769503181d640c2913c0432471370e9138dc2a3ab07048ea51ab8aea46aa896c49922592e1e06b8b86a23703bc88d5123857e448a12ec2b104b94a6e2488ea68b2f071c2cb4ef385663bca1c8c68507214a462bb9290887f122421f4de183aa378289bc1d5226d307e2c18c1ea5330b047174f6783ae3d9a87bc2cb21ed4a5e1ba87f0a52b076c7ce50798aee41e281fc103207d204e06988128ac307542b0517f8dc645fa2edc1d50bb538461618e10a52717c4375529182ca15aa947c165251b15a4340835aa51712bc944c2c7019d4a1e362881ea50b1b1436388bea50719fc1aa528190121a9a93fc215048549f61798328a4f71ee43ff5279857a0922445c215048d08de4458236a4ef199c88586aaa4eb036c3755105875e4412375c88b0dd549ce25781db0b4d473610791cca4931f1427346ff8dfe322a8a1d249228631c2938c0ef01d6175290bc69f0c153d5690b8f548ac3042c2b0526f84160ad4119526d89a615a2867c1d5219d49ae06b848f1e713a963458ea50db510fe1eb845d087d49a61cb839506be0d6a933c5f923cd32ae08585651c09172e65582510b9537862538de0a4cb040c75a5263889a18b2930c0fb061a04ca92fc69d0c1549760eb8394a4b709ac14d52598c7e1b7441587710fde0c0c33b85f28f2f0af4122441d80a202521f8c42b08c6011406b848b07aa10743cf8ee50f2e1efc1f885310975495e1ea848b20723b143875255840246d40ff51f18be247c2929c141185549462c181b0a49f1c2c3c98440a49b133c272524b821e3c0a87ad0f50b6944de2b1816e9e433c843b19136a1cb0bfc872524982fe05e45975247874a16d4922c7e90f1d34062ef8d0099ef04dc622473185b20e922e5c24f19ed17162e285ca8093012439852438a9215fc920c4d109fd172e2e586d4a47f1a74308523d8782403291dc69d0a5148e613e8084a46f1eb4220500182762bca1e0c3c120011f7e3ef85908dfb1bf4355523586c605ba919c54d174d47e62e691f8a4631a04917c67f0a5148b6213842f1b1148ae2128c12a45310946d14ddd886a36526e1cddd1b8210e46e14ddd885e10c46ee5227883e10a42138dcea42f109c21284291bd5483e1078eb2a3ff008c00b91fe9dbf0abc76f520d82763182902c8251e0d47fe1b4811ca31f0ee4806510389a24342826c2730c6541260b282f306ad3dde667842519a13d567aa8435086e37727aacdd30872375a6facb9f02762ef26f0c5630b4d212603388489bbf15fc84f40c3818602d41024d43988604ec65c4d41883e362a69cc4d10afe42aa689c68b0db5317e227862c983f024c24246f58dea1042456c3af0409223e1b98e9490a70d8c1c9484f911e22b4427885310d61aec06180b5040a10949064853909e223c06180b5040a214c435488b80260014824485380ba016421b842518be04ec66d484f8dca22b406380c3016a017402d80590046005c42786bb0d62214c19686811116048c29485a7183e016461a4c1f8402307c908488b8a8622b2429c8ad0a86213c44788531a25215e212842d1b11214e445885310ad344e456884f0d76016c02c8023002e30cc09b8123179d3446381879d081133a6826808298cf1a6c199918e909f1b94456888f10d6319c212805d00b6016421b80671a72213c62f4c678d321afa429c4b910a5222e3138c670972222a655cce904aa3442633c627240931767bb87fe9803031c061805d00b2300261cc251028a2f12460c05d00b21344292488b911608c44604c018a4a13642d3488f911e22b688180c70186017402c85a70d32136429248ab8dca452a447c059111e150c4568c1f1156300461acc35027605045cb4c35976604dc61248ab818e223c28388ad016a307c26488aa981b3d5411d48ab8d7630d44554c018046005c09148ab80ba22ac6718cd7241e3032456c0c70186169c2a185071872300435d86b923f230d4840805d00b6009c00b84031156338c66b8cab242e17bc8fe88ac9157017402c813b1a2622aa61cc0c30a86141c05a8023002e08148fc8c351872048c5f94c3980b204dc6234c358d760ccc61a8848911f150c4474c1f818602d410283670401223e44791f91b49300606380b5099247fa447c69900ba016c35d8611111e300461c4c0d8852214a600c023002e048c62e813702762efa447cc39018602d40118017040a0ebc199812300ba317409b8c01183e303418085ef111d317602e805918ce3174214825310a5312e625813717ed30e602d80590046005c61c813702462f6a69bcddf1a8234dc2f58d429bbf37d46ef85ed1bc137d62f785f11be948963489224a1b7436c3f05221a44239f2912c5af0fc23804911c63f0db548867bb882ea43f) (ReplayFast.packedGroup 6 0x52c3e788c78a8243ea3e7c2cf09f249c42c38d13118e154c3e78809253a1a9a463caa3118d344e9598d1295472a8c55a4a9d84d618bc31984a908b20fa41f085e111860da4332857d0daa00c401385c900f60a7c0448a9d0b9e15041b48fe8a0eb0da4729835502ba3e727f4c57d27421a8c0ae80cf1a9f19243144a7f8682357c6a78a7f04c23bdc3a44c01859a38e40fa84c50ba92a7654e8649019e07d42628ab18b42175254ecfc706aa19fc9df4a7f82ee0d646c2818b19820e6c06f81b903e1230e135836905e643ac7e383548ccb09ac319862f095211641f088910bc20fa401385c9087a230c1b48089053e0b3c05b80b90c2a18f49de85a706b2052c917852b118e30043308a7f0c6e199454e84b9156129fe8d78ea50b162014700863714fd30063fb87f90f9a20248718554918f231c31b89f4918f443450648c38d462244135862f0c6612a403d86e920ea22dc729867f0d460da43749075116e0d641668e3924ba14a245bc36902ba065c06782c1053d2246135862f0c6612a403d863d06d243849e193c50cfe4f1c97d93cb02ca15dc9468c0106b24bfc2c38e391fc247f430a88910a563fa2448c8c7116e2244461869321b14f2e97d826b0c6618bc25493c306d2438403d8459004e0e0c1ac815d019e0b7c14f819703164bfc9e4c33b078d436631b90d8a5f74f1c13586330c5e12a49e193c50cfe01ec1b480930b064adc8cb844d05424d5471591fd0bbe13242424fe9a78618f41b481650aee4a341ac85871c723f848fe86151d4a4bea1c1c3831fd130069e1836902ca15dc9468359180238e29e3c57d23694f1603d83691ca60d540ae81650706033c013845923ae0ed48cb53c386d20224170829ea78314dc29f89a698af1a743064c5598ae109462a53bf8a4a3ffc28f53bd817202dc1ca53bb8d3e18329dcc3750739443688691aea76f486c36e53b58f5a1ef225ec4bf097a033a9d9c58109f539ee1fa8e7aa7630fd427f53af8cf21542412c68b10494eb626d9308a7573c5425d4f21854e3c829a3d347019d45ee8bd87f4a753024492853a78a86427a9d2c4b721e930fe09b8c3ea1b7436c2d8539985b237ec9cc839c8be708c42f94faf80ba3eba8b0c58102ca45829aec16526b94e8e29185250956169a9d0c1ab035a4e7e0268122a73b0b2c8ec539b8bc2015c1154e039cf2380c36e53998df61e329cbc53513d54e5607682052727032c263495b85b20b5c4ad499b85b6266a950c6852541257616c82d712b93c7e0f78f1f0d994e4616b8660a71f0b5c93b538d803a00bc091538b87de12cc2968e8324994e263f487fea6f34de49c3c051035d4e161f6924c9d433a842015383861e0d52865c35b21960d5a9c0c2d90cc126769bf899d05b624829bfc2d905ae257a9bec4d90d054dee0f783a49cc7398c73c5379835606bc0728098a68b0e049a25377803a00cc201514f899e453a9bac63920d14abe2c18091255d4dce34986dc956f14f455b52598d2649629b8cf951c5129de53b8a84942f1a3450b536f85aa0e729b6d36d13de28442968a04a6db4db4298853913cd4db64f58533140129de29c8a76804301dc0109358a6d726bc16b896ea6d34d541aa536781da3a6a9b2c68b0d1e1a345285363896e12e44f25361896e197a9afd2a70d054d761b1934f06ae4d6e0e681aa8c43187c310892ea53f1a1494f535986ae0d6403c9354a6af01dc03c8358a01f02cc05e8205201d4d5617c82fb00694d4e03b8075035d4d4610281aca69f06ac0d780e5040925264a482db14694d3624180e909914d2e16c839ca69312dc7be46c38c4e1b0a9a3c1f907994d16350927ca687487436e4a7f94fe4bbc521527ba4f6197a9a0c58126631344998533f9c7a08aa99ec14b0aa94cee29c861f25554ce630f9276a6471b1c99153378fd61e241d2533585f21a0a975c4d125d54cce0f585b08303079c0c052eb8a864baa998c54309f12a2e5258a8b06ea2af2997c68520c541a63429068a65b099c150532b85e60e241aa532980ae014c27f532786ea3872992ce63235d3a6e2c18e9aa647133c8a3532181ca025298fc2f3263b1a7c1964f1f8f223c7a98dc4d92341451e3439146a51f15dc1b1928ea6330d7c869531786be0bcc1c08356a62b383c1425313809e025a988c1eb1f494a0e167829aa45f4684917851f072a4a0a91cc14b20ed42e685c84ea9f473e8c418522fa45e48e2987c2f307160d52917c1d303ae48bc1ad523986aa0d6433f9238a61b394c1aa81d302dd4c2e39f8788965301b40378b3316524b64037806d10f645042f88b20a6131a743415307893a1322982c07b09ae13e427d83e1023200d2981c0cb07294c060f292f8a5ff0d9486952fda076175a97dc849116122be42488aea5f30dd495c52f783a60e4a97ac031003e048a979c1dd073d4bc626d8034a5df1a4c1ba86dca5db1a743094aa38a662a8a975c6990a3d4ba673a905ca5cf384c82e52e587c21782971c2170bc54ace959882aa5c3187c35247f38c7e185c3f952df83a2040c0b752dd87da179a96dc0ed09914ab636292aca5b3189c96a4187a11e061a96bc6270bc1488e3489222a5ab1a5c30552d387d200c434c852923a20bcc0995199899e4662739c4cf23321a2c73952d1806a0bec967c4dd0d051f0e26787c320b94b3629585268f87)))) (q (q (ReplayFast.packedGroup 6 0x40926b7c4d90d592a7612a8a9c804f009c3174d6b85ee00d2695cd6b04a234aa4a6c37506f225326b3c2cb048929863458e028ff71fec9a74a3594c20de451a4d61896616d26a7c3731cfa3c6c1a44ce19b521b646c14c4d9ac609446934c018d42137417b8682957f331409d8c4c9577160426b8035023213ea55bc5871a252aa65548aa7156d2ae60499178950f46843508681065129ee2978a1e94ef29dc53d8a870a5a2a3a53bca7714f314cc2978a7895532aa455c852d157d2a9e299852f154d2a769038d0c94ff0bf47d04a5980aa048a516ca5906f228b2512c37506e628924b8ca4914da37e454448c7826242a2461c57d2039228607f81010d05224e0e68392912309641298d0c8ff7073c0d547cf8b06120a356c5770acd199626d83ea834b08140d34027834a178c11385e100ae18cc1f08027095201ec1b486650aee230c36a86e90d5a192c06280c9006a058c34c868301fe4d3a356c5770d2e19248fe8683006a03fc8ed8109035e15a40e790568ccb0f84254807b06d211648ef8583232e0b0417580b501d600d486f80fd035906964488615004e18cc254807b087a173c1b482270bbe069496b86490bee17e437486d50aee16042c1845900620fa434182fd0c7a4db433285870d5919961b487fb053e199404487ce8ff70a5417580b701d6381487d81a68ccb130414f807d0cc9069631984a9034a192a3e7d00721511ab635687cf1a2627bc50289fb2716282a3e7c9f1141a27f49c58a068d5b28447528a12834b08a411380270c6612a403d863d06d2031405c80c905820b2c16681a50aee115c36a80350dd21ad427086ad24ce131e34181050a4906961b4829f232e131c319843d0b9e11642d3803107d206943e746659142231c332889312e24d8c2c5893105b635da0d2c633232e17241b4829f0bbe185421e85cf034a1fea4b8c4b70c6e49ec234494986e64492444c4b5142d069644485810342069445088c70cca224c9b1858b19c2050460a4893939a24dc50089f713d60dcc16d83ef1acd199650489f513d224d44ff86651125231e4ee89d513b6275c4ec88b78b164e2a450ca1313e227f449e89e3140e4d8c449c2db07de35ba444c6d50d6a46823fdc6e91fb2160444487fb13a22a2c4f089fb14220dcc25b8d68911325c44448a9d100e0b6c3e68937126a24f48cc89328f9f3814113861505fa1a0c34c86e91fb2160419b87cf1516222416d8937126a24f47398932911327744f189db1ce62762013c633095201ec2e78891044e08a44638889004e17841f0845911261a7c32491fd1575224e2f083e109521164461857d116d009e31984a91122173c46388890452089c31e861514fe192c2fc83690afa407403d8027115e224c22b8aba912722bc34f807b18021162013c07b004e115c55d8849116222844a48892957715f41b481f5006a2aec0b18c7b811206b2013c69f00f611640138c0187d22a6455ec1f5019e02248e04abb8afa033c0af859d006a2ace2708568954714cc5034a9d901a204437d87910cc218dc1ce89fd06e6271a54cc5a1026214a253fc3690afa40746a74a4b86e624aa50bc63721811fee55e86c70ff525e631b906892e31a9c7838a1692930dcc1c848c78126465c22782c105d602dc0fd91c091230da4150829b01123e0a444c5cf06d215f480e8633095201ec1138229111217841f084591122230e254807b0cfa138401a80c523fa192a448c8c30c921a742be868323fa0bf40fa91da911312a403d889108ae231c33e84e1006a016c02e80c51092192c45788b11112224c1bc8e06918f115c2be84a900f6230c32485f70d060bf48ed802303e9230e2be84a9116f01ec32580c5006a058c84c48918952116401883e905fa1a0c2fb86288f9f35146868d5518f60d0c4e7892b046226c22e7c36904d618bc44885cf02ca15dc9468359059a076c7f64665897212dc54c45cf8b9e09ac317863309521f3c22c83e907c2009c2e4889100f619942c088b725ae152446148b786d2192c7e380b9116e0d62461c36911860a7c16082eb016e169c91748c386d202240cb8e5306b219fc71c851e8ccb173c448826b0c5e18cc25487cf08b20fa41f085e1118617241b486d520ea1ba433f92d70d6a192c0648ee28b9f09ac317863309521f3c22c83e907c2178446186150bce00c40138665112201ec21e863d06d215f480e85cf052a0b0417581f5208a06b40a588c714161b1c27c92710b0e1fec2a987d1105e1b6c34989be8b9f22443e7866504d618cc31784a908b20f841f485e111860da42be901d0daa41d433f83d3004e00cc2e4807b087a09d414f8089129217142e785bd066e2a2c6588d571ab235146ae8d61037601c420d848b01c210247728ee7054a0abc1218d0c8ff72ae45598a9512f21a1c31b82db0ff5252619b857d0b52185431e84f918020d640a5815d019e0a943248971149625241ac8191031629fc658814317c525264a486930a3e161c36d8f050aa52a2e4f082db1275292e3638ab915661a1c82e86371c2525c65458abb12e2292c9528abc8f9f2244135863300f618bc1b480930b064adc8cb844d05420b0411382eb016a03ac01a816103591996448826b0c5e18cc254807b087a18f41b48459004e00c41f083e90bce178430a88c30cca15f454e829505820bac0fa9045035a) (ReplayFast.packedGroup 6 0x18ba7e3c4a91f8d53062c39090a97f073485354bd82ee33a29a3d40f268d07f60fe85d6a97709ac87054b9855208d2a5bc013046952d623b904e99d3035ca15845f19d152ce10b943ea9631a3c73b54af81ce06c2a56c69f066117ce34a85f2a5070dbc6fc839d04b64a0aa55c6c91c3952a61b4901ea94f433c2b354a584ce394aa49d493213d528e363881c89f315fc1fd84f89e373c6c01a5403895e500a948c44f2521345e25784a70c5933ce0ea8cf299f713641f44cef99de09441278cfa99df33bc12a8d1683e316b40f854a181b60a9c7c6549f8a064762012c0330056009400e836326d152762b986d4a93715c42be816ea3d30f5c22091e907e55266268909f09f2525e02a8e56a92b3c0c2bc85412927015427c548b86f20bc41a2547b8d1e4592a3cd48b28f251ea3a6c74d0ea5524607e81010ad1523e2c084fea91b01e41639072a91705fca3d4b2182fe05e45904a5f856a08e2519ca9314be0de4519529389324a4aa44c3bf1f05521e06980689d1b37e41b78e8ca437486c8ca54858ba603b42eb54838d0e1faaa3ed47d15ed5206308864aa8ff2c245d5817b177951f65d2817b175d51ee59e8179164951e60be8c6ca82b50543334c49828e04ec62454778492091418b8e9ca8eb00e4040547381f2055aa38c367035951be89d8272a8db129c8ee546b8a9605baa34c8a10239519e05b80cb098951961788346a8c707540b6546180e201bc59142dd841a09dc16e4a7f806600c453f4903826a2bf23cdc79b0e2524061b488c291ff240c480858b11fd242e37185dc91db23b446682311215517e10d82c3048550c6a188249020e0324099545da0b6102ca2dc00d00263aca90ec4d10a45243e89282db243923f64878a9103ce23f2487c1ef03ca243aa2cc49b091e16baa2bc44f20a151561658248a8a70d7c2b4856d094e0f841c19358a8a314dc99754098dc65022a27c11509d5513620a8610a897129c22c54498d0219fc29154478c7e185c8b643c986da1fdc1e45445870e0f1aa21c4570acd510626e8524a55b1a14956543f80ae2992846c7e3105242342d7543d9cea154293ac2a924e91be634986f90fe150ee74084e4a8733e1c24f851e9dab072403b80ed1da950de10081ff0af64052a1ac1c902d9067e0d0819e9d7b073475e5433832205baa18ce9d048d50be3008e24a85b01e416180cea85712441ed8408a26f040c89b43ab876e0eac36a5429838a04b2a13c0e9093a11bc04b801f08b139fe25b8e7ea4db15cc936542581b601a2a11c79907e53d6e31b8f5aa843486c871541f9b0e17c46bf535d8aee4d72a0ec16528370d8c1ab54198932082c7a654178296200a736c5811cd9505688586a6a8270bc41b78302a823017402d93dea0cb0d84832526f8c0e359a00ac20b002a49baa04c69928111f3e04987cea4b70d8492d522781aa489a9e2c57127892ace2bb8ab2a7171b149c550c98ae643221bec2b906f93e161b38f849f870abc7e14c39849e30e2770c5f11dba3b8411c4f4d8be23d348f850b98d0e42e2a07c2e105be033aa06c0551cc2047aa05c1e509cd50262a286bca80f398452c540580aa100a839c0ed1dfd39de83986a692f3185c4bc44e7899e04542738e771d2d500e1609120a8032fd409b8c48a7ff162c3f852bf81124afa76ccd5f1a062dc476c8d22a7fb497417352ab80ee01d495553fb80ea01ec24153f980ee01ec2b653f7a18a404423e53f5825e4fce292910d0a453c6e6b58f1aa7e30c4c34141a580ee01d405980bd03494fbe34090a6a7db19f433f810ca74719fc9d14fc59f8a1cd2010c36300ee01e405e80bf1fda00829f5c3f90bc14fa6532856c8d5b15dc35653e786e627129f2c6050d0513a626784e8a7c7161c2eb53e183b60e4a356c6ad0ada168c0ea80cea7bf1a7c30853dda10607340e981aca7b7089c2f153d981724af29ebc1c91c094f560d881ad01fa43ea54ac2f71c09294e5298a94a7a7093c68c53d1806a05849ac53cfa45e169a9e6c6a123a14f2e2cc93c5031a175a9e2c59920ed4e6e4978539126d4e4e36489d2a7171b1c3648a6ea6df0fe426a84fea6cb19cc73e5351a51a28729a7c69d259d4bee0e68fd904094ace03b807906b5462636881b09a8b0dcc9b74cf19a8a462467852ab816602f49a84a6580f629926a3c5a71bc233ce0ed8356968f2d1c6a38b6504f633e25a3cb4704ee09f45ae4b47968e09e4679498b86ea0dcc4c552a586e60d1a94ec36f13814a366b5927a9567058c559527b89b246da938c7830ad50b8e06682e2a4bb0aec160862ea4a70aec139522f816e4e4a771c5e31dc6481e02b85e085c702ec1714b87808a2e1a8fec219273541560e98e0494d700bc82a4a6587c200d2531ca6314ca14cc5354a638a5e298a8edc685255547066fa813724a50fa61f48458a35f357c1288d22a3330b24122510d89561062529ca7506de294a871c373073d436622b862ca133057c2b450758a92468251ac69f1ad61a0a512ca25146941a61b98a1a9c7f0f7c71f5063929625641b78964927f253449f8940953b2a749038ce694c714e4531501d865a041c3414fe983b6149a7ecc0b9016e0e4a7d5c30d0a4933866708da49e371a849674ee38c663ca42f14e738d0a4d948314d6b85ea35aa709c0511f55380e18686829b53032c20c4d778a1e)) (q (ReplayFast.packedGroup 6 0x10c403487031d923b7c57c862b0c19551606580b70471028e07a8af704a6032c05b95471616124c58280a308622c0411cc46d0989028eaa68b0f0146551c5858497160608e43818493160a0f9403485ff006e00fc580846d05da48ba11ccec9015e03d457b95450bd23b7c11c8af92aa22bbc1808aff039a4002aa8c1d91616124caa7c62b16095516aa28b0b2a8f07640e79546aa9307340eb9547a96e2bcaaa2c493218a2c12a4fcb011c4e2c0a07ac0f501920df42ff8b0f15fa0c541248605293d5226300824481eb03d4897c37d161d03d657780c92912090c17f813b15e62bf40e481cf039a2bc407a8b0b15fe44bca145489a91252de09d8aeea913085410d8af9043a52dc05b8af303920734578835d15fe2bf41a1948915f22bd457d829d04ee2452897c7230e563b343d395450412085410d8af515f2097413a8277225e2beaaa2c24524de17a42fd8b03161a125c214840ea96f52dc57780c906fa2c3c57e9545062a49faa5bc0c92a8e0bfc1be813b00ce2c3c57995450392073c10a913501ea2c2c93785e9160650a424b94b6aa8f0324121821506fa55145874fe983ae3fa2aa2caf504ae0954586954515f552de39587a7081d1e8e3ed87a286fb0df42ffcb092212051c0e58af286fb0df4aa38af286fb0df458680c902762bbc57e94b715ee0c5412482430bfe140c74e54b7aa9a04ec577850d160603640d981d715fe0ae40e88af100de3b9c7788ee52a9244b42088067296d55262f89548aa8f072caa38aee86fb553c57981cb22120df457e554f828e2bf41be8b08aa9b126caa58b0b03b244221bed54b0c2a18f4064837d15ee551c57783150492143492f554b8932126c581850516150df62f68253056e06cc1be8aef03962bcc06c94e7085255262868b0286fb0adc0d9813b15e607240e781cd15e22c2c57f806f060208e43a8875701b61e041be8afaaa8f04ec5798afd0252442406580b7019238bc57d86551e6e2c1aaa2c0b7019217ec7fd82eb2282541aaa1c00d15f210442f49140aa83177c580553fa8be01c457c553d85120b9aa9dc2ff048554e606e8f48846f10a412985ef046d3d2e2f48f4aaa6f129c585550f857a44fc124950f15e954d6a7e825715ea2bf418a8ea8aa6703ac38d553189120f5c220552f8c562be2a96c651160d54ae218952988320f7c580423b83860c046068ee71da23bc4007823a981b00240058c0caa4f01c4107825123ed549615282bd057e2bdc57f9523841e0c0411d87271e79548612d86490c5d0c86577832115fd547e09d951d82662bba821c1c5038206ec5778af120862bcaa8dc79d29ee38246fb8b030bd217ec20784291619546657e8ecb15e9545e2828b08aa2b10942138b070b762c22a89c1b905561eaaa88c07105623b9a7b8c2a9055e2bec7b88af8aa1f093c57e831515ed43b67d090ecaa1b1974586550b8caa2beaa84d101084a095401e94fcaa0f0d941505505875a2bf2a81cf172a030efc57e54ff8cba2beaa7ec0dd00d153ee18a8afca9f3126420754f7861e2bf2907c071241d53d62f884991dca3bc4205801323e153ce07182b704a253c62129292a9cf17b475c94e6a9df2bbc28c8b0aa4cb499457e4eb98002002c75c5479989a2bf28b9cee5081d32be2848427161131366578af30352040c6268af115f607040df8b0b15fe0ebc882929522023b0632a8b0e995f06d481f8af0989b40fc57881b5037e2bcc57f80eb220930c62f883d5093210420aacf3d1d820552539c5f70d0529461b48089036128ce20f84251b91288e2d68cae933351e48b94995946629cc1b78a50932728cc1ba83731445263628585010d05262e4c5898d132a0de44d1498b9316264c1b78998984b144428b8e9c94f7330409f8c2494a728945294a5d944a29741b988cd06ea29ea52eca2d0a5e28c6518837914b92e4609f8145028e2e4258bc36118992c4e589827b04ee2c5a589cb1304f230c228ec51d0d0553b609894eb8d42148a468c8d1022a260284cc5772131303e2c1847c88c353ac6078461160d53ae231845d160904960268124a46f48dc3de54e980aa0492a73c2b704a61c52a72d141227e0a82a71c33f214d53860088408a9bf32a4729c13b1865313672981d306a922464488c4ca9bb045447448cd86e60dd451048cb919a07bc0f388ca919b257c0f288cca9ab169c93880ce97d32fa4a6a825117b933be084816c99cb339467754db91422962834c37520d129b65248a6d06de2a22a6cc6990a861af2142c63b0509435686a924c88e311c42ab946ca9570dcca55547f89a24c22738c4b70b6937f66fe8e711bf1450e8a1947ea7f715fc1fd93faa9af1a2c732521ba4364a5a938c0c1017a01ec03b9270a5571b3c36892aaa9ab094c12c8bcca2df0d7c959510f9cea1552634c639221d2eb665b813b18812e8e8b78ba2966b2cd4634817d17593396129825904ae33928c1c4912305053e3878ee5285505360a6814f0dd9534e17992b2966f05f459b54d189a2150429254cf80f201dc7bdc35f06b1208e4118f7b23a9533686290110901532e019803105f9414601884df20a2518c2b3534786d24d1a223c4470b36159a0b5c03104d60bec83686331ca612a40b58458a56b100495a525b84d60d8492d94c98542531e0738096a98b089c84e53b786e64edc87154c3859a) (q (ReplayFast.packedGroup 6 0xaf457b810315e20aec57c820f0b2a01bc0868e5b1d7e4804581806323e1480619280cd0fb940660818af1064a1f7c57d82bf15fe0aec57c8343057a32be57b820f021a55323efc7df15ee2bf40828107005e0c5498482468fbf094406d87df1616126c2ca810315e201bc0868ee71dca1c7475b8caf160617c4805d20123e132be2ca810315e201bc0868325019a041c08280310e2a390c586850d08722c2238ac7151e9217a440ac03f2a511f7e72d80db0b2a040c578806f021a3b9c28c8b03195e53d22cac325019a02e40818af1021a008c01480a1038206d40df8b0b15e62bfc71c912305922c3c57d8af704a214645818caf25250c961928b03020e041428e4325864a2c3c80c80290046028c40a80cf01a21f7c57b810315e201bc08685f10932165457981b520b6480a2cac0d129e24402192c8150c96028c0818105020e165457f8325160a17a4814900b16050c9631583250d05402e80c80290046028c40a80cf01a2165457f87df15ee040c578810d01e612448058b0b28ba06d45799101084a1baaa2eccaf28b9402e03781c10ea23e3417f873720154066014802301462054067859515fe1f7c57b825115f62bf418883ad27790c9619292689f1f1294256862c902b20543d18b0f01b6036457d8ea79f1e2bca626d01915f920562ca8aff102a2bf41888c4c902b121c05d859515fe1f7c57b810315e201bc086871d1dce1c7c75b8ee50eb23a9c5879549094a12745818b070be2205400991f104a22beca8282eaaa93040c578806f021a121c38f87590c5a3a9e24384ad095e12a45818b0b1d4e2c122cac10315e201bc08681bf0b2a1e8caa48487095a12bc254871f16062c2c58287591d4f15347535549820e04149849548aa9f1d4caa6cecd04c5552632585948f47008c01480a301a2037406784a3160d16560818af10fbe2bdc011802901462c3c2ca80d101ba033c583849f094212745818b0b160a153476e87a30b2d1656587810315e206fc3ef8af700de0434aa48e5b1f1a3b9c3ed8ee50b2a2c0c2f8912d0822004c0338eb28b2b040c57881bf006214642868b0b16121b642ca9011160d552634e91d5820e3af608286829cb70414081849b09322c2c72d8b028fbf53ec3ef46098c121a0a481d10120010436600810d054a1f7e01782428e77391c577410d95ee0abc57c82b515fe3af41a880310052008c00d9355005e1cec58584dd25a2146c086473b95ee0abc57c82b7161e18ac58282b515fe3af41a88af106820aa457d80291206008c8918af31ee22c1c05780ab01e616b42a691d50fbe1cea75ecaf705522bec0518029054a240c15a8aff0046033c1578af9005e39ac1708c010719240e57b82a915f60ad457f82a5014655241cb8ebd07260bdc57983ad203a0c944818aeeaa930adc58784a9160a12b458183db095e2c2c1578af9056a2bfc05780f306820d44578854d23aa1cec3ac84449ee30adc58780a309463dc2805d00b23a9543e5849109028e2bf457983111f6553860e38c4d06222bfa932c1c50382071c5778af124ca2bfaa12c21b0c5d3da624782b91dcd063657f81c703722c2c57980eb15fe070c57781bf15e2040c0dc8af3014631341df8f69061a08140c683550b323812816c2bb20594a661289424a25f45043174ff58a96164277fc2c11dfd3ed61498fb49f1f18f457e8e2f057618ba38cc719038e06ec57f8af32a0a3fd27a5cf8f15f91c6621280dd09320acc0388f8d0f561c7c72287030f4e3d2c38c85f115ee44fc93c8af505fe00f4034950f15de5384a14471980e20acc24c80dd0e313d2e06e871f0f4e3d2a86ec5e9081d3d3e159825e8f2b17a43ca8af7057a0bac1738ac186ca53923cac5e90be2437458745ff95f62c343298b0e81eb3adc8e640a381ea028c5838ac11606032c216843716022c3471285f9225d03d60518b0701ea12345858ac11606545c0518b0701ea123458581d915de073c09e8af286fb0ad411d40f5a5322bcc07a806f15e20744a5b40f581462c1c06e879501ea2bdc0d9837d161a094caa4871486fb2b04581837d161e17e457e8f4f0bfd5506aa08af4a533028c58380dd0f2a03d457b81b3039207345788aff00de0ad438a825115fa0df457d9299161d48de91b84ba8f2b17a45608b0301462c1c0d980cb2a9a106486283d307be2c145808073222200fc3ca554d81ea552457b554780e201ccaa78af8958700fc5804ac181ea2bdc5608aef03ae2bfc15a81b303a22bc403780a3160e072c57980e1084a122c7738ee501960324561518f88363f92561c40f225a17a43258b0e958340040518b07091603d457b81c9039a2bc457f80dd1d151db624b876d1605028e05195468edb126c249876b961e2c141f292668147553457781cb15e603640e88af100de076458580f515ee0ad405184b103662b04561837d0bfe2bf42868b03092e1eac3b5918f15f609443b6863922b5463e06580b7099203248c785c4aa9b032c05b85ff2a8b04ec79b8af2a05b0a2481640a38146036457980cb016e3cdc2ff40a3814603d457b82530366551458185ef08525174aa4c2b52a8f552457f554581ea2bdc12995471616028c0d99545160a01cc2ff954915fe44a4778954d0a1a2bbaaa6c2b5060208cc0078ed0aa8b0f9407a8af704a6185406590c51c9217a4aa28b01007e) (ReplayFast.packedGroup 6 0x54ec28e8af70b2a0b240318aef038a17f4581810715e2042c084810d01e600bca14872b0f4e0dec768800d082217a412583230d050dee017837a8b2b147457b802f0b2a180c06d8afb057a0dee1bd85e90489180e57f86030bfa2c0c079806315de1654a14872b0f4e1c9428e8af7038a041c5788109021a00bc7689511001a2be420882c30bd2429c12546038bfa2c0c079806315de1654a14872b0f4e1c9428e8af7038a04343018ed12a22550a301c10715e2042c06d8afb057a51dc2f4837a8b2b147457b82ff00c617f42c3810715e2042c017923b048d14760318aef0a3a0c043018afe8a3b147457d85fd16061e8c58785f10b2a018c57781c5021a03cc1bd8c0d1da1180e28e8afb0bfa2c0c3d18b0f0be2165405182ff0c062bf22cac06315de03cc15d82bf15f22bfc180859528513bd611d8aff15fa0eb478b47a38a3a2bec0318aef038a041c578810d01e6028c16087a32a8e3b4472382ff06022bcc57f83b301d60e340b081fe9c8f018ca5b47398be20944192451d81b6018c57781c50bfa2c0c0868251064a17c42f78b0f161a551c0318aef021a071457e80f31da204ec88482ff06022bcc57f83af10010c9682d945b0821041e014851d15f6041c01180a301b61ce406780630bfa2c0c5778325195f122c4814325864a2bfc014851d15f6041c01180a300c6052c018801b195e0bfc1cb9355258932be037806315de06f428e8afb01b63e6a192c51d064a2bea28ec51d161e018c57780230052028c16087a30e72033c411c0eb20011ce628e8b0f00c62bbc0de806f0bfa2c0c08684870952128c38f8b05160e1e9c1ed842508110c9608380db064a2bdc0318aef1d1617f4581806315de008c01480a3195d041e06d851d161e0c9457b806302964fb457781bd0bfa2c0c08680f301460b341638aff15f20c041a181071fce056424b848b0a962c2c5838efd09ba3bd228ec32515ee018c57781bd0bfa2c0c08685f1093214744118afb01b61ce418090f715fd208e28e85fd16060c9457b85f100c62bbc15d952515f114762fe8b03064a2bdc2f8806315de03cc01180290146147472380d101ba036c1bd80cf160e2bec18084a1093a2bfc57e8b0b160a0eb47e088229c8f17f45818499064a2bdc2f8806315de06f4037810d0e3a1c7c75b87a71c8e2bec128900a9c8f018c577832515ee1ce457e830115fe147405186028f2f3d4458247398bfa4414581451d8bfa2c0c24c832515ee17c40318aef037a01bc08680f305fe3b441bdc5fd1606018c57780f3004600a405180d101ba033c58384a1093a2c2c7238b04864b00bc28e832501b61e5c57d432582961474192802f06f63f9a192c5fd1606018c0178499161e0b2c192824a8a3b00bc28e82c929ee090a28ec06302964fb4017851d01ba036c5838afb1e1e0af480682f706560efc06c8af28a3b147458685fb0e7217f45818b0f220b12647f3c06315de01bc0de8f9b81e60434768473985fe406228ec14b0bfa2c0c0318aef004600a405186150e720b2c28e8caf890e122c48180ce8a3b018c2fe814b0c2a1ce416587a315de06f4037810d1f1a391428e8f3c8e734fb430545ff893e2c1a2fec73900c62bbc095806315de1ce42ff8af715fa0c0457f8fe7195e17a417f810d014643dc2fe8afb0c070eb41ca45fd80c62bbc39c8afd06022bfc2fe83af200117f665785fd0c0604347f385e900c62bbc39c830115fe43dc17f80310036008c014802f01463e6a2fec10d1fce32bc2f4806315de1ce41808aff21ee2c3c3298b0d195e17f439c82ff0062006c0118029005e028c9688396a1ef0afc1628afb15f2036c128920e8bff32bc39c82ff005e181c3008f0f0bfd4066a2f862e9fcf32bc39c82ff00c62bbc018801b004600a401780a3221204ecaa58afd15e62c3c87b860315ee0c0457f82cd075e3e6e968838c9d4f2bfc8798af89cb7018c57780230052028c72d4caf806232bc20c4e5b9fce03bc57f8f6506022bda720c6551fc22c3a657c73905fe018c577802f019a02ec1258af706022bfc57e910520011ce60318aef021a03cc39c84870956129424f8b0b160a2c1c0e2807301ba3b4239cc739160e018c5778caf02762bcc8808f36995f018c8844739995e1ce45854caf81ba00c420c85e909ba018c577810d01e607142468ed100de30345788af702121822561d42f16191d563aa80688fbf094494c8755800a08ca39cc0630a0a4422393c2531d721d422cac72723991476017953a880f0434079802f1da20dee17f824685ab0b2c30382d4864b0bdc96242d584960bfc79e41078e721d543b187351de2083c180825d04660b541bd4063820a041c031851d1605018e1928063161e0b1c57c810d05822bec0818af1059a2bfc1a180db020a1654037810701e6101c0ac87371f1a125c7cd8b0a880f0c940318b0f05962bdc1608afb04a20b1c57c87df041e043411a80db0b2a040c578806f0a9632bc3828ebf0922122c2038b05160e4a6470f8ac2995f0c940318b0f059a040c1638af115fe2be41a182cb195d1f7e1928063161e0b2c57b810315e20b3457f82c715f20d0c107810d2a9d018e2ca832502062bc40378107020a04343ef8afb05760af457c8af720321d4c03185e91dbe094c5868e5b1c822c0a72dc4991d7e03647534063a0321d4c19287df15f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17c4581849f103203160168418814317a415e913f22820284583900d2a0e0b9a050c5e922822be405180a1161e0af48de80c516061c643ca8b0a81430af47fd8ac105d5018e8a980630bd21c240508af71dea44fc74e8af5007a031458185eb08522c3c03484a90e06041c58240c5857a19442ff40a180c6454c05185ed0bde2c3c58182c11f5d018e031805b15ee094c42d8afd00c602840628f2e8143016c57b825300ba2c0c02c810d0c2a008c0518aff28220ad488482370916547c57e8b0715e60efc776406380c6094c12b8af715ea2bf415e8ea91c8e38bc579406380c62c3c8a986150146181439d8af70c1e0adc0508f6d019e2be419182bf00e23b7c57f87571de21e043ed8f4b025a2bbc88481c30602552c3934f4b88722c24282954b22522c2a39dc60500c6454c30a80a31eca105c92f4605a2a6028c3028af71dea0af489f8af51d3a1cec58188190ca22c1a74ec02301b204347a58af2902b3a74122473b885200f42438f7e8c0b018c587915301460adc0508f6d019e2be41918edf1d921c0c3028b03093208da302d52b102a01a2050c2b722a6028c0668487014208dc58188192a5908de21486ea8143008c051810d01421e9475b8fdf0265018e8a980a300c60b0458380cf01ba121c25684a9095e2c0c5828b0b1ea201cc3d28ee51d6e1814384904b007a2bd489f823715ed1c26129825715ee44fc57a46058146454c0318b0709522c142568b031ea21e9c38487a51d6e3b9403984af1616121c21b80dd058208dc57b86050e7654d45778afd1c5e400239dc023000600fc01e8b0115ea3aa410a90ed05fe0c7c39d42378046028c894823715fe0bfca8f83951f870ecc5794fc195f62bd47dbc2bb2a793e6e17382751e9d3dbea9b8b048f47122c20d8fb68eab2c0c57b82a901ba121c32a8b0f095212bc5828b0b00e60f6c2128ec70046028c0e28aef28561e943d38eb70e121e8c3aa4f5983762bca7a2cb0f09522c142578b0b084a0f6c03980dd090e086c57c82a71d8e3b768218321838a071c19046519dba12b45878f370ca22c3279bd42529113b7676e80a323793bfe282851922113bd60518f651dbb49e4758c0eb1cb72bcc723cafd062a52da701c03d01a2051c0348af304aa03ac57d4c318552008c05187071de21f7c88487a385fe04ca3d0c3df0cba2c3432a9267161d1db6213842f293d1cae7138b008e53127431645fd95f206e4a8845bb80e62c122cbc5f91c4a179a28ec1330a06143c701437f86fe2bec5868afd0a3a2bcc01180a30b2e17dc3948b090276547c8138aee8b2f165c2518eb08b2f128c58680a30b2e0dfc57d82a9161a17f457e851d15e6036c251872916121aec26486290b7617a42fc8b0b16061db40dd83248e532c3457e837f15f61474391c14715e5180e8a980ce8bfb128c05185fc8a3b128c05180ed0a3a17f6128859795ee165616585fb237914763018b0901da036c25185950bfa2be43818ef70b2e2bdc165851c8c0703b42518f368bfb128c2fe8069007e00f4aa045fd885e109c5808b030bf238922cbc02301463b247b982ff03522bbc1808aff059a0ebc7e1459581da128c0518079058e523438d91f922111476051805b0bf650b489a8af921d22bd2203c3df24cd0dfe25180ef05820dec91e8afc86f713142bd84c88647036c57d82c1057a0aec5878af715f217b41298edf0eb61e9c1918b03085244b2191c0db15f60af457b825305822c3c2f682bb15f23b7c3ab87db0f020afc57f810d025b008c05181330a320bfc58586d91e8a165c1bf83410a9603d2086c0d915e6036c57d80dd160e028c57e83bf1dda4422050c0a301a20374583915301b62bec77f8b0f1032033c581849d01420f6c58241078f3a50aa07ace0515e1028621490e680c703bc77f402380c62bbc2fe8b03020e2bc401184970922122c5858b05160e158c71090008047018c57780230052028c1918b0b014203d458784af019e240c0868e4715e504362fe8b03080e2bdc2128029004603d458783231616500c57d812d24ea17a40318aef021a02841bd95471fa2070c7f08afe825b03d4587840715ee0c8c58580230052391c579940304a22bea07ac06315de40040508323161603d457d806315de101c57b837b021a17f458185f11de903d62fe8b03080e2bdc2f88323161602841bd806315de0434011802904a20c940db8af31f0e53cc58340a1880e2bdc2fe8b0300c62bbc086851d0142165458785f104762bfc15f82c515f62be412886551dbe2c1c3ad87a71dba30c45828e1f16010286066840715ee0c8c58585fd1606018c57780f30142037406d8b0715f6396c16082bb025a2c3c57c87290be203d22cac40715ee018c577810d01e60b341638aff15f2070c18087a08a3b101c57b83231616041c578806315de04340798563160a01cc28e8595161e0b3457f81c31eb116560838af106462c2c2b18b050a96101c57b85fd160617c47b7451d819a0c8c585806315de03cc05080dd01b62c1c57d8e5b025a1c8c3d6851c880f101c0838af102160424984451d820e2bc42fe8b030a96158c94d8b04880f147415e8afb01b6018c57782c915fe070c1618af900e2101a28ec10715e2042c018801b004600a40178243146a09121bdc0230052028c06880dd019e12845834323805e147457b85950592) (ReplayFast.packedGroup 6 0x30c20f95150579030e15b8b0700c6028457b82a904a2036c9498b0f06fe0b1c2f78af91dbe1d6c76487a70e061034003929880070adc583806301422bdc154825101b62bbc57e82c30bd20c84587837f22a610a411b8497161640042e0800315fe38e41d780c2800709441808a5f0eae3b2472287032392000c94c432180c6028457b82a901b60c82161c06301422bdc15480db05862c3c190c4990e710b0e57782b7160e018c0508af7055209441bf84a30bde21ec7758edb160a2c2c80085c10c562be476f8ec90e06411c15ecb0108da130a15bc40500c6028457b82a904a2036c05194f30eaa10942458b0f0dd617a415b8af900f20b1c067805915de0af44198fd0857b070c1618afe856f028457b806304a20aa424580db084a1bac2f494f3161e10143aa820f056e2bfc16682bd05862bbc803807700f62bc458281c107b62c2c2848c310ec21ebc131815308890b0e0e28fe116150afe2ac816e857b028457b80710916109403182a904a2036c7e842b781422bdc10780710916109403182a904a2036c7e8848b084a018c0508af7055209440dc82330eb63b243819299000e406a0dcc1c30e51028605082c3059618ba063c43d0c69028602d806301b6028c0508b071dae2c1403981b91606031c24883db04b209541bf8af515fa2c3c89a8ecb24fe0c5415685e915fe2bbc0e186f483730284583805b0146127c30140c781422c1c02d80a3018e2c2c2508602818f028458380630046028c0638429084e0dfc5848b0f03720f6c24882ad01b601cc38f87590046028c1578af31c8e547a157c5cd0982116c22040c7892201cc0508b0700b6018c06d80c706fe2c3c1568edd0de23d242f4803d226a2bd20dcc321038a5472063c0630146454c06784a3161e17ac15692651dd5028603182cf014253fc58640a180c60284062c5fb1d8102860508b0300c60b3c051950b048a3d148de40a19e6e180405184ad2379018e57d8063161a03140638b0701422bdc15e86010ca102860638b0715f6031402e80a306f602842478489161e2c14160807b019d02861bd8afb018a017405180a1161e0b04301418d86025472050cafb014206e457c82af018e2c1c06e818d00e23b9c77891cd0e3a1d8c38f8785041e0adc15f864504c60de457f418d83722bf457d8feb03190dee0dc8af9041e0abc57e80c7160e037457d80c5019a121c25584ad16162c3c15b94e1038a2bba15bc0710e3a1d8c7cd41b98372093c7e041b9818e2c1c06e8afb018a017405080a315fa0dec7b681b9090e12ac25284ad15ea2c2c5828b0f041601cc8f982b71d6e17f4759437b95fa031c58380dd15f6031402e80a100c62c340518af900e20abc76f8ef11d6e0dec2ca80cf090e12ac38e8b0b0bfb53848e98aee8b2b01ec7f9885c86f72be403880dd05820afc5878aff031a3da20dccfb715f5031e57d80a300c6031424f805d1eda0dfc31740c5818e03140dc837b0bfd102e1bd91b5099106e639380c5018e2c0c0dc8b0504722c0420f8b0300c6031c06281b9160a08e458083d506fe2c3c24c80a1081618147728c4d0b2a0bac57f8af3057603642fe4595818a028c12782e51f6a2bd20dccb0300c603141bf8b0f0932031c05083db03720364579859508161e7c76682eb05ca0aec13a8af9041e3d3a302c4991e9a50641078af5205a2be22cac4270992173458441b980e6018c062837f161e0adc5818499189a0bac1728afd057609d40c68af90e3a083c7d440c5818e2c0c05080a3160e06e4582859515f201e47b68f6515ee1c2402c8aef018a3b4c15a873a818b06dc0e180c48b2b2c0c0508b0703722c147a887a51d6e1c642ca8af7055e47343028ed30e530bfca3c8aee8b2b096c0dc80c700c62c3405185950c691c660dc8b0516062c1c38c87279e262bda38cc25b01423d443cf8ecd041e0abc7698f8315fa2c3c0c68f4f057e3cd20dccb03160e122c21280dd018e02840dc870915f20bac57e82bf15fe06348b995108e13028c90a8f6c8373031c051807b1eca2bdc58180a103722c3c16080cf00b22bbca9786058916037412d8afd075a2bfc0c683012a223bc48e641b98916037401180a3056e1ca41278af515fa0efc1d68af315fe06e47db8af92a223bc477982ff2a3d031e58180cd0c0a0bac7ae84870142018c3848af72a022bcc06c80c7160e1c6458784af09521c9c5858b051dca01cc894873baa0a2bfa38cc2b70e52093c57a8afd05120eb457c818d0e323b4c7b740c7aa022bcc06c8487019a031c06080a306fe3e2424e8f71161e2c2c58281bb00e63d5a394c0dd29e11c9e1bf84a90f2e2c1a384cf5d0da6018c58694e50bf62c3c3848729160d1c260668d1716161c6457c945f2a06396a302c0cd05d617fe1e08afc820f1094a7e40c59f862bfa050c0a115ee17a40628f83161e17c458190c5020e2c1c88d8e27093e0dec2414461aa3e2bca083c0c51f062c3c0508af70be22c0c2f490c5160a041c5808e25019a0baa083c4b1092a00fc216846123d103160508af70bd203147fd82e7161e0aec2f88b03218a18ca062c06301422bdc16f8107160e09d42f480c5160617c42128b0f025a2bd41448e2b064712a4319412d849e082c01e8fef29f903162f480a3218a031408684ad161d043631e862c818b017406280ce820f17a4051837f161e)) (q (ReplayFast.packedGroup 6 0x3dcc5788af906a23f62005c07100de002c57c8af121ca08ca031c003000e2bbc0db8af32202071458584352a2d00260038aef000609440c64001800e2bbc001818d0002002412a825101422bd410a8af68013000c068800715de2bfc0e180091dce3bc4392806315ee0c04062800f2391018e0008063007a2bd410a80030172090a031c001000e2bbc57f81c30006034400487ab0e06018c58080b90046028ca8f8af3220249fc0618af48013000457f800715de000c05c80b5004601c4039800b15f22c140048af5042e50fc58080a100c61c0c76480c524fe2bda062c3010465028600180b904a2090c57b40638006008c051815322021182004c001000e2bbc57f825500122bdc1808850801354fc000c00715de2bfc001806315ee03d40628b011206008c0388af9043601cc5828003016a50fc57a800900020bfc0038aef0962028457d80f101861c0c39091c88187095400180d1017601a4a8480c2818b001c5778003018a06364118afa818b03d40388af9000e2bbc0018903018a1e74a86821b000602e48a09489037103163819047161a03148a040f5800e2bbc0e1800301a202e43d58ee70e063b940c680a101ea2bec5808153208e09545868af523ca44d40dccb030bd21e8a0c6c00715de240c00140f5800e2bbc0e1800301a21eac38180bb016a02cc01184b101422bec0788afd06160c5c0568af5007a0954a848f4901872c0c21b8ac2815b085487640a19d62000a031c003000e2bbc09d8af3221208b457f81c301a2008c05186a11d1608ec1988af10bd21a04179816d1c0a15dc03185052361018e00180eb15f60944880800701a22c0c85484251fa2158c2dd40078006001c0758af315fa018c0a38b0880c7008c051851c800f001c581850d1612028421a8063160d02860038b030a322c2c2868b0915f602b457b800301a230c43df8063160e12342d584bb0f42197488886550ed62c32031c00716061434584800301da1c8a003cafb015a2bdc1548251000e1c0c3ce8ec900c60284061823500261032050c0070e061e740318afb015a2bdc154800304a23b240118b0701e2122c204801304660bfc0d44063800e1c0c57d80ad15ee0aa42128427160e2c24061850900c62c2a003c023014604cc57d80ad15ee094400180d1016a02cc01182ff0d42001c58585130a122c242138e0300d22bd401f82371c7a43b45804007855209440018497014206ec5799101084a041c3ef800720361d6a050c00301a20c940618b07084a0282056c023014653ec09940a19fa200040834063892e1e7400180d1081e1044212800d22023d643d5400380062c0c0c6806309564994585406380062c0c0dc8aff00c61434a8740638146000c581805d03722bfc8798af900c6063457781bd15e201dca9080ce80c706e457f818d01ea2c1c03180a115de07147208b0a814303d458380ad00062c0c0508af700c6036c286851916122c2c21a85ab218a30c458287bf09761e8488841b9831a000c11c8b02831b063457c807901ea2c1c0018b0300ba018c05181b9019e0b1c76041b980c6000c58180f5160e12b4760418d81ea2c1c05680031606018c0508af70552094406d8071241e3b9c2f4870702a62c041ef91e71d81054e01f842d29f903d605680031606017403180a115ee0aa412880db0146127c07a837f22a6033c1638af900e2054c773920f0e0e17a4823872a82a703d40018b0300ba127c0519153019e0b3415b40f580062c0c24f805d00c6028457b82510146063415b90f315f203d43d78ef102563dca07ac0031606127c07a85e908320f4c0dc8b05015a3de422040f583722c140018b03093e028c02e818d056e43cc57c80a115ee083c0568063055209440118edf0ea63b343d682630682131422d84430a96054c07a418d83722c1403980031606127c056805d00c6028457b82a904a2036c05182af241e063475342af80c6028457b82a901b606e45828073015a1c7c3ac80031606127c12887150bd210643b683d316121434577813b055e2bca0c6c0ad00c6028457b82a904a2036c01180a30ea20bfc0c642b795fe08e60e181c729dd06e60018b03218a17a405080031606018c58781b915fe02b457b82a904a2036c11d8aef0a1a14645848b0b038e08e4586843929cd08e60dc8aff00062c0c056806301b6028457b82a904762bbc28a83e5093e390c11bc023014604cc1868afc8373000c581849f015a017403180a115ee094406d80a321e62be486285e904723b7ca938b011d9200fc3819299085e2c24286850515de071458540ad815a44240568aef090e06e4585848d2a8a2c1a0dcc0030a0a2c0a056c0031606017403180a115ee094401180a302660bfc28a850d0a322c24585848d0936124c5838b0f160a0dfc8a983e51dae10e41638af91ee63b243819299208e00dc5808d6b21d6389a001c1b9015a000a0dcc023014608dc17f951d000608dc0dc8aff00c6028457b825105520adc58380c301b61bac05181c5036e2c2c5798afd2a2a22b2095c2ff0046028c095951c846f0adc583806301b6028457b82a904a2030c11b837f161e1bac20f8b011dc22c1424e8238818717c415e4003800601641618491092e2c140618b0a85870adc583806301422bdc154825101b60c9439c82bd8bde0dfc58740c3856e2c1c25080a31dae) (q (ReplayFast.packedGroup 6 0x6243024e2f80da5182715c4d1292905d60e881749c1303a4a5a441b8836495a6a3c4a71a8d380e1b193d08d5b13643564dd385ee40726e0c3e525a5331e36893ca8043160498240198032008254cc6a1153132be17a90ea994f18b431984ad2511328e1af9358994303948274c4f80a63a3a626c11d024201548644c4984f251d2577c36306d2494a1dac1d321e50afe0ea80fd032a0afa1d4c3a9076928ce577842714652bbe577842f086a36fa577caef1b8130ee42b8d948f170b241244785a1c61e2c3c24979896210f4607468d8d1a25e2618c1eb248d0c6e18d87ec985f435c9994c0d8eee51923f9c3790fe52e5e2c59220962718fc32f4b0f8d2e4b643088b0d8bc60b2c93f4b0b99c61aec65f4b0983d6486a583d14106a9176e2ed8524960b18dc9b04547847e088227dc54709f52c0e2be8e6e960318fc1c84aff83ca438a57ed3d505452bee31c92ac83fb15f40fe4af98d2e2bde31386bc873b193c1ce43a18cb60e8257ac63910392bce42d90d095e31e2c8714aef885a374a561c62718cd2b0634082f305ea05b49f447df93da27544da87df125d2a56663813b189d29f625184c88e9b0bcc084943480870934105827d00861d3253dc69d0a49297e197813293ff1ab422a80cf134f169484c428780fe383c14349038d3233ec34148b18c6622be31688ad858e192a32fd17b0cbd21760388ef88ea31d445898b1490b7174c9b885d690a703ac1024851a9960f9a424c52501f64efa419c2710441208e02a84f51cc2048a40cc15103ca0dbc74b906f28c9200631b93a48fbf0dd448747db8d1e1e963428f0c8f2f14c43cb467b8d920bc433d479d89b242422f9c7f90fde17ca3cbc53b134d1e568ba862e8f0b14f4842431b8f22438a00bc2cd03b61e543cb801706360e5c0b2872924e50c6e16681db0f2a1e5c00b8367036203f41c090550f3a01dc35087851fc249ec18d944d251a014c2f147858d420b340ed87950f2e005c1b381b101fa0e0482a85990ac615843ce878500ee3f842fc8a73063a0bd429287a114b246ac26080f1076b0ed436a47a182363e623cec01706da18f43ce86150f420d9c3ca90d28f3b3f8416684af00ba016c34e9480802f0b340ed87950f2e4a541c9836302ca05840d892730d421e7400b805900ba534409147a1909222bc1c888b08f3b0b340ed87950f2e0e4c0b29273252a12bc1b181b106a205841798077237218cc3ce84bd14b212123ced2f508b11e5e0d6947110a51e562bb857d24e51e160ed82cd095e38e487980771fda51c48b185771df91e0607594368edb4adc946418d836e179c8d5804f051e06323b5c6e70dc60ce23adc5fb28a91d6674a875790521d563bb87cd275e0d1a3a9c16d02e607542b3475180fa2c4c617827d18751cee03e827919e11ce605c8ff88e57239408a8a028137039404d47298dce46ea393c36f06f229f216ec0df07360d0c16e4723892643f238cc1070916344238ac1ad009a06aa384c07323051bc608092f08dd7167c2ea849f0a4d19461b0826b02d6173c9864645a94e1dfa31ad08f1d2d182e07e816e8c0b03f40e4816e8c0703942ffc04d012d17f647e8203198116ee2c590da8a9f4b0c2a745518b1644e42a845958c660a8425491de8ab3167484c451d9aba10b46ab44f989f209541278ca689f3328c1288ca0898b1b24997446184d60d8415044458c6e4ab2221d31721c20e0408191410661104626d84150a49103620a860a87fb48d41aa437f8062007c08e437b822a238a192c9ff022a2382191c60121890c86623813717e50c5e1af83ca8627075470242c385e62a5215ed401027e05145cb42b79ace18ba157c6e706ce424a131c69b1d26409419540ad80b602b2121c70b0e06204c25a94868477312453d423989a213e211bc63b00fe4c52119c63d0c5d08b6401837902964254412420f84d618ca0dcc31307620e520dbc44f0c65063604a80e91cd1054e07480948257160404883fd090503d61b1901e818b12340e387aa8187048461a40b581fa50ca051c36707990286367918880c70384804402380a22992005c3230c95001e03a8363000d0026073828b2239001e04893d0800b1124316400388e644f2000c00715de4004000800301d62bec1558aff054e2be41568b0f05522bdc05780052a361c0a002c00301d62bec0028b0300020aac57f82a915ee5424a8c400580020aac57f82a715f20ab458782a915ee53dc70440018002001c577800312060014581848d1dfe2c2a002c00715de32bc0014001800a2bdc000800715de04ec57e8af3061e3eca002c00715de001457a820b0012008c3818ec904662bf4000800301a204ec0958af30f560ebc0054023800a2bd4105803d001200040038aef0006034405d806902762bf4579910101d6054c0838afb16022c0c0318e250bd247dc7dc8c0c800b00240038aef000602d4011813b15e64404050870302a62c04002875b1d6e1e9c051807100e62be4a598b048147000c0038aef02762bcc880910901a2474c5858505160610947e78106800b0024001800715de04ec579910101421c0c0a98b0100ae00140758afb00022bf41d7910904660bfc400950c800b054c5808003016a02cc0118209000a00d408383df16050286000800715de2bf409d8af3075e002400180d11d92002c3d5812b037a) (ReplayFast.packedGroup 6 0x17418d868506c20da436487eb0fc60c8c8678587142623a4999852b0a5e42d4503431b8c8a28641b083690646433c2c3814b0c8a0d9402e831a95af0dcc36288170dbe3bbc33992a486372b5c85a852b13a2278450888e7266607ac18d4ad78d8a4ac43f5881710523bbc4e889e106e619b69b292a4864719b426c86d30ace0da41b090410a520f9425285230a56017457f861506462b5c35588070d0a4a848ab89d295af0d941b084d91c860da477a874d0c8a017450888e713c228644e881eb06e61b1456b8fa495ff3034336476d91ce4a84474432387ca129482083231c863bc4193466d89b20da41b090410a52148c1b2866d019202dc0b3879d131a0bf400e913b1c7a025c8ae46f986de5192336c4d906d20d8437c464586d20d84322869909b24f142cc85451e19191636886d306c20da43b6864500ba0d9433689c311ae274c4e489cd0d8a520c0f58789074a0b6c495466d8da21b4c36486450cda237ca418789186119b63648d870cda520c3c48aff13fa27c46a78a128cdb1b245038a0106e607ac8718fa50f121e1c334866d0eee380473e8eff2549361e4eb89dd13b227546a7d4830fc61a1c1f784b30a5a42e42da817f234530c647488e311b230b61b98e88976b2f0412c8bb0912b2f0409b8c2c909f360c6aa86551b0d1db634c84d906d20d8484894570b4a1be6677868287431a1c499405d80ba16941d0836906c21be4427805d0b320da41d086a1112a18dc26c83650da61b443bf876d176a452c35e862724f643147d5476d8da60da41b083a110d613649fc844b0ed92ed61018121067e4db446e8c85198205e45fa484f80ba166444a85490da60d841b48edd00ba166444a84d906ca0484101884f0062112c3a98bb52351213e02e85990b0e213c36983a109b24fe4946822906ca01742cc83690406225409086d306c23b742f18bb58d7630d2412c2db097230c202ec3a10d42136436993f906d20d8483b8567208242a402e83e5104a46c48db8bb51d0d209641284d90da6159c1d0836906c241dc82090a906ca3034191833f064d303626c86d30ace0da41b09077208242a41f2805d27f246dc2f18bb5845235aa304c609066120961d083610da641dc1b481d30df333bc93d43a1976a0d941b08369112a0e8437c838f104a270446a83731a9e26f40f58c0c95e32bc48424c0d91aa30344dc4d4f91aa26e42a281211c8120965da836506c20da444a83a10df214ac1b78d4f257220940f288e89a9f2ed41b2836106d222541d086f906de0e3c0908d4f0a8a239c7208a049a9f0da41b2820306d222540908bb506ca0d841d086f9071e1b4c76e836f1a9d2ed61b2836106d222541d086f9071e278c4d988d913b20de478989e10a8a048410189dd022a079c5da4f1386ca26cc4f1836106d222541d086f90a56209634983790da6209473c8587100e41dc3bb94169c830ce408a8bea9a9f0cd472046f993860e3c37c89d311ae27344e489b106ea07ac606c121040604545da46f98a5615144d889d311ae4c044e843a18c6e0da41b083a1138e471c26c844f28ae317c45890c7208229ec2cb85e287430d9431b83a113ae22541b083650da60da41c783a11e6e18dc60683791e263cbc8e3844b05e2136420c8d4f0d32147c292858702521be2797c3650da21a7457b8d4f866e29dc6c24c0d89b23cd45404b098a46149c1f284a51c910e8679b836f0da60d841b4863706ca353c1d089fd11ba2c240f58587232a41dc3c4814b18190e861b2836106d218dc79b8d4f09b253041b784d907423cbca3243a18ef61df43bb87e910621e2494b88e903d60e842d94d4f8da613647a58f1314261a4c8489457036e161c0a58d4e9e971b4c36889f7278a1664a4285d7039207fa7a2c69d0d0604243a94f3786c20da431b89b709b23cd684891c709b2169422794570c5a431c4588cef14e6178a797c14b28ad3c4e2258521a07a16642904f0da082148a77fc58724712c2694b8b09105227dc3bb941727893be6304832c9d930d9419f4d4f84b6353a720cbeb196e04d46204c4d8d32526429242b5856a0ac468548958da21b4c1b083690c8a0d9444a90b51d96313410180fb18020ce411d489586ca18dc77c83fb0da21b4c1b083690c8a0fe420084d927f214ac720858713fa27ec41289d706e60dd444a93509c831b4c83b8e4106c20da476e8ef907f2100426c8eff0a521a0c0848ec89dff1b4c1b485411df213d41b08edd0da21914350836506720da41018c349df313641b486d3219213fc77f85071df13bfe36984d909fe0da495a94689df34ad4a48811c8a43136483b90410a41191626c869926624e9ca6c854308020fe43228e570c4e148488685249deb0c241c74ef386e62092778c1d319dd3bae4e689dd111e284a770d46702d93b7e9e28599286a176276ec509208241da76dc6d306d23b4ea488c4c9d974f142cc92fc9d9301745328219043e178c760d2670c5d1d4e3a9856c9d6f04240b94eb386f21fc2758c63927011e160f7878488870bdc221444b88964142754c07129413a9e1b392be998f15f46634e9d84a244aa747c45d2a6113ee2bc84fa83fb1b9c0fe4e8b8916463a206c69d081939be0e58eec9cb715fc9d844478ae2111a723c039290d391634e944c80b7016ca164019805a0062720c57320f5180e0cc86028c0b)))) (q (q (ReplayFast.packedGroup 6 0x34407586ff0002122c5f38039037e0aac0f68f3904363042023c36106d205c409083650c8a0c940a88c91008e077439c905705ba0e4c37f404786c20da4322832502a220e40b881210da61b442ee9143284e0a4414c829701d2033c1528c71192a31fc63c8c7301be011c10681df02221c2200ac36100ba0da40ac85a102e2048423281e306ca1b4c36880151fb20e4c84181ff059a17748a194270c6100561b0805d06d205642d081710b3e04841b8846503c60d9436986d104ea00542ee81dd24aa034407280eb0dfe0b745d58b9f17ce304c00082b100722f6418082511e7a1c8412142dd8c8a0dcc16ac9db09ce2762158cbab173e2f9c6098001037e0aac01c81ed1822086c9358f3910263074245870f18161c9461282d48437116c23191dd180d07b622f8552802b0d8402e836902e20484710914300ea509c1488299052e382407481ed019e00541658630802b086c00a8c71026a308a00ac06f02f203dc6158ccb19ba32946598cd3195a0f5c0238301049a005210dcbbd17562ffc5e48be117ce2f6412682dc83db04844398df482b30da41b8846503c601741b0836503da1b4c36885d711fa07340ee812102b232746458bab0dae1b6408a8645276e27620acc6d30da2175c47e81cb2892149c0e681b30ba604840ac8151064a2ffc60d837306f20d0c36c8a2f17c230743508331043649ba0acc64517fe2e7c15880f914b605641ba8fc48c8b04544e442b198362e7c36c854d183a304431585c9089a509c5f094cd056217a4303952317b1154e2448f3886e311940f1805d06d20d841b286d30c8a161c2d0859f02e2278c506888513a6220c44081e509ce05445038c711c563c0c39c85c124aa04740878e5722420e4c64b80d101e6206474b8c2318fe322c39e82ab06e21f2c76884890aa5191623281e300ba0da41b083650da61b440f685d711fa07740e581cd2892278c50689d309ce05445038c8b23722972232c1e300ba0da41b0836511d21b4446b88d90da6191447386992812119409084d11c561a2662694990d11119646b88d906e6238436388351e06237c343876d0ba617742d0859f03ba1ce482b839321c63e945bc8dbb0f1211943e288dd1d3249323b6c9cb0ed9191636986d10c89272e46b88d906e645fc19a813106222ffc47e8e210282332a47ed48503fe175a3b6c8d711b20dcc3b6838f066a36123b6c8d90d4247040ee85c101da2bc4293944903fe239c24f83e7039a5024198860108311c067158f030dbf300408e46a989a238a486846898a460dfc08e84ab01fe390a327c43d0c6519165788ef3063707749f141e386d20d842a2831b0c8a078c36288e711ae1a2c9978e7906e6204453087910c9e3c720f1c645063615142a0805d06c2079434486a913a2078c4e546a983ca139c5788a0a8d13281457889c88c8b0c6c2a0805d06c2191450389d328162832322c36911d10c8e30f929e863715042a2805d06ca278c1b2836911b2276c4ec89e103c70454354405d86ca0174322831b278a16640f181ed0a56278c95089e083db0da436986d1290a175c0e4925483c70c6c344852b0da21b4c1b083230b520da402e854b0dbe07b40f181150e02281a0f6c6df06361a2429586450da21b4c1b0832325620da42d4805d0a961db40f1c8e911ae20dc84283731de62bc44088a610936078c0f6879101620ab478e476d8da21b4c191870113a6281c364907e8e0307943628af10d1651444e446df86d2191436886d306c20c6c19193c5208216641b284d914321b7c35090a923620cfc380474d91ce045450247018242410477c874d18691b7e090838f067228945f59041026e3102344c36106360da49e290410b3240f426c8b08864715047658f0286370d941b083690c8a017418d86a1071e1db4507870106461a14950853911b623f41ba837313610c8e507836506c20da402e864506361a84191876d0d0a1a2495089c3136614ac1bc86df216a161c76d4701941e0d941b0836900ba191418d86a10eda1a743804a0f94260d944f1836506c20da402e864506361a843b68a0f14bb4a744e94a0f8d0a0e3c47489e311fb4c4419c8ae48edb28645088a250d8a0e3c3b688e7262227823b6c33915c50c8e18d86a10d3a19141b2836106d2017447e83230d8a4ac4507876d2622289452e92a08edb239c3b6852f11bd283e4f092a10a5e276247ec36506c20da402e864506361a74350832314221c0650789cd288e26f2191ca1314324ac49c989e311d207ac7398fa50a5e29b218dc7010da6136418d85690c8a0d941b0836900ba286447e86850b0e284c4e986c906451c0618d864506ca1c044f08aff142214ec4f74aff8da613642b485870c8a0d841b4805d13a20dcc57f86691cfa284461788e695ff1b1450881ef23011c06380853d0e021a2c34286c50da6136418d85690b0e01743f5908d23b51c06380836513b91c0634286c50da6136418d85690b0e0d941b0805d15fe1c047754aff8da6136418d85690b0e0d841b4805d15fe0dcc40d4aff8d0a1b1446b81eb064714f48c0431b86ca0d841b4805d02960c8c2c390cf06361a1457f86c50fd61f8c4148c0d15ae3bac46b93330a5614bc85a89c8981b017418d868506ca0d841b48aff0d8a0c8c2c390cf0fd620a477592a10a5614bc85a89d895ff0d844e9836513c6) (ReplayFast.packedGroup 6 0xd8402389c3002a031c02589cc818f0d841b488d680b31b4c1b2836106d2011c4e18015021e016447888ef213e14ac0f792f911e90166369836506c2011c4e182ff021e00544e689c903d6427c29592b925f22972025c1eb25f2274a023c365002a012c0238a7900ba0bc434786851cf2201c40787770f8a1fa402c8113022e27744ed886913aa0544267924d0ee612e4a32834b0cf60f642c4858d0b6a0ddc10981e90dd901661b4836511b1011e00a805d06ca0da402586c90d1e043c1b086d3052e4cbc31b804709a2031c02c404785fe2a1454188f9008e278a14bc6d306ca1a8c00a852b213e29da023ca2d0b16011a063c68f1cf2201c3bb80c71006278a0a6ce1f0c59031e0a889da80b323e485588f680970bc41b7804b257204d4182404b828604e4742401580ba0da400a80590532031c0a6829d05ba043c781836f0a561b4c368829711d228345038151009651942c387770bae1e24979429786de14ac158877728ca0a5c46f853311b50c6e254845885bb043c781874c853b031c02c814d0da21b4c00a852b053201741b4829d1432282c473815110061dec3be87451062077c18d9296853b031c02c814d00ba1b4436980150a560da4310829c85631b4c368878910520e7c18d888e853b1a3c1b794b10d4e077440388050bae1ddc700858728ca223c47481511419053606383610da21b4c00a852b029a0a6402c89d1053a274c78184d12206216c2c38375240a187c4e2429d80b2031c1b08369029a0ac4090829c85630dd452e429d85320d8414e8365029a0e3c19b8bea853b0d8402c80150532031c02e938b021e3c0c4e992b106ea1a4c4e8829d0dba0e4441488310fd61e4432c93b8853b0dd414e8587243e194c902429d8a561b4c36885d7053a07747d2429d8a561b4c36885d703ba1934a5840c780b205341b0836900ba005414c89b113820dcc06385871376235402389be818f1b44369852b0bae0774063810f1e0626fc29b89b8818f0dcc4dd88d5137e054474b868b0e7a38043e58eef0dba0d1c857863d0cf2096c0638554853305341b2910685231684a7641df94163a5c473414d802a0da40ef8701029a281c29b8a1884375374503414d86d201640a681df0e02086c3a682910b0e0dcc74a88310f223c74902865910350a5e0a8832485230da400a852b06ca1b4c36882908437053402c836906ca017400a81df0e0214ac36986d10436161c148c5d711fa04c40e6944929c5086e10d85370522237a10dca0b11ce079410d429186e6079410d8a0b28423a5210dc37302a23a5c39e8e011dde19b20efc0150a560da4369821b1c563c0c0ef80290239086e02e8369029a016410d8a07127a23a450694dd05b6079474b930b0749086e00a814d00b20dcc146821b0a6a24bc48789ec851b189ca04421b9266243c501414d86d20d8436980150a5605348a981df139214d44e2420d8c4e192a0f1c3e51d81077ea0486a109a238ac78188c12932148c626837f0b3e35ac72141b5824238ac08e4159939214cc4e2414d9d92005429586d30da205342d081310bae5124a5f414d86d21c0436886d306ca0da400a852b11fa0d8402e817100b209d4090814d0c8a2e9c03781590bba2fcc92a80dd1fb203940758beb00022f8c0df82ab007207b45f881b5051a2f7c1308ecd1d7e122c15e851917dd06d65f1829d0c5619545fd415986c20da40a68645024217040f28bb2829b23bc29b88f280b30d941b486d3002a14ac02c814d13c2278c0ac861f13a90566222823913ad05367818e2b09a21a6434494088223175c0e588fc815f19243164059802a0d944ec853513a9012e0a884cf287a5192023c1510eb1005602e836906c20d9436986d104ea078c00a8e2b1e0604748ff837f005e00a407d80ff01fa011c6118059009604ec6384059a20638ac26885d30bba325c2d0859f0e72466c82b8393224203445978c8b18fe0aac0e1803903da32548ee845b1e7249ac2458c9f192240a420c4047802a3c0c1b48e2b023a03fc07d802923fe078c88184d106e2119402e836106ca1b4c36880470e72012c2e985870b42167c890839300b21854a3f8e25015e3134a68863d0d423a9419c8a251b0902be2e9859f1e0638ac08e80fb005e440c2688e25189a534435083390496368c6cb8daf1a4653cc6af405986ca0da413a805d03c6119400a8f0323fe011c39c86d10da60dc4715811d01f6012c2e9859f0b42415c1b08393005e0dfc014919b224203fc88184d10b520164057814d04724772057c64b022229ea02cc0d100b251fc325405980b22e2c5c6865d16c9016602c80af02b2117c40987130f8212ec21b86431be505666dd82ab1ae905366b98de70caa378a02cc15900b212240a64159837e06f4629414d98c237b40de849500b10446814864a80b301bc01c8ee703da1c946308dbb1aea37ac79e825906ea3aba025ce210d51011e7818e2b023a1b4c36885d7008e145c4504047a20617747048f031c56047407d84d1189a53443508339228900561b8846503c601741b483610da61b4413a812102b216842cf8171002a016428c80471756302c03781110bba450c5de942705220a6414b8e09036a30445f08bc917ce301c24883db054e083402580df029a3c82088c36106d205c45d5805906ca1b4c13a87390b82495482b83931826)) (q (ReplayFast.packedGroup 6 0x3b525c6c86b28712d664359402966b21ac70146ad90d61ab2532c86b14c92cbe435928c870721ac1c14abb90d62aea25ec86b09792cae4358d6a957b21ac55e4b1f90d64d5257fc86b26b10086435802095ef21ac8904af190d643ca572c86b22252b8e435912295c321ac82b41f590d607d2542c86b1f0d2a0e4358e38819f21ac067403590d600d226bc86b09ad0e960f283a494f307ac4004a77a06e15aa53ac86b0196519c8d94a6793964a7a531d1470ce24cba530c36901261f3c0d7843d267929761b3858321a528be04982a0944b041475a4a0f9ba2371c2a68c8e8f0f0d843c34a0990d60d8c0b2916108ae4d6227fc401238a13fa501c09d2326277602785e693b712bc3c149cb8d8a27c24d9c86b0cda510c01a49b1a7122c124b1ce910b6923f69eb81b091ef1b1c70a48f581d64aa21bbd2e10c3e442c3aa43038c2a2c12178c2310c364962117c2f1045e0ddc18148f38afa0d9c82f48f1979a093c5e248e98d1e5052472c41f19ad23862b990b091bf30fc5f348cb828a04fc5ca48c186c64122447c54b08b122161b480930545220692283a290e70dbc5d6485b89ea296241accff0be2341a412c1f918f5206e340866d103309c41ad478f80aa4e1a3c3c26b212e0d6417981db1f3a41b23c2c68306a651ba3bac67f0d0218449ce925e8ee718b431982c728dd1db657090c08eb30fec2f047558c6e461a3a0d33525a11c8645084ef189d1c2675183f90bcd1c0610a85e28dff117c40946f997462cd40bf8179163d1bb62528cfa84ef09dc5a246df802a0a8a161c5630585157e036807316550d762af84a707d10b0e161835d1c091b5e244845f09763c5404246a980e201b40398b5a8d13135c27f467ba79a3c6a33cc6830cdb138426f80348c9b36bc32a8d5e8c6b249416c89628c6340340668324822315c437184d90d32166408885228c1302bc45845d788f6413a2c6c20f095241b22c4c6c50d9229d22a9c4f502410ff6134862e87630ec47ec435d87fa0d7229ec0792515145e0378f9e869f074c1a78cee899703bc7fd84a308163e0a24ac0b701961322248c4d90a4511961c7935521950f666b593f086f7069c8fa8174869704cc0e58cbe867301c41538ee6864b03bc264430580e201b45ac42dd9f46449214ec67f0c190a4e240841d08f9088631b881680bb09a4110404b84b608ca023c3fb0c52178200ac04b002a01741b4836106ca1b4c023829d052627644ed88d913ba270c0f382dc85271b4c1b083690096011c14e801500ba0d941928293126e24d4495893311960b7629884e6852f0a5c9cb8a0085270a4c4e689c903d62714296830485270b6c0f283a50f121cfc149429d89a2150c9d38c4d05ba0dfc886429383ca0a4c504829d1d2d0a4e0f2833913d2279c2988292864b0da44648369002a238c0f7836111ae012c47282db074a1e1c700894911d10b7634c84d10a860b7214bc53b0a62279a0b8c17302e24b7c08580310196106429441df87be3eaa023c01500ba0da4023836106ca1b4c19288e713c228440f581df0fc616cc25c89ee83bf27444738a0b02a2278450881eb0e7e1ddc3e681df0df24454087829714090c9600a804700ba282c1a58a108097011c00a805d0096284450583250697162c50c4325808e012c1b089d1064a0174505815106ca278400a8a1103d60d2c3aa90ee86e307540b8434b93a227841b98a18868f39d484542dda932148a16ac2ad28b23aba025c3250d3a00541b083650da2012c4e683d9138607ac4e2830512550a4e4f589e703d6139a025c347064a054400a805d06d20d841b286d3052627ac4ea81eb069626d4025820305aa14c416e89e685ab054463884e70a86279a149c3250d3a005402e83650da20a4c4ee862729b21af429581e705a90a4e1b2836106d2017400a8325068e1b44232837106f6189c74394d905260484101829d03ca2ed21bdc36506c20da402e8015064a1b441a3837b08cb1a741ecc52b15ed0dee412837182a224dc0f5834b1252012c1018c7109ce150c499434b86de1dd437c434780ba0d944ed8325002a017450481eb126a27a419cc53b06090c9600a836911c60da41b288d911b6232429d81ef060b0b6c25c924685bb4e9c99882b180aa1b7a14cd05d22aa0612089c3df221901668348a66808f0d8400a8047139a14f41b280591385011e089801500ba0d94023829913ba28240f28e970e8a1e3c8718a128533044c02e8365008e0a644ed878514190a660f3853d0d921a1474b86350e821d1c40487ed0d56195c2da4113802a0da4471853d06d20174470801511c60d8446b83650225012e0b9810b00620a62023c04700ba0da402582b10649012e1b48015008e0a74025836513b21e1450342b186d20054023829d0a62012c1b281150227236408988e8853b0dec50040478da60d941b0836900ba0054351810f008e0a5c02542998d423adc0b892df0196075446381d30c12106214bc86b09a213fc9b78d3908020a5c8a98212852f080c4de89b5137626dc19c88d5136607ac259815118da32fc9178170842735ac8dc41ed84b618ca08bc6290bc5044e2c58ef2818f035c0f6404b86c20d944e1804b00b30d841b48015139a235c4e281eb0972187c265404b86c2043c369852b213e00545314047802a0d840238059009614bc4e6404b86ca) (q (ReplayFast.packedGroup 6 0x28ae515837906ea295a515ca1d06e628aa7bcd30709053dce20988b09ee346147b7c66d0ad13d567aa8cb89edb16644d94f6582ca15dc26f84570ad92a46066930294e3136c7ed43eb8d020faa1b7ca7115220dbc5274f5d817202ec3254f598d8a3e2a55ac6c50d8e2ad2557c45707d529b6a64829a945b294c2998a1f94da28b41b98375143d0b1e31982c70c59259e557896696432c846c24a8f83ce07945474f578dc61b027aac41f19753d46018857308ae1d4a7a7c5fb0c5d3d36225857524e200d27a5c2731b0d3cfe0a38cc4984719fc34081db18452c4e3488b128b4711542d14451934e11443564f3d9f763d5279bc59f0ba93cd622686329e5f454c78943259ebe0c9251dca3b14713c8688684191afb35f42914d31882a1dd2697cd2f1a613c6e27a940c9bd707542934ba1849e34ea44ac895028204ec5d04a819bd610e45404b999732315278ac98d0c213c4e9a793ad00693c3686291e70c592e6e8ee88b0973304dc5cc8bb7083e2ee25ccc14102762e6420f8b9a9bd72a0421784351b9935f60658eba99db073c77e496b897212d44b54c5999aa04ec62c49758a7e14ec4ba4aa581161322540cced085a10c46f54967953612dc55242a992ce4ab44b44235a3e608d41548d7c8df31be41278a809b9337746e44c5ba8be1d6c3174a3b896e28ea228c451019d315662d8c549dff15e48da4ef99a4604fc6194ecba45a3b2a77ad5391e92034c5b74ef38bce29943194dcf8946183a697c435085e34ba6e4d2291b2d345668e84251a4133e607593fc858f0b1c1394ced9b9e10dc6e44c37986e093c1288cf8986f345412a8cec91bf30dc12888de986f2f6409b8c369a6334c42168d3a9de3339c5a6827b1a153bae6ac841f1aad3b6e2ae86829a6b34c420f8d349daf02e406482009da3476c4b74e299e7e080262dc42d083e316a6a0c0ef206930ee7148ed090af30ec42b8d409bbb109c6ee4ed587f61302768cda7084a366a765cecb1b19317662e86669d97107c6cb4ec99c964b6a2f9c5f316092a7e5858cde952f2a5c63f8a9e8deb07d438a43dd87ba1bd275cc6390f493ade29983769d5f01e403a91589d4b14bc2da4689a13a0feca6282290d1128a643b924d021e28a2435cb3510d600d274cc36f1ca93a5e31493da9d2b221447a8a2e9d231ba4a544e858a8236b2435c16110d6119273ec2511aa92ae660f8a65157139ce03f8e729cf34f142a44e73896a11aa72dc11511b5238e0f288e294eb032453a4b8d819a2e3264fc67f193d20961b28824822315140884c4981a631220f8c09f1ce5038607081f096071b9c581410189de0402225c5750895157e037855e973f135472d47a1833a13cc09044ed89da1e822cac5950c5d098e199826295834fe45cf459785ee2b02256c4ad0b2d2e360608b8c9ceb1a1499d4b0f8c4e2c3a4ffc4d913fd1c6621287188e770b3c39d4e73814e3ae206fc0df2a25018e0dd806283e306ec0f84b29965238ba5d5d3571755238e0f788e29bf712d46fd4e658d063e8427794049c8700c420a8e4299670b6478e4a2987da28a2635c0b7196531060b193c4966f079c2da4b21827e31024cac1d31f3905a60b489950ad61a04679499582d215b24c9c99313292a06a3e8b21166e31aa534ca8106de29a2731c0311c87136c9df4e41949e14bc5244cef99de0a6a71cc69d09a21504715910307f21d02714c4370852365236ec68b0db938865318e158cea1392701c93f0db937d626c93089be715c43a94ded87f22aea6f3cc691221378e1fb85e0823f228408f4dd1809e014c0d84d0789ba341a652c3f91949371e33685669b0f002c3174d73a1f629642f24101820229621d3c3a71fa535ae1fc947f05ea32962008ca498a70fdc6294d678c2a178215bd141056d09161228d67234d2c1e3688b069a0f1a849fa463b8c7625f267fc1d31f5933be989829e998310041094bf597ea05046604cdda3fa178a669d13b0535332e2b886d4902b4fbc40a4cb383e60d9c2bb815f0e2a0264a3849a789b2269a656c36723e9329e2698682994b135c51a4ca387120e2c0674c9f8d020c7c2944c9d802a0a8264ac13b188d3246345858b1cc5323e28a93de9917166498d42878c760a1a18bc381062d31fe31b94a298f708fc9ef4c7985560312639c6570cb2491a638c6c51cc90cb607d832c98a72cac33d4c4f8c9a368a626c2cf282930fe58f947e8eaf0de49ff858b02a21d5a618c54122052bce2bc84d11e06150457944918b321242530c57b0bb92956049858303591fc61bc8e011dde1fc42c39465029649b2514c58314c11c9e3238649019d016602c8a2900b21c9c52a4c2f8c8e4784252862c80b301641b79069147930ae1f38e42984b02ec06581fe91fb23f40d74a2f86d228ba611c1d70a51306e13e891890d7074c9ad481b90d6206a390c86b0e411a2643586888a7b21ac29e467990d619e2336c86b0cd919ee435867a8e8321ac3a0421390d6084a608c86b189d30364358ca287b321ac1ec446590d611925ffc86b194d2b064358ac093ff21ac4ff43b590d60ed23d0c86b0f411bc643586f0800f21ac0034bfb90d63b5a011c86b00452f7e43590ec979b21aca1f4bc590d64d1a51ac86b14692ef643594d4976b21ac9684bab90d64da25d3c86b281d2e8e4359072973f21aca294b9590d6) (ReplayFast.packedGroup 6 0x9ac4e3948b13f91db6096876d22fa1a3c01e863714ce45f435388070f6a0d9425987db989a0dde151807d06ed1db68be868f0d4e0aa409689f713d6203437d880722fa1a144a291570eaa2734235c63d20d90dde2f383ed08d50b56154812d04ea00f41cc917d273624dc425892f119224a449886ab0d1e203c3f48d6103c207a4355880f0fd212cc31b927705aa0dda096c2a9123e1db4167917d0d0a23a429c89cb025a28e451d8a16825b14e44e5812d0fb523a6154891f0eda0b3c8be8235128a26f44b788e8923f0aa44a9891e8edb247c1548959098245f43428953046a25bc3b682d712fa14e44c2496f896a4d8c4f54959855204b448f85e318b630dc1548959123d25a631b8639135525662958953a2fa05cc2608a67253e253c337917d26c6505412a8ada929f26144fb84b5271d251631b89f6923f45f4154891e92871ed496e8344923f3e74351833b123e25d44e587db1285247e7ce84c1253e299c4b58ae692131a74a3448cf8b9a33123f9cd0304aa357a154c579007a1b9c72687f30a5615e401e86e70552350480985dc85531a8c19d87f322fa178c62d86a3153a3e7429f82a88fe715e401e86e71dfe1fcc67c8d4122cd1fce8be803d1dfe1a8c2f185790e5205cc62d833b153a4ab494f874f8d9225621a2c931122224bc73988c885df27f44db89c70fe627e211ac9f70a722792112c7c50f6a1a143f591db0cea272c27289af121239cc55541738c6e18e44bf412d8c6e18e47bb89a4807b1a8c2f385e3046a09d40b9845b07f60cdc62d834504fe0bbc1c78a2d19fa34647d2820b007a08943a7870f10262d9c7048d83086a04b21a2c01521361ba484042ef8d4608d40b983370bce178c00a8c5b256e0fec1f6915322fa09fc2ca89a1071e096c7d98f1305de1aac40388cf0eee1f147d28345129d233e2f3823504fe201470088070f8a05cc1fd83ed143e49345268953137513c62278c5f0aea083c45884af019629da13fc36104d616520b9c2350bce1a8c0b9827f066e14841c7940d145a05145f5427f846a00540b9852b0bce14842f191530d464ad41fc8a6d04d200d41fc84f10ae609fa0b9c5e7046a14842f186a302e61364467891da6ee398417e935e919f08d400a81730d46179c2f19153256a0fe4a4e8a6d04d200d446786e891d735fc2128d8282e71a8c19b85e7046a148448e8e6102e600544d082fd281a165412d83ed0bc6454c8be86290d563c4c34e880700a21a0c3e282a3099a23d4272899911d524762f38235002a268435185e322a64ad41fc803509e3233c26886290dd237eca3f86d5020a13c453d48cf9e064a9c4504521a4b60bb60288460846b179c2f18fb3119e08d41fb83ff089e317c2fb82ed09b21dca176d153163e3eac33c42358bc6316c17286a3066e45f411a82ed153a25ba176c5e70bc608d462d82e50d460cdc1f6917d153a1aac40387c51f3a3b4211ac5e318b60b943518337153a08d213fd49d0a421ba211ac8cf0ae6179c1fc8fb322a645f47ce82351f6e38e42958520846b1a8c8be8f9d05520cdc11a84c112d62b9c94f42358bce08d420083f905d908d63518fb30bc6316c2f3840123260b9419b85e91a06348c13f8d5f16e2082c48f80430469246634e8bb4919f178c62d86a3066e0b948be85e707da233c84e8a9d1f8a2ad448c8533123a3f0c4a2491992322bec4b44fc58d0a1aac40388090f8a3e647dc863912393f0e31c87da9f833ed4956491f8bce0fe42f19153163e3eac26b8a72919f178c2f38c5b0d460cdc172917d07da2a7435186851f3a0aa495682e512da249c467891f096a46927d5c2f91f5525cea5189729f73493449a496f8d463e7495682a90a6625ba7dbc6a305524ab429c89769da338847684ab5956a257629989ca923f1b1c56f895d123d3ed64d486390c6e14cc4d24293889e317c4588f5d09460a4a544c4e51352476c5444e159c2a1faa7d9c5e315d31a8c314446788ce2c14086c43d021909fe1c785e7232645f45748d0316e236144c5827f253d3ebe13480269bf717e42e4862c92c70224047872712c52a862c38557021a344a546cd191b0633f46ee812c945b28b402c4a6f90221e444038777129625649418964949b20443c888070eee2934537928315192a2654489af155637ec5504fab8bc6316c4194ccba2824e0a15bd1411b0d08f68a082b7047a361a52dc53f0a6e2a824aac6e71995254e926837906ea139452d84cd2145253e4a9894f12aa3ea6299924c9f4b4f4c67e4fa38c5e18b413980cd23b9268613485948c6b268431a4f9f80f201d405980bf22b9268616d89a09ce3112406740a3a4f2028a4d4c6390c6e26a24d0c2d71341245616c8914935b18e431b89ac936326c47384f9d8c7218dc48d44bd897a38da518c3ff0bcd0b361668a30955f09a453648f9806a1bc407d852291df496c0268460820f00f408348eb91d623bc6fe88f8951f19b45574a31a5ee4f842b449638c5e01e486c8034919b12bc458436f86de2334518490d83de258a47dca8f11f607bc4864f9b89b253027ccc81d1c422ad27bbc539135523ee54788fa91cb3ddc21688e49f170fdc01a4f898c7a317a7c3c1f520893e0e3178e110c190e561aa839503a70d540e9835a9eff43147dd862c85bb079416e4ccd8ae21482601cccd0282300a52bc0cb1735)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1c57886131ece1baa184c0090d460c5c29585e722a6178c8be86290d3e18ec1b291b5061225541df82e11bf6132c316861308e20c5496644cb89962ac4393463b9f82296a18bc5e7062e0024312c40122a60fe4109455986ca0a8c65083d0862f23cc0ac83650bce255429085e727160fb48be86ab253e201c3e282ee86130d9447986e705ab0a8c6508051046b0f34184901683d30e0418b8cf9079d056647986e70bce178c35181590da60d7c0f085e71cc24f147708ede82b325540ac86a30bc6179c0f0c62926ee3e8c323864923ba41320acc6e70daa255400488f30d460bcc1c0931725be179c2f186291cc246dca56949b0bf6032c67d862c807b4ab449e4009807a00248be81590bce078411a81e929520fb48a986a30d0a1ba431282d5100e18ec36487eb0c6e290c51c84b90a7232441548a4085ab288450d82d50a721aaa0f4c1e90d0a15643648f0b0c4918ee52783771489189678386ab149e14e451e45599442289c73a8a1a85ab28741bb8a20846b179c8a983630b9e3eac31d41e1807a00240ac86a305aa24a2004d17d02b2179c1f680090c4a00f42ac85cf271608d4783868b100e1f140f08a3f1482290c297924c8c4b002401e86a30aee18942ac86e91c3115660ac80090bce0fb48be85588c4b00f40ac80090bce0fb48a9917d055215660f492ad046b39045278a4506ee1aaa004c159007a1a8c11a8009125108d68be803d02b21a8c11a81e9255a252a0f0c6370f49056601e862522fa1a3c35385e707da173c0ac81e10ab118968be868f02b21a9c2f383ed03c23e7495686248c77160420083f9157600d427a816126f10d167ce83448ab3201c3bb8559098a18964bb837712d915664ab837712a105662ac803d06d205642be81e10d1e45f435185cf236a1a9c312863a8ceb4ad46f6463b900a38041c785e70bc609d419b8c5b14de2534701863d0c5a172470f8a8c8c4b45f42ac803d0afa46d401382651f5e173c2f3915303c21a3c35388051c020da42be8a6f129a380c902863d0b0e18b455989b308aa008c02a8f868ab345f42ac81e10d1e1a9c40486851f3a4ab44b9455983c200f447991530bce119c8be868f0d4e20443c8892d122224ac659893c82b318940ac803d06d207842f385cf0b2a23cc2ac462582b200f41b481e112aa009c2e7855984b624b46fe892a82b3056401e88f322fa1a3c35288090afa078434285590c4a4e2c7ce881c8c4b179c20083f922a60d8c7d5886b09ea2aea2acc1590bce0fb40f08f9d22fa1a3c35283459012201c3e28344898b45b4116c04b2915056601e91530bce119c2be815909a645f434786a5100e1ddc0f0892b045a24f20acc1730bce0fb48be868f0d4a201c3e2815888cf23cc2be836302ca3d943c78aff10361564232443b8972324216ac8f305a90f761b481a705160f32004c57d00110aa64d38ea70aee0da42d189ff174e099414d4009a36a002211ac8f30469078601e86a303c20aa416a8e9107b90b562f185e708020fe462d915305aa0b9492e82eb06d23ebc0fd8089233a00d2154c6a303c2179c1f6868f22fa10ec15486a7100e1f149b686a30bce0fb42f1803d09ca133433a84670b9e2472233d17d02e64a7a21dc6a3001200f21eec6a30469002619b85e318b6179c11a83690b9e18a4730937705fa2a74013925d11ea002417590451cca473c2fb862c846b178c62d82e505a907862f383ed22a6178c347803d22fa1a8c47981e1055216041fc84010c5208d42958abb213e134434e913b1d82212211ad17d0d1e00f42f383ed11e6078415486a7100e1ed426083670bc6316c1ee823513ee27ac312843a846b179c1f6917d06ee08d44f2443b929e27aa1eed17d0d1e1a9c40285e711e60fb44a281730b9e0ddc9b189fd138e32443f889f4855327cc500837722c9078601e88f30bce0fb4347917d0552459440387c503c10dde40686fb100e1ed423342a9807a138c47985e707da45f44a2852f02e63a9c15442ef8c6e1db2154c1730d1e1a9c40387c50b9e454c31b82ef0eda27fc32491a6845f18ec4f242258cea4a7a0f4c6390c6e263a0f0d2ad154e38820acce2123b6281a096c6ab044a201a01ec03d22fa26dc22289c0807b1a8c01e812d26da179c0ac8521098245f434785e30c5217a41f68c5b03c207a48be8a67255a08d450941e9898a24aa0f0c6a326da1a3c353880f0fd220143b7880d0f52201c3e289450c6e4d8c4f9893111ba21c44f289c71d4a10ec2d784e5045e07a40f0849707b9056609685e318b645f434786a7100e00f4351936d22fa05cc53384c1128608d44a7403da2fa1a3c35388070eee179c096803d0d0a0aa41b2852112aa16543ed815906ee455a3edc03d06ca179c2ca8521271645f434786a7100e1ddc1bb929e8edb27cc92689f48c4b12d43ed43778c6e23a2154c03d025a179c1f6917d0d4e201c15482251f6a45a49568aa3139508960b98224868b1a147cc42d586762a72154c7c50f6a24cc49789310a663ee431b8955002a0d1211ac4b924ee09541288cea825b0b5401e812d06ca0aa411a89b7137a26d431285390966201c3da917d0c6e0ddc93b4235855200f4096836522fa1a3c35388070f6a1db411a917d12de18dc3ed4377859e0dda3b6c12d007a0d942f3840114da45f434786a7100e1ddc3b688e984b6) (ReplayFast.packedGroup 6 0x161c293474f8d8a1d3a46ecf790981205634d8815064d23360a88a0a90d704c40e793ef2151098e179838104c520ce1bf8b9e8f1f160408d878f291d206e22687ce8fe70bcc83247dba356184c5528e688f53113c3b9476fa122113c32442e985d238c4a57476d84d20dea3afc57f1e6a0fd4226828f0905111e2bd93f9088e033a3aec58301224aea38dc269145d1b5e39380048d4b38dc3168633011614f2324c8cd0c5918ee226803485d7024c1b485831d2a28bc44290df035a0994134900d01fa0bac8bc91cf090916561b1859486f715dc559837a8c27112431684490946303a304cf5d14f917f608d93a88b3f498c31782710069165e317862d04de39c22cac583089e317c948816502d2276a276c4ed166915962c081651412046c3c788e08ab7296400180a08ab340fc09982fb2835155e0a8914e8a8f2d4c2f88b7c8a6f3e2497744ed84e22eaa272c44f041d132e13590650b1a1d7c1c1439584d641b43248394857b150415e44ad85f220ca15ec599057912462a585c888a31b1440e43e3805a11421eec5771ee10f2e2698f50878300c468343a98c6e4d221c3c11909d9090e01c824286f705cc4d942ed819a182215ec5731da642d2148d25b0a4223bc00f88e1041e163422c41e38d1e29220b9c07700f615aa01bc3672421002600480371f6605cc0f192b50bce0fe47cf8b2b28fd078e1768fb302e6179c9bb8e61006e3e7c2f1800922fa1a8c15e852b03c637ec19f8a5914b64db41bd814d23ba18b431e85fb1a260e442c3836d150d078e2958f9f0bc6179c34f86a309b229649b6903d278a322c248829103c64104132838686f70da46fd8e610afa23f404790bd011244cc3168a990e4d0af68be837b0d56201c3e2880905790e1e2bb836912c606c478b82a286f73ecc0b985e71cc229649bb80371f3e1a8c00a837b0aee009c90889a70b46099437489631f0d0dee0b985e71cc229643518037067e0bb42f1800906f6497417580b701d605b473c8bf486f7136400a917d0d460a8c85e862d1be61d4c256854920ea2a842fe42ed9f6605cc2f380090d3e0bcc176901682e700247d9817322a635ac2f3437789524bb20b9d17d02e64f0457d8a5a82e700dc2f383ed22fa05ca112c2db122905ce0b986ab100e20343e286fb044a2a221a2ca651b8d0c5e06b86d68613454c09685e685df1f1470a414d984a167c2ea84a302990af62f383ed0d0a0bbc7cc4235984a3cda0f4c23f0661078617a854682b33c4c01a8681082a14a201bc00922a6179c01b812d87f23302071c68529ad00de351815926da05642f391530bc6002435193771cc204b4071827506ca18a426081e102ee3a9c2e781e924ba0aa42ca828b046a0f140f990150766063c5e287270a92121c68b862d14ca00dc5b88da31b5e36146428dab01ae020415c85170e1508d67308a5906f630d20f4cea706ca179c8a982a3217a18b439381f32889078600485e30d46038c314869f0bce04b40ac915303c20b84a0686a30a9249745fa8e4b0e360af20f0c5e702b21a8c0048365054615648278051217a1b3c05b8403202e18b41f183df0b2e3bf483a40e3825a179c73093770bc6002435180e30c521a7c0f4925d19f23d7c173823503c247741c0927d0bf618b211ac0e7046a32b492991cf0c6507a600485e30d4618a434f812d0bce07a40f082f307021a0c19585030bce0fb48be87f3068a1aaa0f4c6a302b2152407183670012178c09686a30c5208d4635857702ee179c730937722a60e6452c937903d207e40c587270c5e384476c41e986ce179c0d883c700a239ac77940e3825a179c9bb81590bc60024351940d14063ecc34f84c103d20c2411a80e319f20ea4929862f0bf60c9c76e8bf4861339840f082f3262e1a0c705816e81c715242f1823507320c2476b82730c5e2d1c2fd88d1235e2f9c6098bc917c2038c3ae4309a2a651141e380f11cd60b56393862e846b1a7c1798381262e49f434185fb0aca18b20f4c5e7281a04b49bb815900121a8c36786d303d2161411a8cf924a60f2c319855b1fba30d211ac6cf0bc607a42f39377079e39ac319862f08e2156c2039074825b179c73081590bc60024351854914b204b41b286290d3e0b5411a83c10546023c18442358b9e1a7c1b285e71cc2178c36785770b2a37ec11a83ad077e0a2c1ee837b1bd6381211ac3650bce0a8c047819f04690b5600485e30d4604b4314869f06ca179c0ac854905aa0f0415180510613100c80b81df87c6077a16ac12d0bce056400485e30d4618a434f8e6114b215241f6917d0d9e161435582d5077e0b848278309236e0c348a9852314f6155c2d28bfe8613201c3e28585099a15742729143120e0ddc48242d586ca0b52096c5e71cc2002452c93771f661a7c184812d06ce4de436a83c3036244f402880b908063bcc1f18784825b179c1f6917d02590c260048fb30d3e178c2f3815907da45f435186cf0da60c242bb81e105e60e0498b8683031e13341e682cf1ebe4774316863d0d56201c40687c50df613944d4866086131a7c2f385490b0a0c2493d84d9061a1dcc238852286130bcc76d931682b3179c0048625062e14ac47986e70bce454c2f1800922fa0c240ac852106ca15644aa82e10b2a2ba46fd8a5b070e16fc3428f071bba202429b8a96870f1a7c37383cb0996)) (q (ReplayFast.packedGroup 6 0x17e439c4a559416143452a8d0d01d6537a52acd29145f037c32a8d209417037c68a49998c56342c2ef90e919cd260e28c8d1c929f09e4287c62b1a150b4e3158d1e81bf03a45a6803900da03b465480ef1a1a02dc0a394df02821c6c6918bcf01f6143428485030a1e34744fb8d250376253c169870301be40ac68c494f81da32a40a38d2329be05045e788858a1a03ec40dc85b23210b4e07780d1016601a454e8c1107a60b4c76347878a12537a0cad4df0a1a065468e476d9d3a1d1e2ef8a9c8e73348468a842d1c4a346a38dcca929be050475d8bce8daf1e246a2455b82ca09ac2ad4689a6ee25fa2cbc36905460a6c047876c890702441ff8482831b06340db826921460ffc336432f8d364b5c477937c8633396c4f341f596560cba02dc36900b6437c52a80fd0b2d016e18c85971142016c0fa858306d21b5434c86e88b2f165c95b9153149a1c6c01a459787ee206a18cc1f50b2e0da42c181f50daa016c18c86e883eb454c2c183690daa016c04985bf004e467c13281f486330da42c18093035e454c18c810b02123f6a2cbc0930b0600cc018801f07ee2ae49b388dc8633016c5268e9480b7160c04983690daa454c18c87590bc6016c9ea901503f207cc8cb8265019e11248cf89f90c590c6695b915306d20c6486f8a5501fa165c51785e704d23e2a2cbd1530bbe206c52643198b0640540fc81f3110a465c2ef82650f9e2fec60f405ba2a6024c2c183690eb2178c9ea901503f207cc8cb83190dae016c62b43958b9e0e522aed25d19dd156e3c3928e89b715fc34444d783ce29ba22cd0d527fd110e2bf84ff0425103e36293268633454c393420d8dc6452c10686e30baa0c64a04420d841a1754a0486b30785083637185d30afa1754749869b184a1ce410686bc87870f0c28f43e99e7a2a021e1c52709ba06a21c0cd3b04a235d218cd26722961a6401884db0a46072c18c813284c7158ca25422f803a400a00bca8300ea005a0cacfe5081e364c2f88d1a82df07e4067400786be438413882f3000e26649a2816f0daa0f0c98b83810d420cc44a792df22de1a0c33d8dd1010e028408085e6810f01442f34007929e1a7c0b790e104e20bcc8b7931706be1a0c00386050202021c0c8819527aa179a0cac11b09ad021e8dc8120800f4c5c179869f000e18b44a794bb0702021c96f83310bf63b8a043d31705e6001c316816f21c209c48b7835f02ba1c9c0fc81b1010e19ea003c16f06be1b5421e894f0d3e4c5c0a582f32976098c3738683099a001c0ca8621045e201c3e68555141a4ab431c8982845f3c1c355947f15510656a3f874d1422282c2aa87d30e8e06044734007a62e0bcc34f8683021643848b7826f2976001c173862b02de0d7c131815d0b2e2fec8dc86e70c56065479593d507864db42a48c4e832b1b9c00485e712ce4db42a4855b0786368a003d0e1129e1a7c0b7827105e645bc98b838106be02dc05d868323a20fa46ff800709da07e492880551ba2179a0b7c16f262e157417991b682df0d7c1c0931729761b3c870826f04e2098c0b791d711e639b40ca818f079a0b3c1738f5f2262110c00486211d4608ac22c80571dc618b431e8f5d1bf64db42a48a330d56203437d822f0cc1110e36791d712ce4db42a48cdf0282304a0b7c35f07024c5ca5d86cf15120bcc8b7816f1bfe006c0188a350d42110a544cf4125812a1e79d8008805b00b46988f128d871a5c36144cb8c724e421cad2b706c21394135906d041e3cd45d58b1f1f8e425c2658b17072a37fc51a4a778d821b0c58345218d2e3c6213fc5cf04d6179c13f81b70a4129be298896c94db13442a1869926824ecc1fc8f21109119f634f8ca505e6405a0f4c6810cfa07a2533d22b1815296e0cd836a8b6f16dc9e74a4fa7ce2752526c229044e00d2524c3350d360cfa520cb2f0265289e3418e3d02122f3212ccd2b04b2094c687424d859651dc9f285fb06161dd2105c6152811010e1058043049a52e2352c5250a4e136472840e38d8a038a2caca812022370a218c431144d05a60b48594852715d4278829282d30d8c2bb844f252205a42db86a4947f13441fc84010e8110fe24493b5087d1e8e2318e2d0f45035606a83388fb71f6c0c64a3da13a0022244c48908ba3ab251dd1e31eba4af43254a39828a30e409f8b92945b2e448e0493f927e418a513c429199d28860668f5292e706c44b981ae943b214c0648f1694372fa40a288de942f474422c4a13a3c64b6a27ec4d709f928265dd81371851126e34d8f568933126c24c8d9894072fbc20f8bec865b0dfc08e8b2b065927e6251864a93ef347424b8d2493eb18841c849f3843618fc39549db8ce250ea4dec5c1040126ce8418f23053d26ae26d86650a5226a625385a6934b0da457e4999a28246641aa498fa7b600d411485e2930b10042f3497f844e179a4bcc37f23d525de2c58e8310ed25d62ba92fe92db25b485b49738392214a4b7c5871ccd25b6740887692c71a846e94959889e3b8a4abc2f7258d25562a0823892a718e44c347a989b21ea247bc4cf0d8e4c8c7be88f707da25e24a8caeb22b5253e179927a929b18e430d863f22924e424a2c58b2449250e34389e6923f435c911491da70a178248ac5e10bc6015c33d49078c722342482ce111e9d23be1fb83ff16551546267855091d3) (q (ReplayFast.packedGroup 6 0x2ae06f8d21007e3494246873901a2081c5a6806d04be32a40758d0d007202ac2d580631a4634740e2850d18660b34a398c750162098c0408d1918f21c2a166c03900da1cd439b87070e223e3472382d10101098e006834f031204dc5e741c5807e018c68e8d2501be34842d58d23038a143461940ab84be32a40758207169a00fc6928263015601a45408d1d0027004c68f426381a2037c6908739007e34942468207169a097c65480eb1a1a164401c87d90fae1c1c3868e4705ae0202130c46327562e1a12fc03f1a4a037c69085ad03ba081c5a694df028e348c28684891a39081e06f8d21007e3494246800d016e039c0728d0d195216b40dd824304be34641cd80e10e92081c2c8425f820a0c74099424381ca537a058c00d0cfe1a0405c827504f2097a01fc0b11a36037c69082611a3a00fc2848d2307e2090c5a6403f8162346c06f8d2104c23474745879f0e1a00fc1ea8719017602dc05c94df15c22d3423186428163037c69080b109163474130c5050a323be212fc7851a1502c60588d230a1230cc0068137179e03fc42d40b18162003429581471df20514654831d1f2a2f3a058c00d017602e40598d1904862d340588ca915ee3434155825f1a4609840df81c318ea30cc0a2903f179e0bcc81d426180723434036873901a21db47a4425f9a3202cc05d80b9016232a457b8d0d0556090c5a6803900da003439c80d10a0a142468e8c3303861c7c7a481370f4e2a745e7942b043203fc5e68d1e8487039465480b1862e097a006c0b11a4600345a680e5028e32a2006c0b11a46003406f8d210486346c77c83f11305090e12180b30176003405c844119522bdc0588d2301be348477c8145179e03ec28d85190a263e8460881071a39090e05980bb001a02e42208ca915ee343406f8d2114aa116c00680df1a42117c68f84631a360f841318c7528da0d7423880b3017602e42208ca915ee343439c862b1a160a9c13c82cd04c21d8477b870704861d1c54142cd86820d0c68c83ab05991106058825f828e348a0a7c60b18e902c62208b4d01be348412f8d1d001a02ec05c80b3062e32a457b8d0d0a1e053c08380b11952037c690873907aa164c72386430c821c3a321c0b3017602e457b8d0d05ae204a320cee51d15164e01c8f62820f343467381071e4a489a287c45b001a11045a680df1a42117c68f835d0a0e1a0a220c00d01ca1e1a18bc5091ca5097e282800d81be348405d8d25001a16b42d58ca91a4603ac68680631a3a053c104c50b0a0230aa0a7c0df1a42035632e8d2680c7037c6908d25096e018c68f80b7017202ec06f8d210b5a32a45708b4d01d6343406a82790a1d035605b80b90176037c69085ad19522b845a680eb1a1a1ce4409870f1dca1c1c54181071d1602c62ef8d1a80c7037c69085ad195203ac68680b7017202ec5708b4d091a1ce41ed8063029e1bfa031c0df1a42117c39c84410f5e1c1c16b8e46801b037c6908d25091a1ce40588d1d001a2d342448ca901d6343401c80131a3e117c540831705a23d1a009c0eb1a1a018c06f8d21091a1ce4068801309761ef4386894f1025004e0758d0d00da037c690848d0e72034405d80b70166116c231862b1a36342c1f091dd054e004c3b08ecd0ec61c1c75f91d3020e0704619805718ea040c520401384f20a9c12f90e90412004c6738bcd1d8a03540e081c518ea040c61944898376037c690848d0e72034405d845d0f7e1f6425d845b08be118c68f8d1b1fea477222ec1dd01be3484772814729be05046918bcf01f63a2c0cac85b1a35018e06f8d21091a1ce406880631a3e0f6c22f923680c734a45178d0d01d6018c5178d0d01d632a40dd80df1a42123439c80d10176190432187a31a3606543df87d90976164c22d83398a9647720cac7391dca53e2031cca9037601b406f8d21091a1ce406880631dce1eec772814709760504691845b179e065402a84f5217500360588d1d1a4a003468f83db01be3484692873908ba0ce468d445d807e122422e94230f7d0ce668f83db01ca32a40dd80e71a1a037c690848d0e7203445058d0b1d8a0ce2505cd1f01ce037c6908a0b020e0a3c2ef8ee2820f2a740838ce694170f6c06f8d21091a1ce4688450f8caa143a4ccc62b1a5100360728ca90376039c68680df1a421234068865d0caa349c694862b1a160a9c19c800d1dca282a006c0e71a1a034400683d51d7e346c766899894171ce406f8d21091a1022287c50f1a5102c60588d0d01d632a40a38a0a95073a747234a0ba9be145e2868d228163037c69086550cba34a469385f91eb901a606f8d211a4a123439c80d100da01a461981c5016101a606f8d211a4a123439c80d1017602e40598a0b195254cc68680391502347c1f280690a2e31d45418f4708c6346c32a865d1a52101c6934a8381662a74081903f0d42143428a8d2318221c0e0a28bce80d300e439c80df1a42034438187bb00d212ec32a8e9d08c634a42038d1a950300e4686806d01be3484246873901a202e422f831709763d1c13a82790f762a746858517018a445c63a83511a31282e69281bb00da037c690848d0e720344058c7ab01621eec2a584bb08b6117c505473981be348439c84351a4529be2038d0d14ab1954694473981be348439c84371a4d282e2e48d1e8e73282c06f80bb14aa) (ReplayFast.packedGroup 6 0xf7c68f8d1d0092296422f84231c9e0fd454d406980aa3fdc0fa40459a1a03540078ca9008a004c68d80751a4605145e7819b086a01a203ac4b100ea30cc040850d1a2902060228177169a00e4686808119ce2a743798f2529f902060228177169a004c68d80391a1a035c02b85df15061c143868c49010a020203ac04502ee2d340098d1b0072343406b800f195204dc5e78055033601d46938891086e53f4382870d0de631240408ce7010b342c13a8f2880eb29bc2588d1500d334345a685df19ce2a741518c1a808b004c68d8d0d169a12c432a865d1a52349c2038d1d1a2a01140348c33026e2f3c78d845b0bbe041a034c00f195200340e5820100922f3c2a08318809303ec42d40459a463be40a29497179d004e2168b4d08c60fb4258800f1952004c02480bf1fee011478b4049801e32a400884631fee01a413a90390e261f0475685a9143a0f141de80491ed6072c6198ef9026e2f3c3d086d480930b7c0078ca9077a0f1413a90390e16346400881f3174e01d415c8d290daa3e145ac84a9031e2f3c6928d1f009231d203acd1901ae01b40078ca9001a1eac06281c3037e34946198c75094e040c81f86ad14be0bcc9eb4069801e32a47fb8d190022035c036800d00d205dc5c3870b0f260b9c7a082a505761eac06281c3037e34947478c3318ea347c08182c3207d01a60078ca91fee3464008846301ae01b400680690f7a1eec3d682e7054a1eac06281c3037e34947478c3318ea44dc68f40699d5a16a471440459a3201dc03c807b299e31d4685847f06862262009cb4d1a1a01143cc8d0d169a004c022c4630e1e1ebc409865504f234a4685862b2a62347a009cd0d08c60114772870715063a2c68e86551a52499c1e983f28023123c2468d2916b23492007c1dd028e348c0078d7729bd003e0ee81471a461e1c69281bb02822f3ca6f80fb01b20034340867f001e2d34036803900260c7417982f51a32216c68d88850a1a34744fb8069002231d403b8175208207446b7817707c62fec01f8c111a423bc420d40119a4a06ec06c817b002101a61528ee700c73b947f2403f80da09cc31582751a52020415c86f68027003c5a681dd028e348c3c38d25037605045e794df01f6036438d8fb1207e14340648c751a3a27dc0bd881b0023065468c803900da00347f2879f1dca1c347738081055609d41738d0c801f19fc0ee81471a461e1c69281bb02822f3ca6f80fb01b20034026801303ae074463a850d001e025c72c909d023d003e4fb8d1d00de346406580c9009a01d4340800d02ee003c10f803507a600442048ee51dce0aac15c8d0d1a52449c1458ffd14ba0abc31585491cf6192a008cd15232211dca33400f9a3a01bc68582b51d86544438e8011001e3b943b1825d081209d468a8e132321004e02680750f0e537c07d871b063a0bcc17a81f50a1a34648e5811d02460f4c68e89f718ea13d41c3806f2322102477295111dce342c15c8998801b02cc05b800d0cfe004c6548063169a00fc0bb81410e362f3c026832c807f00340318b4d01ce343406f8d21007e34942468013195206ec034874b1d52342c10f8243020a02dc05c81410e362f3c179804d04e6022408e406980c62d3412180e71a1a00fc69280131952037c690800d016e03841cd8d19063a1c6a031c03f1a4a004c65480df1a4216b4246873901a2018c25d87bd0e1a01a401c808280d302145e78013195201a405b817702f6053a031c0df1a42118c0318d1a810b037c690803f1a4a004c65485ad091a1ce4068804102fe098468d80632756020a031c06901be348405d845b08be477468f4013807e349400680bb016e02e457080eb169a34340558bcf00261cd4031827504f202c46858c750382087c139817d01ee3efa031c0130e1e02dc05c80bb15c22d3401c806901be348406890390dfe021468d8d1f08b64772009c0ab179e02dc05c80bb15c22d3401f8d250e723b9409b81451866348c2868d1d00c650ac00940ab816e02e405d8ae1169a00e40758069007e3494006867f0d021ce406f8d21016603fc3028c75038202ac063821918220f4c09288910456177c13a8d1b08c640e43cd83f2824b00340638219016e02e405d8ae1169a01b401c80eb1a1a037c690803f1a4a123439c8e471dea1c1415582ad054e1c3468c8d291a160d34139862b04ea1bfc68f40c7816e02e405d8ae1169a01b401c80eb1a1a037c690803f1a4a123439c8a9d19ce391c77a827d0e0a0ab4153870d1a52342c37f82d2815703ac68680b7017202ec5708b4d0e72037c690805300aa2a746738d1b1c8e09f4792903880d300fc006868101be34842a580ab00d231d42b486d30aea031c5a6817b02fa32a45e780eb1a1a04940298055153a339c1518d1b04fa118c48d4125801a152c055806918ea031c5a6817d179e03fc01f926d1f95031e01f800d0a9601a49368c75015605dc0728ca902f22f3c07f812480d302ac0bb800d016e04240b682f300d22d34072871a80d300340558177069e346408480b702da0d4c15a8d0b007e34940e380df1a42123406880c71a1a03ac65485ad00d2544422e8d1c818f00340558177021202dc0b683531a1601c41a78d19056a00fc69281c7059e09e406f8d21007e3494246800d0cfe1a0439c80d1007254e40638f39153a347c2318a271a35)))) (q (q (ReplayFast.packedGroup 6 0x178460086a1122a077c01a42d3934200d20c6c05b03190b4631086a6859f0de49b942cd94e23c32161c53b0a6a280215cc933022a232215acc61026e049a157c05528d10ab69d386cf1d3d0aae9a0812d14d9041e2188106842315c41084195a2a60652092c6e302490a9e2c1848285031d6c5864279822a135a136c1cd10d5098e1b1856484c306f4a39425fa7f6136a002c6470009056634e815884bb1a1c177424380662a3a108d14d1ed9081e30d85f2840b02f453a417186e205c20ffc173068907f61858cca83ef18e4838402da7b6037448c8f1305e600b20fac639064507869d386cf29b1074617980ab0ca1071e345804a838b134478185411c5607f472b8522838704dc632415182a2443c85741c188d64bba03ac7c50f9a01d20dfc93700ce27aa0dac6c715e9012e3538807101a1d9437d828100963ac20d9cc111a71068636386cd0efa2b5c95290af0b1e084442e41998da21b3c1744195815609fa0bfc1b712b2177c79591aa82fb0b5c16c896482f722541888c0282f31734509415784e207820a7cde3131d049e5f986bb18250496372836e823f151c5c7410799b6107c66a4103946a0cd207ec2db295503de58181fd096225ba079c30d06750386029900481bf3a8406ed2070bc5036e5a4824f16a5035e2ef83eb1499035606a8ea32021035671385e681a7005436a40d1870a484a063c26d265503161278834816304544dc40ab841e089c114816b08ae00d204dc3ed1acd013602680fd03220472042c231001902065e5824f17b501d62678a288083188402040698dc63832031c2511ac901160a88802808327d478388110f220e7201fc375268500ee16c82d7125900e600a8649094e47742d28ba7019e099467740139a7a37c42f88dd6802334fc2f78dd8801f38f42f1400d801a003c65480111a42004c6918ef9028a072c5e78f950d4200e41028e9326da13445c692da8073003c65480111a42004c77c8d23028a2f3c07d81b5033616fa009c00f195200340088d210b9a004c24a82008027003c65480111a4217340098b4d0072034c006817709921304243849f093a116c68e8d1f01060f6c92740138022348401d846f1a3e003c6548013031631d40cc8bcf01ee06840bb8137028a30cc6918e6f00ea14241d590151a4a346468684930a9a0aac06d86ee807700ec00884c11a4100ee0078ca9007e004e0088d21001e32a40068013040217346918ef9028a01145e74013802234847048d1b001e32a40d981c9039e07340e58c751a4a3464619806f026e2f3c23c86031a1a116c23780db0556347c1eb84930e2e1c8a008c013007600440078ca9001a010410085c70af6348c2ff87028083004c01d8011001e32a40e681cb00c630cc1018137079e408c5e74013801a00ec0078ca90082018c00981fe80c7003c65481cb186600ec77c8137179e15040904013808216a401d80131a3a122c00884b1001e32a468a80dd00d2026c990845b00a212ec68d80630f7d01a6006800f195200ec02081f724a901060098d1d001e32a4006803b0402072c61981c918ea01bc0e68d190366392c1018ed7091600442588d1501ba04dc5e790231a1a19541558d291dce192c77290dc8077004c68e848b002212c40078ca9001a05dc0cc818b03422f3c63a80f71a2a037409b8145007630cc69181cb0082081403a80691a360f542848d2501023464204806f0f3e3b943998ee71ed2055c1528d290a9a2b842548d1e810306841d5407583821424692406980de0eac80a8d191a1a0aaca9c874711210106008800f195200fe0cc8bcf028a40846914013802212c40078ca9002600fc5e78199009a011477c804112124312022c04d1e59010602681990c061ec423e40138022003c654800d00262f3c01fc137028a145c61940138c060664413847b24aa072c2a98ef880232d340078ca90082072463a803f1866004c68d8ef9026e2f3c27a80f9039a346402280bd0022035c090817703e63b0c47a8d0a808300fc77c8045007e30cc0078ca9001a04dc5e7804103fe214c0cd819d1f7901060078ca90026346c022803f186604dc5e78ff709ea015402082af024d0106022800f19520f1401f8c33001a04dc5e78ff71f0a080201fc00f1952072c0348ebb179e00fc28681451a4500fe5a6800f1952072c0348ebb179e010481f8c7502fa011409980290022035c2588d1d007e347c68a8ce8807f003c65481cb1d762f3c020903f18ea05f409980f30062006c017800d00ea34640df8ec31a160aec01f8559181a07fa03ac1cb026600a41d98a9115c501a65a680131a360114034807502ee2f3c02080d700da12c40078ca9028a348c28685030a12347468a8d2513ee33a468f807b07c202047fb8d1903ea071c15a80570f563bc487c408182ee2d345e780410d42003c65482bb2276020404283b306a2224a042cd1924fa071c01f408195de0aec0bb8b4d179e01040078ca918ea06bc0e0857d2062346493e803e80eb2f3c0078ca903963dac8bf8f030e9a188469385df0f020022034c963001e32a402280131a362d3402a8075010201a403b807900f631d46858d1f1f9200e406b84b121fe41643878d291dca101c68e8d152855020601c805509620f841ef8d1f1a3a3454a5e8e5680eb004c68d8963008a2d340078ca91a4e454c310806907c2) (ReplayFast.packedGroup 6 0x4dba0a9cd1313e104e678180150dd21b52089c035201e047207bc1bf11c6079c46c40db8c421aaa06acd77214d034634e8e4281630e0c1ab409781b6095c1298b42812b048487d8e1b14d5020605c8f3280bb14ec25c8b36807308041e940318062017474986e50d321af401c8931010206fc49486150c6e12dc57c8939127a1a4c31f8b131cce0de42c3858b125641e449a408191e600e202ec03114ba00e637286990d7a3a4c01c83d30c4e080201cc92f11921b9434c86bd1d26017401c808112660ae429a812714ce101c60e809511561b9425c8655037e2f9c1df8a60812b24bc25a8930810324bc34c8ddf1e0624c40df84b303ce14ec15a8cdf23aa06a201cc05d1c1224bc46486e50d321af47498081007202544998535228638cc1e1409589a20d3a040c6271c4d017649786e50d321af474990a512660ae429a8c07085a107c6098c0b0c4e127c06a840b02a60d4a018c307006100e681f85db0a4d00c607b86e51d261a6435e8081021e0eac01885df214a1cac18c8039046234bc1b890c5202221441078ea2807302c446a4031806200e400a80d1012a00c401c86e50d3222ac00a8e9300ba0f348ea8eb480bb005407281a90faa006c0348096807300c41d5810f1d2600e461b83bd00ba050c27c405da642006c0d4403981ce10742f34031821e22ac01883bf145a00e44558031075a0ee434c8e93207e01741ac83570d0204149df8153223901760188e9300721a6409c86991d263d049678132807322ac01883ad07720eac34c8e93193a00e4089813900ba179c117868300360ffc26c8a57026501761d5805c845f1a6474991530bce3dfc53f82510069044e81f826706ae1a0408293bf0bce0f8c71f403988c2327417091530072044c10f805c82271a642f38e9322a63dfc53f83228073179c749801d00360ffc17e82cd0072149a018c6df006202561d5810f077900c61d586e50d3222ac7498113006206a475a921280633a4c34c83ab012a044c03c802f003600c45da4113821e04e4967822e812b0eac087869911563a4c04a903f022604e41178699259d08be0d483c509f104e6340810529960f6c9df411386be0d6c5128358812b043c34c809511a22d1c09c8750813b13646ff409589a2429429281130a45020607b88ab1d2602041238249005e00cc11780b90192033409984190a4e0ecc51640818d3203dc74982af013a02041618095069f131c9df4095809e3ba474988ab0d320f4c26e834f07760d9404a80b7072d0d3e74988ab0dca0d3c0d48eb507990d3e74988ab0d320f4c2938a2d01ca0eca161c0811d261a641e9834f11560ee4068c6e501ce1b542eb85e681033a4c455869907a603441e483bf079e0b8412893bf072e136426880cb0816020437c92df1bd5020651681d90102175447f88ed05864a8a1e7ce9311561a641e980d1077e3d04128839687933a4c4559153077e1a641e98e6304a229347a08397826628b2128c4dd098d0346749869907a60d3c12883c9072e149c28f868101a10e5e34c8e9307a60e5c5358fff14590e5e37286990d7a177c7498e63002a45c44bf8229053e0f345da82c503b60e5a1e4c69911563a4c1e183b3877616e2068c6990dca3a4c455868309ba04cc0d48eb5019203441e68e5d1b0d09461e980b704a24754099409d8d3203dc749809d04030dfc0908419221a13446be409d81ee0f2434c8e93214a0f3c28a85190402005404e8e930402054c81f90c50ade3af43728e93026606a4065840b0daa11fc2ea858484031b9410081330352032c20c83b310a108060188a6b08323d7c1a74153816e02ec3ee8132813b3a4c45583e30a2a0f2486286e50d3208041eb8095013a054c073905307a90f8e00d801f07b736a409943d79d2622ac10085150dca1a6400a83d505be0a2c6c343d5879a3af475a4201877e072c0d480e5069e080400d8a6b1f22025a1e7c2af115628b41df825184a20d721e4c6e50d321af44558e931c4a0f7c06080cb09560f241e781330bbe0d3c1df8a2c879f137475e8522879308bc02a88f8855f1a6407b83c9055e22ac37286990d7a2f640a38baf077e177c1a743c98d3203dc74983c907a62f641e78147027e2ebc5c981cb078603b44de43d3865a04821e7c69911563a4c5e88bd917ae2f4c0a383f1175e00041dd83c301ca16e21e4d0c50792404420c910d01960f3c0908ebb24390f3e5e88bd917ae2f545ed813f0b562e4c21f903f0a9a2e921e4c03106fe2f640a3813f175e06a45c943c5986e050c1a743bd947230da1d9cf4101a103de07b830700ce27b2183c6e515f1028e3c580a2840f1b144a640f78bd20eac3728e9314ba03dc47981bf09824d8c01b8d3b046227044a289ba81ef03dc31f88f3037e14ec4f840f794ba03dc37286990d7a23cc30a81bf0a7627941188695096e081c58286770ff21ffc3b887ef0fd20c1c2fa8129027a101447485b281ef1b9434c86bd0c2a3a4c4e089b70d2218dc07b81bf0a7626d21d5c6e50d321af4749875b1bee18ba1c3c6c518e21fac1e443719a6a10bc2138d2c86bb232c46f435381da28b21a7c8f104aa09445e14345925e0b5c4cd43418462290a18bc31713390cb626888488647510401a431da6fe248218bc53112b61e5a177cc27026e2eda174c62f1b0e3d742ae42e79e6a2eac4ca862e83bf)) (q (ReplayFast.packedGroup 6 0x15b42b584e109be161c06d8ad71399009e013812902be0224047862d0c6609a429e837a8253009c0c58191012609d4037807300da01c40948175026a0a543d98469114622e414dc89711660d1c857429580de01c47778295114a22fc857889c852b3bbc3e5806f00e601c48458555210e227a09ac09f014a029c0378073114e22d446288bd139a18dc0d08ad9159a04d45654129841e009e0138de1011e024c094837b08aa086448141299bc2024c0948de102bb05d42e48699246214a450b80cb195504a60498129011e01ac0ae81611b8200d2013c29500d6023c04980270bce178c13483e10d6a2aec2014295832e3862133c90104721514434885f11860d8c433826710ea331c1b1857d0dc64e9c6188a5b0346064c2ee8e1f0abd099e364868700da01c40fb86391c1d08e611c887d04af1514018423984ae21f443c8239006214ac8448115106e099c52e887084cf00c4295807300de1f0c1f7886c84af21f4372806f00da08e401b81bf106e21b408a805d219a061211cc0310a8621d208fc87b00da01c408f825716962d3c31585eb16a9047e43d823900da01c45af862b023d095e03685ed0bde2dfc3158304847301cc0368b7b16a108be272819482d737e4a098e99101505361b485770b2e37441bd40918b06303c242809104ad01865f181371879017e030805f125d04e60c1883680430054005854118623c0c715823907f200840b580ff269e33340a68b9a8043454c5268aaf0069002e117813904ce1a740058581002a08bc0d7809309a24ecca4781ab26a63c0c03c801700424dbc2608a3f202a51fc14a81050536259c190429b80120a3c2ef87750a0a41dc100402180f20082133c079002e0cec133800b0b02005411781af012613449d981ab1e0601e400b84c10c524f6c80a8247112224bc4b58c3b0a1a0c82133c139045f099c00b829b055601e426891ed02320abc8a9869d045e29fc39082a884cf0a6c03c84d123da454c133422f802e0054268869d28fe08bc17e42af855e0164033893e855f0e3c19e8d851642051c7ca8cb68557134414d91ed02320054005878f0b02005c155882515820abc57f80db1f620e148b193a325650abe26883f923d90aae00a801901b60f7c9df867f28363fa4865429b8536150403c80150016160436a820f04d61634374807b1ef64f0c1c1429ba2a613d408c807909a20054005878f002e25fc2f0803505fa4eb43144295802e0054268869d28fe0bf410c8cd280f34d042c093a7002e134434c854310920f7c08c803101a61b8c9558c111d0e0aaa005c01709a201dc81f8295023604640c8800b0a861a649a0852507be00d4608807884cf3a5c33a4021802e0cea005c01700420cec0054021852a046403b811b0312005c81f854118621bac010826b04d20bf401a826704224eb45cd4021802e40fc2a0829503121bac77f8077023600540c884d1053e18cc317925d00422c244ca80250b420ad2005c295023201dc08d80150b021b540c88017207e1344374829b053e18cc64e862f05be3784005869d1c7a056214dc0150b021b543748295023201dc08d8189002e3c041358269078e0bf401a8289275a045a14ac4d1291e0fe409c84d1291e4ecc2c093a71e06005c81f807700b60a54260829b044e29342ef8109067651fc4c6824718762244497429b802a1b7c14d818b1e024f22151d21914110a562c093a7002e0cec80a8c34827316049d38138845f38f44d0413f988e04fc6d1416d8676369a0a9c8cd13a1044e79882a2805300ac0148112825300cc134820081b700d458f94a480f344ec64e40178d4213448dc82f505ee05b4087822f04ce01e403d8a65006a30c422b83e508a604748f793410a56005c0ee8f6101b614a40e789aa81b704a4186885702921cbc40880db13dd005e184822f23720bd417b807914ca05b403d803507ca04749a094a90b02134422b8171186200540d6828f052a0224317801702a6161c1579230802f1a847ee80170a51054e8dc830909a201e411782f505ee01ec01a83e508ae05c40b6811d002a16040d6829514ca4d04a548c3102a60abe18683c70dd1054e8dc830909a201e411782f505ee01ec01a83e508ae05c40b6811d002a16040d6826714ca30c42298089098647bc2959341051e18bc31e8d6702a6259c50885af0fce1bec4fd875513dd054e0a988e50276315203cc63300f204b415742b58b322af2157c22f23720bd417b863300f200d43328413082a22ba133c2570c6601e401a837f07ea1f3a12bc07b0c7508be8e2816da56a05b2100c62f063618ca0b6c16d061105c617b82f30626231c702416da2a646e417a82f702da080478182f30d42005401a875f02e2161c1e5812d09fa150c28285090cca129c2f089ab0b6e073c61a830b0c2a18a4976863d1732054c4f74201802a13442c0948f040206ba0b8c16d23720bdc17a82f3002a134493681710b02523c47e820194ca0a3c3194171a3720bd417b803509a205c4295897907be46820b8c12d237205c418682ad05ea0bdc01a875f1e0605b493682f309fa14349c585e10c2a130442b89ef253e18dc4f24171a3720bd417b80350d421344294815907ca3dca0b6d1b905ee0bd417986a109a201dc01a816d03aa04c4463815907be2384a47817082db46e417a82f700ee00d4179816d0b02) (q (ReplayFast.packedGroup 6 0x15611c886880a301bc038805100aa060c39e8eef215e38043a187b710fa0004035807300da11a403c84e50a6e221c19784f080f3065444b4055845e0004028883d004e1ddc3c48c2c80a308e4434822f10fa000411c805102222732028c06f00e242bc3bb878906e621f400082390222395442c4027800208e40378071107a42bc41f400190fa08e413381bf10d2025c000887910ca220c011c37500de01cc8458f0527fd000604982f30d3601e40288351000249f406a8a768003027c04982f30d36021c8e8807904e201ac01a800100462772000c09306c6009c044807900a20d44043809f05e61a6c8e8809700aa09c40358035014a4ea450b80a905c621a403680a7000102a6179869b1aee1aec1988c2f03f9029e0538b4116f20e6c5b240a7862e050c59d40a580a2021c03c8093012e09c4035809f05e61a6c8e8803504de478c5ca92af142d021e03c809300a20d4402a8869004e0d8c039806d014a00045b68b77010e2cfc0c786d50d7240ba043c07300da021a052c079012601441a8805504de21a4013836300e6065c0c586d5033202946c08cbd0736356a052c6b71dc5014602a809305e601bc039941b00a22ea46408311026e3082028c05501260bcc34d809706c601440d781a70b06478c50b4051813e024c179869b23a201e4138806b006a01444ee409f80aa024c0b089568113160402a93a6810f0e6c1728b6280ab024c03c827100d60bcc34d91d1114200d402a91c280f3024c179869b012e009c1b1806d00e20d6c987835500f20c3c1888087016a18143548b15167204f45ae86b90d76475c50b85c923c2047a043c09306c60bcc1aa8027012e01e4035806d00e2021c751862f0c66080425491d719461ae40458b5d028a0002043c09306c60bcc1aa8027012e01e4187835b02c21a6c03584ad010e474401a408781260d8c1798355004e025c03c831100da01c40438001026e2c5203cc2f306c60d6c039806d00e2352c5ab8d4703163544044808700e201cc6a5806d00f22d5a044c07100e6352c0368b57009e01e603c8089037d025e0498165004e0d8c053869b05e62304052835b061e09c49ae87fd109601b404b86b72421025e672809f012d029e049802702d221a403580a9014e28044628861111a1a1c4b482d9081d029e053885e815305947b2836309a6098c3c789a708c9029e039806d00e207dc3b487b908d221c2052c2f306c601ac037807300da15dca0e816507160e246408b2506b6115457082710e2a19e204fc2bb1e4d024e013886910be220c03780710126273485787770dae2162049c0930f120b649bd409380da023e038876503ed02265118d4c80f311bc85f4027814e009c052855f00da01cc0388b5b0b9e01e45bb8fd9076901e603980a500da009c03c8b8900b6023c2e78093170a2b1456386d9118a22e414a822080f3016c053808f0b9e009c052855f02ea024c039806d170a33fc5bb869900f2027c29484dd1c0a4f5c9178b3f170216b404488c4813f01cc036855f02ea2c6c0388b5b115a027c054807300da17a4303837d16a1029e04785cf004e02942af80cb1c0a042c8788fda814b029401380931c5e173c047805b02b9029634c85cf011e18ac0529083014e43c46558682814f024c013806f00da036a052c0930b9e18ac013836900de01b4052858327ba029c06dcb3116662c9c36c8882814f0da493183fd004e01ac0e4815b24a200d402982ea814b024c2e7808f0b9205740138b288127009c037806d012607540e781d9163a04ec5884093811e173c01389a90d32157c87885610d05023e2ad805b00f215dc013836900de01b4038886901b6023c0d68b2327ba2c9c094855f00de01b425b84551ec22cb2047c073014e009c03680a5167e40ec049808e81b701bc03888b5118a273450086370d8a42bc3438fd6814b077401380a5014f378404740a589b215dc2b3807300da2cfc039806d02762c6c28481471705024e2b1806d004e15dc70c800100e601b40a28b830d722db2047c16300f215dc013806b012627fc132808e812735bc2bb85a309b20da4013815f136638640b1807900da023c134862b1206024c528800112e64e5417e80a5061a2d845b7865516e90296a7586b9026e2c62049c5770b4635bc481845700d6058c01a84d9017238640af806d2076014c02a814d05fa03bc04985e9014a53ac35c8b3d02762c62052c06d24c20c7c0068b6f16d22d14127842d03e1024e036823d012649845b9800d16de2cf45a2824f0b5a2162049d4eb0d722052047c36905420a7c87d8972811301bc0398071114e22f44e68a0125d242ba013c09304ea027c05280a700de01cc03880270112173c04788a7116a22f44e68637215e06843bd866b20d5023e037807300da01c414a87b308d20a6c451408980de01cc46288bf1172418403c87b320ce22ea013c0270aee0224047809300de01c42ad886901b604d463b8c89051e0a2c16293e10b2d04d625c84b71151036e04980db096e04a645c8373112d036e1b4806f00e601c46498c77051618ac9088c7d1936194c64186b71931023e861877e8113009c0478093116a18dc2ad8577118a022436288a700d601bc03889cd215e1df4418894910f6115c06d83dd0cda161c51a8eb31119036e037807104d22b3c3664089914e01ac037807315a2) (ReplayFast.packedGroup 6 0x428496c824d27bd023e04280d3007e01841998943139606fc43788db13aa0a5c53c832f13c90186069803f12861a6c4e5808525ae3a1c31385210d86015c367852b24e20cbc26093771faa398485091a9202e08ac33e93df03fe1d4c319831f0b0e0a2414789a5280e07740df832100c2196c8c0403f81a600fc018852b010a1b9434b89b525ae3a1c31380dd161e0fb4a6c84150a023f544f881bf10de279c3a080b508b227a44ba933e807f27544f889b5010a24bc34980d30d2e0b6c01f863d0c4e0432042c9ed00b327c4049892f00b20212034d15306c2173c034405981a6024c97f80590c6e18fc348808f13ca025c7c881be811f034c02c863714ba279202cc63f0d22024c0698059011e00c437292ff0a56025c01b8a5d13d24d8c4a2409781a600c429589cb11b6150c0f38943100216ec4f2857513d1023e4978093010b17a40ae87de80b3021404985e901a624bc0df8901011e0574497805905e226d2047d153011d02160df80d3012624bc30d83650dca00c431f86910bd23e4477f89010d12250c18c8121048a02141c383331369024e2f480d312fa27c4348863f125e081c04b80930fea380436d858725d6250a0afc63f2701021611880850d762f720aec9d5121e0db43f98a4e81af4d8c0df40d393de034c06a88070d0a272c8bb40d393de057406a88051c0220248a9868512fa057c06989f102c627541b281731802035c2f38009150e063416940d79802034c06a880922a61a141138a4d0cf610540ba85df01ae090c22689e918fe27920bac4150c42485c722863d156e327a0b9c15d13de035406988051c02454c4e58fb313da18a411392230bc2161c7bf801718a642844f291a10a561a320b1c39913de03544088791149e3954497415d925e27bc4da947b02ba201470088070eee20244f7868512fa27c40af89c5045a0b3a0afd15313960e5485689e482bb18e44e5916a82b7160c04593670359054617c8818829b3d9458f867880ef01dc1b180090bce0b9c1fb827106a22cd2035c39500d5050e52381b5132104f64b5892e827318dc73f408999e2022413b8b608027070c60b40118022004a09ad23f1faa1782095c1ad237e06c2094c57727a9047e0b98f6e802300442f685eb1a6504461b184ec821b4064306410b94620022038c6a300e2029a06dc0d5100e188434287eb255a1b1c50640d58c423c1c4f886210a7e1aaa069c229256e002205ac9f106f22712000c0010f5502ae6808d8a814f0bcc98e91b7191e029c34f800705ca0bcc194836d263a46dc0558a9d0a2a0b9470380a91ab2249c21384250c724ce2055c0a70d3e001c17282f306520db498e91b70bbe14547038eeb015305f44d182db124d01c605380a922a601c400485e707fe2a1c11f89188153180434f800705e629ac8af8efb015a280c42b8ecb028205e47aa407193de001c31a82e500e2001c3008d590c2a02a41b689e1084a4e62054c2f30bf61a7c195860122a618b4054927b1aee179c70f8dc880e30b9431a82f30c2a02ac49282f305ca18d405a85df1aae10bc28e8eeb00e246ba05ac2e5153a2492055c8631ac61a7c56e8adf047e180405485e7111227ec1ff8f12815329ac0568eea814f27bc31089cb13e225f43458eb8814b092c6fb821d24d1027e1af91fd06a9025e30d84ca812743147b98f0c811f0054034408999e21cec13d8cf4810f0f9403d80870e42178a043c46d280901fe1868105035101e62868d9480e7143466b4071893e0822037c1091e5d015625b86370bce178c1f686151eb604348ad402793f6239c03f898680470ebc10140018002008c40380788047008c03c800080470154013873f004601bc0df800b027101be01183990041013e2bf804f0eba17f407685c511b901b6319812b1e5101ae0ca8650804f2014700802700aa0004035887100e60634441405590be01b40478022804f000422d802700121d94111808710bd009e22d805508b601bc3e68777004601ac0388865004e37e4055886680df116c3bb802300d601bc03881d110ce42bc441408780da01c414240238002008c03cc2d100021a2c44140738f9a009e0378073004d01a6135839505d10156004800080a31a143f5895d04b9009e43a905d10f1008e43488070eca01b4038884b004e008c42f40279106201c4028e010f9a1ed4000806b00de01cc0368027037e11a48458871031a21e2013c365000218843738e0d088a21c2011c63905ae0a0a000c23910d2008c42f800100da01c416c81f70ece1e341d24001800220da011c883004606fc11c886910fa009c028928500de01cc036807100d2015403c8373215e05443bd8777099a1d143c48185021e13ec72a885480f321f4371800100d6005436a8e0d0af2226c135827f20da502417481d10bf22c3a02ac06900de01cc343905d0f960054110805480d3014443c405590fa01a443840278002008c42280790fa20154013407990fa1b8c0288001108601bc039905d108215e40694027800220ec11c883f0ef620bc0e0802680ab0144000884300f21f4402a407980de01cc82e80171081015643e80510ef6009c1b082f300d21942011c051000208e4037807300aa20fc42388432116008c3e9883b0f221df401382f320ca0db4744405591060144037807300aa060c39e87cb211621e2028c88300a2))))) (q (q (q (ReplayFast.packedGroup 6 0xfc31084b9127a4c946488587007b1e74049403ba53e026c5314009837e011401d8009002e255415e8f9d01b5002600480d5100e2024342874f037e24ac499893d290642b457a893112223e4449683730081002601d8621009600248a981d11f3a00f2025c04f007618848a9839500b2088c0254059a2a63ecc543810b02ae2462027c007007501160df88f3008a016c06a88090d0a013c0498c7f1261013e02281bf00b60024114822718820842025c92d127a071c488404580760114351804b009e0cfc038404f85e6006435185e3122a085419f80a68097011400c86a30c52045c01d836305e6245410b80c71b0d01163a7868501aa202440e8639122e249c7c08040807700ec494893d12561884071403b809600ec0df8f910089012e01d804b037e0d7c3428f9300123e741118931127a244446486c5046e0a1c956825b00b218541b6809e809700ec47981be808b24c4494868f009e24cc836863d1d6e00fa01dc92d00761a8c19b893d125209d48a98375010a24e40be800d10160114977839102561854016892a808b18f40a18066807724b401d894b0d1600fc022861f0446012a01dc911007618e4342840f1279023613481b68037006c227866d023e12f40468446806f00dc04941698ace024a0b3d26d0125053617f8a2b14d1050e3478df91d1a1de4329928082571a3c414882b10621ddc3b88791269605aa084c3ef007d034e450885a815328cc01f40778c8a235a036c54f0b65019e836892a809f013c022806700da3bfc0708f0300cd01b60338f03009e0114070802100cf00fc29f803f0c3e01b402786ab101e1fa401f80d7037e2cdc03388c880db013c02286a307f61784314806d256a242412f406d800a0fec4198a6b00ee25540c14051845618a410c9308809f013c02286a3007e002c02888f3098202a42ef806d042e086419d8ee30c5e30ec86286ed205102a6027805111e613048a98581008a1a8c01f92410a7e0cec08d811910ae447c28685010a0a2634285821905fa053460881590b923dca028c00b009e160402286a3007e0cf402884c10152490429f811910ae447c4c6821905fa1ba407a40a989820cf401f83f90bbe01b410b82191dc618bc1008ca7187612a4724406d880208aa028c00b009e011461883f9080208ac02285df0d460cf48a98217042a0b94310862f040222446b1863d08ce24fc1c880a8809f1a8c023833b008a25541fd93fb0c26016c2c0803f14d605fc0368ea3012601dc42b8ecb092a4b6c8618051009e30fc095405186ce014203bd3fb1c9213440d9405185ca00fc42b8ecb1dd612c429580a9192206fa022c051012600242f383ed147a011402d917d0d0a00fc06981091012050c03b89910c72114203bc14322fa28f401f85e707da014404980d30212201470088070eee011403b853f0876280203bc68b0012042c51e85e70b0645f447989d925de0dd494b863d1cee161c317862d03ba096c23684730bb2522c36881ad00ee27220a1d17d147a00fc2f383ed00a2024c0698a0682133c1c0f186a681a714cc37e8fa880a300242f181b7089e011402d8169058e087c26c8c5f14e61dba022c00922fa454c2f385e3147a042c1f683f7008a1b1436386cb0cde024c3538c5f0212201c406863d00a21bec9b58660808b00fc022853f0012454c2f1810b147a179c1fb8b1f01a6024c1ca917d07da1aac40387c503ea49344c040d3852606dc62f82710cda29ca022d17d147a179c1f6868501a6059c355880710121ddc3e2818b012649340a1868f26ea01144d7418b8bc600241498c5f0bee1ea2022c8d3008a265a069c03f0a7e00fc51e85e707da00248a985e302160fdc084818b0c5e096c069418b947a45f400491530bc6042c2f383f702121aac40387c507da024c92686a3080e034c0c5825b140218cc7c8846d066e0e3c50f88ea81a745f435588070f8a024c92687770012062c5008f9113b2287c069897083171aac40387c50126493421d8a0682130a4c0db8c5f04d217dc01a866d0cf20424a2b41858aea024a0c1c03f06763b2c070924282cf14fc01f404b9282012c489411f8b3a059c08f417d850240620bac93f175905ce1298d9a82e300fc2608fd51875058e033803e82bb215c01f414f8c3200fa086c53b007d038e78388070eee131206fc4b5007d034e3628685100e201440887eb1c021e441ce86dc816b3b3c39a4097a2a613442214093807e019c49a408f805e00741fe859f06d5021630b8b0080c310ac01f40598ca61964071403f81a601644f6828d007e018402c89ed01a61344657886f010a1b3c6529330810b018402c89ed01a6150c57c406180b227b401f80d31d0e02140308a6b01a63a1c561869b0c4e4b5c49782e522be47f4056889080c3034c743803f1586021460090fb0a421b4436792d700ae189c03082271d5e24546298b2b0d023f5409a840d193e05c418f8ced0356030a042c0d3010a2be436886cf007e24bc74392d700ae189c561869b180243ec0479309202e4544056814f191e0d14172835c811f0bd466e8eaf03bd02160698e87007e4b5c02b862715861a6c0428cdd0616005409a8eaf11dd021602b8f15047e3cba030c08f00c20214069803f0aee49c496b8e870c4e0cbc06f4061810a00fc0698061011e0da490886b701a64b5c02d80dd1faa) (ReplayFast.packedGroup 6 0x1c5403790c300060064045888f07ca02dc0e881ab262e3aec918400386c605440018099011a0bec048406f86c6173c8a981a102de1c540d581ad003201ec0e880b7070a33cc04c811105f601ba03dc1a106c6454c0b781ab0e2a054403d86f10c660d34341869d116101ee1b19153034205bc0d681ab0e2a01ec07380b702a20d5c1e382fb24c20564458407b8b9e454c04c808d05f62c7c037c8b100de048a00cc129010a01ec05980bd017e030400c81c711e62ef2042c36302521b5404288f3031e05440a981af0d0204d41ab835b006a0b1437a41af86c604a40a981510b9e024c0e285bd0b8607040d681ab0e2a026459a8035277a03ec1ec823a831f04a40c7822e810b0d8c09486d5034202140d981c7095e18b20d0c36304de530c1ac40858252054c1b18151034206ac38a8b35006a021407d81db1142141c0dc823a83431ba40b7c1f302dd054e0a981a10389056e1fb83ff1669033e22480cf02b6022c08081ae845f02bc0494213898206341178d9e838f059409481c6830f02c439440098316084c0538009030d08de1088bee8467492c479825702d508be6d2854d190508b6736833c84574ef454884c8844f053c0ea89468443021c8a9822703fa365c24f83df1c4a392478184d1044208ec07d8c110bc5089e0ef8086844313447158f030b8217445798caf11f1021e2bc8227044236b41048f3f028a366c2e085d117f2127c1ef8e4915e636c427782b1010e06246d081690a9a321a110c221119d089e6d381e31d09088e1078da6844313d40a08bf8843f07040c282c7038a05a40179462843b042406d42198286198c333863d0c2a3e0a0f2c01b018e029c0a180d50d8a1b343c881e50e610856057816884271b1406a403f884200fa108c41f007d083e212803e8413109c01f4201885a00fa032c065007d07fe21b803e83fb10a401f41f7885e00fa0fac433007d07c630e803e83db14d401f41eb897200fa0f1c435007d077e21c803e83b314b401f41d58c4600fa0e8c54b0b4d07262a58e04812715a404941c78ad6024a0e2c56d0125070622780928367115404941a188ae024a0c7c59b012505960b2809282a7137c049413589c2024a094c577012503f62b98092816315c404940af89b2024a052c2c9014902361af80b080fb1a74208406f89aa39ea036caed12a101ae8a9859e80bb454c1ca4021966e3a04a27401b81aa006c010812b0d8a050c09a826b04fe08bc035820f046608040e880930cfe4b94071806d0c2a00fc34981bf096a197c733915b06ea161c95881c5023d0086037810b01aa050c01092b100ba15c48da808c80bb006c095802101b603543628143037e01740538d4f007d0176010806f003604ac06a92b10d8a050c0df92870f6e12dc1b480db2562050c29883a921ea161c0ee8d6f087a3d6c23483ed00fa04a42f34021801600840df806f02160354053801701c600fc3f887e100b9008677f802080df0354049806f00da06fc77f80d500da06ca037c01b0256035495881430d8a024c41087d10f921d1403681bf021601bc046c11f01fa027a037c09301b6133c9e380a702d6054c14c401ba56e016c06a8135072a006c0df806d012615d4227808d05263d34037877e8037016c09a839502164adc05380d50d8a050c7c8801b023e024c0a98373015e008495880db102e4174777843d03da0d220a1c135036e05dc0c7863702560e5495b80d50342050c00d81be836f029c0dac18f0c6e016c09541438286024a0d9c021037d050e085854b0c6e063c09581a100b606fc0538f9102a6047c1b9802101b602bc82e843d0c66096c1a487770f12050c78e40af86e61f4c3e8877d105e42bc952825b0ce61e5200dc57b089e0a4c22580af003506860c78135072a016c95b806d012615d4227808d052619b47a2877e807b161c01e413982161b2440b87cb1c0204e4049858b0aae029c29888f6827309d409c81911f36488a09cc44f036e0b1c10f8df480db01b407180170272036a036c69300da016c09584b70b9e042c1bc8b970b52002c9b6406d814e01b43ab810a827304e402d812b116e00fa09cc279014d01b6036811f0b1604d413580070466038c34986db105a1bec1ca8069005a0c0c095406d8b1616a436280a706c20e640f586e903423fc409584b7027219ac135864f00d906862c586c5026a4ac409c8395025506660048ac88037023400d8034832f32ec35d8cd8820f041c01f402787d200fa004c009004d054e0048152832b002447d4191801228520c7c00912a506360048966831700244d64183801216220bfc0090c6905ae004874c82af0024529414380122a2a09ac00910fd04ae00489fa823f00244f0410b80122742071c009137d036e0048a0481ab002450c40c78012261a053c00911cd027e004893a810b2acc049407185b628da012d45f048e1e2c012403d8b1600f202cc2d705b6267a027d1530172032413782d48013058c004404b8d3e05c480b830b026901166b780928083165401f403b9d46084a004c93d007601041178093007e3c440044041808a3e7401f80090a7218840208f06808b002434586c5231600fa020c805087638048598092807724f401d804100120fec01f85390b5210ec3ed8092808324ac3648931127a1a2c31b86210f4900ee3a78933001214bc01d86371262)) (q (ReplayFast.packedGroup 6 0x139c2c58a0681674d3426040a780064b5412440a58422375a043c0030e4e4b52005c00b010e07fc04d8dc50a9a3232043c1ff0136372a005ca0f0402002a02ac055010e366a04fc165283502663f186712491025e04b821103ee36e204bcdb5041236ca048ccfd04aa3552046c0551b35021e0ff8d9480f300340b988910c620152030c189040500d60fb8d56803737541048de8801336341088d968007001c00d8009018e035406d92b10286000c0df81390036035436292b102861fac3fb80c7013e0b5c01a812a8007000c47980030466006c06380092562035404f820703221a7436281430fd61fdc22887c705ae036c043812b043201e4274806110ed021e16b80348013006c00440858b5e276c910400381b6047c34381e50006060c04292b10036047c06a80c706e631a2042c003021501f60ed81d080f302bc10f4073841e33dc5f7406f8412335a02ac1fd0445014e11b8bec80a302bc984402d86c2534c016400980060022027c1650125011e8a9891480130024053804703ce06fa023c007008e061c11986e702864ac406a84510f8e0d7c06d84e91c1a08740954009808e0d7c00392b1009e1b9c1198e0d0011013e00392b1014e050c06a86c510421fa43a281bf009e02bc028858702d64db40c08b37029606340c2809280a30354362800701b6050c95885312301013e0df8143000e4ac436288210fd2036c29890b6808f001c95881e5023d005e0f581be801732646f7854d1bc9001e00b80070676002a01dcc1303be305a00fcc17002b07f4604400b802e00540058f031a7206342608da717e60c840a281fd00f2368a00ac017000e0cec00b800b002a427c7818d39031a13040038bf3064235dc0a081050695005600b800b1e0634e40c684c1000e00542ef90a506760c842868018802b005400b800b1a7204aa00ac015003e002c78181bf002e002c07e85811e0634e40c684c100361b1c0cc8054803f179c00586d30b021b3c69c80070802464c650904f298e0f341488eaa802b005c00585811e0634e40c684c1000e01ca005c0150eb201bc0058e59002e13449af400b802a005c037805309a2002c0234015803e359c00b801f1862063426084d1002a01bc029804f00a2369a00fc01f002e01bc00385df09ea000c01d807d1daa08843b5822c80fb05b419d81df1b4500ee00b800709620634581833d071e055c04381f51b09007e03780e1002b005c0378053003e001c268800b002a396401d833b26120644314814f0bc213d4043808c80df42740374073867a080c0ca8cbe80df01f400b800709a201bc6188e2b023a0cec07f9309032218a4039406f802e01bc027808d09ea179a03ec06f002e001c84e85e7000613d403e88f309820634042407d802e01f2046c4c1031a04fa042c33b027d01f6003838f067a055c5904073829e021a037d09d002e01cca3f80f300de001c07d85e709ea01cc34e86d1002e01f40c98ebb1ffe0cb410281670922084a03ec985121201ce00b811680df007c2f383fb080200ee0038f9501f640fc75d811d016e00ea027c007002e0cea01dc00b2359007e27b85e7003e014c07d84f309ee13448f7401f802e13cc27b85e10bce15fc07e857909a218a434e8a7b00fa148c4508c110922105c15f80bd003d00e601782f91cbe085c0e9946a8053073c0e8401f83a203f43c14017802e1a642a1800709a2007c01c832d23da38941fc80cb1d764fca00fc5430062001c19a82ac802f1a642a18031000e2be431380d10da21b8c0f091c50bc2178c0148720800f001c2a180170c4e0f043129341214a471408e4017800e150c01886a109a2502435e81e10d9e1b449f59331292600a409640078076100400f86a1002e13440038097061217843b993290c5203f4482888f09220dda003c007007610048e1803b08021344715948f032a080c8528d390982063466882a3042201ca023c0510eb1006600c8d8a8077005c8a9803b061100661088d94800b1cb40a44003803223cc001800500de05dc0db809f26da03540df81d505ae162c0f58c5c806b075406f86668033047c03786390032038c2e7817f0006036c343840f01a9006603786390006036c34380050d8e0bcc1b1801906ae0db42e79317023e05fc70e401985e64f34003811f0b9e454c00c800702fe052c002800301b606d434386c725ce387421e836d054e044200cc1610296001400180db0d0e1b1c8a9806f006a006406e8615103e4b9c37d843d0c5a18f47588007023d000e2e7915306c6021400183fb008e42743098ea3009e05bc2fe8c3e8007173c04288f30b02000c002816122a6160426884ff0e1200d2042c08501ea2554374408581ea1ba478180f50dd2454c08c811b000a00d41fc8c3080f700bc0198035806a09c431786330952223a037c5cf018d00662e7818a800b059400c4003a62e173c1b186d5000602ec037807b03561c548d6808506ae00147d88f8f0c2619247a18526810b454c58f83f70c2501ee1b186d500de032c98b83b706ae1564340867f1f1e3dd4316406f819602ec98b85cf06c6112425284a7235a0edc1ab85592461000e98b85cf03420d8c0a8801922a605bc0d6871500de430c00180b70116223c1f283e1015201ec1ab835b074e18ac7978d770322029454a800d0be2482a03dc3630b9e454c0d0816f035a) (q (ReplayFast.packedGroup 6 0x55696b800282a700447764149a296000a0a3c0111f59051671a800282871af4001413f8d6e000a09cc6e3000504de3598002826b1abc001412d8d36000a095c6990005049e34b8002823f00444ec411d8022275a08dc01111b104660088392821b00441c7410380220e3207ec011040503ee00889de81f3004449640f38022278a071c01105c9034e008895e81a300444b040b58d76000a04cc6bf000501f6360800280c30044549403b8d6a000a00fce3b00050056008801f002a305c01d80610bbe2f1c03e825514422f9203ec007000a24f201dc003002a189c60b401f8006005460b812703ee301200ac615002a00ec00f8be4807701f40088f09178e026c602805707be454c30a80131f7600ec280810280fb194c60c401f800601f434b801f0c1a1844160803b0a1a004478b82a2803f004403e915305ca00ec00f93db0a0a0374787850d1802056203ec011182e007c04d8c0514423892030c003024e07dc1048c051c4a3022011c011066900160438023000a03f4298806117fa36ec0698db7026e1434628406181fa03840118061002214c42d480f506e607bc83e8cdf0fc6080c3e6807c80c3004407980fd01c214c401180050b520dcc0f7907d0fc61f34030807d80fa058c495407d85e6506c0a5914f02c90186001801100261aec1018bbb01c6338a011c02300223e9c0094023800a03f40308023002216a415191e325f601340b2406180c2008e00280fd0b52004c01182a280c3004400280fd0b5201840268129015e024c3fd836325f60a8a026c5a90b1601f402640618022478c151404d982a04dc63140058022004c19a808701fa00141b6810d0242043c4bb8129009a02bc04985870b5e0264910400581fa043408780fd000a25dc043400581c20bfc0908177021e03f40268061016a034407a837303de41f463787e502aa0012068c011199207bc07940b5809a048417f8177021e03f40ee85b50fca1cb40a480d1037a03e405a826081a3000c00981dd01fa16d43f187c50d76034464c406181c20134090812905fe05dc08780fd1b76325c03081dd0b6a1f94396814901f2098439a8725239101860088c97271a048466f81ef00c20da41b181a312f61ff44e18b8b1a120d0c13e8d53223209ca030ccdf02424e8407d920c809b00440908129002603f42d48193009a01849ea81191a12337c09d81ef18c224b418a8ba08233000c819801280c300440304117982604dc63040fd837e000c0b180f504160044001893303da004c07e88c912020b9448882d91aea1aec6bc410ba9061fda083d409000503f60018177022a04840938c1681eb0044079c1631259038600883350025034e00180130d7607f46de40ab8c4e000a00cc85b00061ac445040138006004c65f8019064204fc3d0800722fe03840cd80ab000600641908699027e369c04d80d31b1502ae35a86d48033000c003917f00320a5c6d1401980060044286801907da01540098cbf039645fc9ec91e315c22dbc4298d5d02c602ac2ef827d0dbe2442009c147028232546d18bf30092004a070c0110406048465f814117e5036e001852b020e1aec0cb82111971035e00186e315f218b4176864913f2083206ac545000502fe00184c101ae2a7a043c163126500fe01f85ca809f07ac4864037a2fe000a018c129009d00860e484dd2595004e286815c8023000c0188545037e07ac00180310a8a06fc0b18013002224f40438939000e14ac912858b066624cc28680370242232415c8237004100de00186e5006d021e56180028023000c0b180310026142428685030a8a1a640be8b0f0d0624e408281330192032c61184950c9624f400886bb19c1004e00980bf010e075406d4087800600c42a281bf010e07742958013017e16d43f187c503aa000c01880070a561b94499924d006d03460b1809b09d624ca043c0030d32004c30a80bf000e021c15180a3914235ca043c0030c2a319c1b380310a8a1b9404380ef079a13048eb8eaa810f000c30a8c6700621514372808701a2028c53e92d481a3000c30a8087006215140688dcf0991021e00180310a8a388a009c163000602fc1b380310a8a1b94009808701aa038435d83d1064a386c26040e18006001c97a83670dca036c62c8e172809036e001800712660d9c37281091c2e24c206ac0031616325435d813b18c9021e0018013017e0d9c0ce90d28027000c0188545037e1a640098c350642021c24f84a1127a14a462580458b1602ba009c00300621aec44a8045019a004c043c0030062151496d4045800600c435d8895017e07cc0fc8333109a001c4998545037e1a64295816f127a01140e18a851746127c29480a7015e021c2c58d37127101160ee8c1712da2a145fd8044817f058c00180310a8a035405f80231dae1aec199800702421a6415c89291d922ff400f8b9d060214048ec8bd6817f000c0188545037e035435d800702420a8c44a80bf01c2079c06d40e383aa0ae2070c1d51191036e04d82ee817f000c01886bb0a8a130423a80be81ab001c0908c350006001c09080310a8a3b2419040d1829e075449c40c783d64892060c0030d32161c2c58529025243140b440bf82c6000c003931921a60eec09082b9125623240df8003000e00c429581e71782026c0ff81fd176e2eec5dc84c10a0214142368bbf02d2) (ReplayFast.packedGroup 6 0x3c0ad4025804a001c08f403f83d60754009818b010202ac4488d6304aa49fc682402589c6006c0178037001207ac009819b186a4bd49c68185007605ac0cb816302ea037459a401b805e00dc00d80248067011406040258982004c01a800d0f1649e4a2a8025007d006e01b81bf006e00bc004803303d6004c0c581970082020412489f9001a010c01d91d71c36063ca0f801b1aa9010e01b818b0012010c0bc8abe808700bc0a7822700b6006c8c640418b060102019c02f006e002401991d7004a00ec03c88911bc6065420c4033805e160c01b8009021a010c6fb92790492222c1239197017203340488033099210640b9816f03e20224046803b033e1b540d18c348087160c02d800d021a038c73e8891153a05bc75185df27ee0b5c6ac82111aad00fe00981eb0302213a01ac0df009a07ac1a08aac805f001c0174011821a0042017c037005703f406140278236045408f401f9b2207f46c4401b80b2248c16c80d0802300347d280c502e500260c9800918b6063400882b7001100460048241047900260a486cf006e004401f8013031a010401780088023064c01b801b0bbe2a7400f8011009a004c23b86df001a009c6af8d0316e20694021803d018d009e0038037052d007e0c9820f03c6365c203864c803700dc0c58013032a06340154011802200dc0df818b003d00460c6893d0022018416d8d5f041200d46ac40118036004406680b9127a46bc0f18013004e132200dc011059644ba008c2b7127a46bc00889f90035004649e91af001a08c40318051002200d600d8e270069004649e8011025a061c03e86cf0caa004c020ce270081014600680630be247ea026c13d0982004a020c49f218a02ca01fc1e304023632014c12b0a4a149c01480ae805f08240fb8d888057078c100820f1b1a38946cb401d827200740a440278272052200ec1390ba602c42bd80270152007419c80d6804f041c09b80270272174c2be85d5035e0f9c0be8418804f04e42ea86810cfe01f403f8522803f07ac009401d8272174c2be81b48037078c009400f806600ac00e81108007001c00180270bcd002e34380868007002c05d9377000611b44584003805e4ddc00780bb0066002c20c801b01e2007c23d8161000603dc037400381ee000a01cc0170025003e017800f017600cc005841901de039c05485df01c60d84996402f801600cc020802f000e4dda017c02f003a003c00580bb0172192c035400f804e0074019802b001e2cac096800b01761a0c05c864b003602bc01c83fd01c500e601980bb0c5a179c447847308da03c2013c00b017602e43258094803f016c04580e301e1003e007800b017600bc01980b7083204ac013400f800e04e405d80330016106400d801f016e02e408180bb0066002c20c80ef097e1a249bb8097031e05b40b7803902120b5c0074039829a05fc522401f94c24ddc054400b8156002a007cd6d041235c2001c1e3041e000a005c127001e049c0a186d1028a002c00f803918f614540f48151076100e60118144804f04cc352401f816e0272005c01b024e00bc00e800b028604e43688007015e007c26080e90246494200fc0b7005e072409381430da200ac00e807b01163a6c080925080171a040a186d10d9e06ac0d680e90116399405485110dda002c057401b81ca03ac05d801b0066009c933801f0da2044c08384190c0e007472480ed03ba178c9718cdd0c6638f4028843d099a145401f8fcd00722eac0a5818906da15543e9879100ae286c49e804d037d015e50d81eb073e034a01fc01b006602ec07280ed1c92009c933802b005e106400f80eb000e181c05c81070bc638f428a85e11fc64b8c31986d102263374367863d016e056465594ad019e53a400b811700ae36f46b48659007d015e09281d902d900fe0ef806c804f00cc05d801b083202ac01980bb0036392420c87010c19006e07680e50036015c013812b007e050a02bc01b028a31ec011403f800e1b3c05485e326ee015c240401b80e202ac07680a9000e177c00e802b26ee03ac019812b0d4a023c59586830a26006c11e803f127a00f40df408f805e06a2038c0ab017602e407680a9000e192c0159377027238340fd808e8037006c0f1820f1bb500fe038803f186d015e0548057025609445328095842e18ba038c3810412172a00ac0710026005405180b5012a028c00980b501fe029409a40ff8026008c05180b5002a14042f290fb01fe46da051c0a300e206ba051c015014604fc054800725ea3c32037c06f19bd04fe00981a1002a001ca6d40a38026005405a8013000e068405140a58136029209acdcd03fa36fa04ac823012a178a038c015000e004c09a813f01450046008807080f3004403c41b7802226720cbc0110455000e0cb800280b3004402c414d80220532047c011011d05d60088174836b004411a41b380224f620d7caf900050696008831c81ef004407b4179802205e2092c125000506860088a48833b004497d419b8022284a0ccc011143906560088a208327393c0014191802228ea0c7c011127d063636180028317004431841878936000a0c2c5210005060e00881a4830300441b7417f802228aa0bec011184905ce008899282df00444c5416d8022287a0b5c0112555059e743800282c3242c001415980223f620abc01123c5)))) (q (q (ReplayFast.packedGroup 5 0xc09381430272007c96d80810946127c053860e803f000c09381430272038c00f80e103d606da00fc01f03c6077c6bc401f9aea07fc6bd40038002049c0a1813901fa05ac001830b047e2452001ccdd024e050c09c81b302ae007c01093bb0da20cc40e6814715ca000c023402180020c3428a9308803f000409381430272055c01483150c21006e10d8077022a0dcc08d40199c3a004e25b811c8023000405a8f14801f008c000400d85b20b6c488400b8242002c07a800d04ea038c16c808703da03545f3400d81ea002c09082d904ea038c07e80f71761002e013800d05721cac00582070435003613a890702ce000415c883904ea002c0d0802314d602ac0aa8cdd04362f7c3628c7b131a050c09c80099e3e06fa000c037001e0004006812d001202ac009850d0c21003e000800d0022004c193931f0156003a009c001001a08fc0558001001a454c0aa80dd18a60092008c4950071003e0068119028e090414e931c8003058c0008009001e404400392f50a1a05e461a400f800200240098201001e14146c7850d000e24f400d81be801f002400981ff0002143471281570031000602f8009000e00340158211041e07f40098065005e04ec0a080111886007c0298509025e00ec090938d273e363c0078497098206ec0bb845b1c36475c041870b00020a947a540118022002400684c108ee11b423a80190a1204c40978049004208545f88bf728d648ca00cc009186a006455f4021801a04b400485090262012410a80a10042069a017c0110012001c006812d01b63314260846d08ea00ec00c8cbd186a2ecc2848131037e330c10a858b0a9a086c6368021a3ae0082015c00900561424622802f00224822017c009002601540ae801900e500ae00692c900563674017860902b900be00481911976216c0a08bee805700349648d990012001c24c802b10b62fbc4f98183009a0034004885b17de23bc6bb8cf68057001c0ae8d8900561304017800f273e0504029402f8012026c6cd803b037603640038141046e04849c6817708b6386c8eb80830e16000415282b304e63522008c009001a09b40a9400f96d208445b5400d801e002406a800d092a3e5c099400d801e002428680d50256004c02a815d015601242ef94311aee0034082803502660ffc1fb80bd0192032c0eb81cb163e192c008818f17d6050465b402b801205740cd80da804b05540038170803700cc015400f806e06fc00d8037007e00dc0f58013010212540c5804d004a00bc004819b03de32c416c800f0076475c70d8103044a21cc489400f806e006c0cd804d024e00bc04c8abf032e05ac04d81751a86) (ReplayFast.packedGroup 4 0x454298811b05b607ac0124001820e000400286c502c6001c1d08de701f1001600381bf140e03cc298804e8003001c08381bf0002281c079893d0a620b6c01284b700b627f2000c00706d2003408381bf021e00a40008013172e48840028129015e161c0498169218606c40d98b948027041c00b40018d2200a400986910cd2041c0df85870b1604a405782150062000400181990366067401182591271000600386c506d20034083800f037e043c86f81b121860004002865d0cae0062009c007001a041c0df810f002a07740f790df023e004c08e8109010900560df85b10fc21fb470087910dc218f400a80f901f6000c86f81d5017d00561d190e305b6019a005c00700162342006c015005601a4006402b801a0054016800e802b03d40b1812b005624f400a892a8057001c29582970272050a00ac373020e013c0df400d820e001c07181bf052e07ac00a819b01ea07bc0068cb515a62b5463993368053001c0838296804f0704771402583de220483e400182f60002011d477000100861868000802302d400040038156001c0008023004e009401080010006008c09391530bc617846008cdd015a0042013c0d50005009600180d501f9000e0008023000e049c0a1813901fa000c010c05b02ce0554114804a803f052c2a881648007)) (q (ReplayFast.packedGroup 3 0x14c4006810f0016008400b800301f6186c31f8013136200f408e40178002002400a800b0042001408381bf0a6200340878373002e273c001c00303aa225200bc61b0c7e004c4d8803d138d005649e8a4b01f1002e08381bf0a6204ac002800b015e1a0a009c91f0b61002e08381bf216e1f8c3e2891c800b002408381bf0a621a1c00580f313a6001416d937b0d921e24400933713fa18e403a89888013041c0df85310d0e002c000836d05e60d8c1aa941b013e007c363893d01e609ac4c486390011002e003800106da0034043800b0fe6006a002c9d30d9220044fe805b004d0006003800d020e06fc00080870572) (q (ReplayFast.packedGroup 2 0x400189108003000449e8007015624e431c80f912661854362810b02bd000e003893d0742000405589390d2218fc00180110c2a3d648ad8587096207ac00e81be800700040558939127a03e431b893100b60174464801505b900060078107037e00040f780f48003001c0438001001200540028107037e) (ReplayFast.packedGroup 0 0xb1893d0d8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33850 : (runProg 6 (evenMask 217) (s33850,get4 s33850 0) p33850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h46 h56 h64 h76 h84 h90 h100 h107 h114 h117 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33850 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z806 u76 76),(R (R Z5375 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u114 Z1758 114),Z7142,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2649⟩,⟨⟨Z268,(R (R (R Z4310 u26 26) u90 90) u127 127),Z268,Z268⟩,⟨(R Z1098 u30 30),(R Z5607 u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1974 u118 118),(R Z7356 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),(R Z4995 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6893,Z1358,Z1358⟩,⟨(R u107 Z2217 107),(R Z7526 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3341⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5198 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1580,Z7022,Z1580,Z1580⟩,⟨(R u126 Z2393 126),(R Z7735 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z859 u113 113),Z5424,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1823,Z7182,Z1823,Z1823⟩,(R u56 Z2684 56)⟩,⟨⟨(R u7 Z304 7),(R Z4422 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1127 u118 118),(R (R Z5671 u100 100) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2012 71),Z7398,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5066 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1384,Z6919,Z1384,Z1384⟩,⟨(R u107 Z2237 107),(R Z7592 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3422⟩,⟨⟨Z693,Z5245,Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),Z7051,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u107 Z2434 107),(R Z7757 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5456,Z961,Z961⟩,⟨(R Z1894 u53 53),(R Z7248 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u56 Z2832 56)⟩,⟨⟨(R u71 Z326 71),Z4654,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),Z6029,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z7449 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z5089 u84 84),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1447,Z6942,Z1447,Z1447⟩,⟨(R u107 Z2269 107),Z7630,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3454⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z7080,Z1650,Z1650⟩,⟨Z2489,Z7799,Z2489,Z2489⟩,Z3696⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z4227,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R Z1047 u53 53),Z5519,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1931,Z7283,Z1931,Z1931⟩,(R (R u56 Z2900 56) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z4944 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,Z6515,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z7480,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64)⟩,⟨⟨Z631,(R Z5122 u84 84),Z631,Z631⟩,⟨(R u126 Z1535 126),(R Z6982 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,(R Z7694 u28 28),Z2334,Z2334⟩,Z3521⟩,⟨⟨Z762,(R (R Z5350 u26 26) u90 90),Z762,Z762⟩,⟨(R u65 Z1692 65),Z7114,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z7831,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R (R Z5390 u26 26) u90 90),Z811,Z811⟩,⟨(R (R Z1787 u3 3) u43 43),Z7153,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2659⟩,⟨⟨Z287,(R Z4322 u100 100),Z287,Z287⟩,⟨Z1103,(R Z5616 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z7365,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3018⟩,⟨⟨(R u65 Z430 65),(R Z5020 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z6897,Z1368,Z1368⟩,⟨(R u107 Z2222 107),Z7557,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3359⟩,⟨⟨Z679,(R (R (R Z5207 u26 26) u90 90) u127 127),Z679,Z679⟩,⟨Z1590,Z7026,Z1590,Z1590⟩,⟨Z2403,(R Z7741 u28 28),Z2403,Z2403⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u114 Z909 114),(R Z5431 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u4 Z1828 4),Z7197,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨⟨(R u7 Z310 7),(R Z4471 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1135 7),(R (R Z5707 u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),(R Z7413 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z493,(R (R (R Z5073 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨Z1389,Z6925,Z1389,Z1389⟩,⟨(R u107 Z2241 107),(R Z7596 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3428⟩,⟨⟨Z700,Z5258,Z700,Z700⟩,⟨Z1634,Z7062,Z1634,Z1634⟩,⟨Z2454,(R Z7762 u28 28),Z2454,Z2454⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),(R Z5472 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1900 117),(R Z7253 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z6081,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7456,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5100 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1471 u30 30),Z6957,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7645 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3469⟩,⟨⟨(R u71 Z733 71),(R (R Z5330 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,Z7091,Z1654,Z1654⟩,⟨Z2495,Z7808,Z2495,Z2495⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4263 u26 26) u90 90),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u117 Z1056 117),(R Z5541 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1948 u46 46),Z7293,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4951 u26 26) u90 90) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u120 120),(R Z6555 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2161 u46 46),Z7494,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z641,(R (R (R Z5137 u84 84) u100 100) u127 127),Z641,Z641⟩,⟨(R u126 Z1546 126),(R Z6993 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u125 125),Z7700,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3533⟩,⟨⟨Z773,(R (R (R Z5355 u26 26) u90 90) u100 100),Z773,Z773⟩,⟨(R u65 Z1703 65),Z7126,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z7843,Z2613,Z2613⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z828 1),(R (R Z5401 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1791 u3 3) u43 43),Z7159,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2663 u113 113)⟩,⟨⟨Z291,Z4362,Z291,Z291⟩,⟨Z1110,(R Z5637 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z7379,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u12 Z441 12),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨Z1373,Z6901,Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z7581,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3376⟩,⟨⟨Z683,Z5212,Z683,Z683⟩,⟨(R Z1602 u127 127),Z7038,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2423 u43 43),(R Z7746 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z5436,Z926,Z926⟩,⟨(R u4 Z1834 4),Z7204,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4510 u100 100) u127 127),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1143 7),(R Z5737 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,(R Z7434 u28 28),Z2030,Z2030⟩,Z3105⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,Z6929,Z1393,Z1393⟩,⟨(R u12 Z2255 12),Z7608,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3441⟩,⟨⟨Z704,(R (R Z5313 u26 26) u90 90),Z704,Z704⟩,⟨Z1639,Z7071,Z1639,Z1639⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7766 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4131 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u4 Z976 4),(R Z5502 u127 127),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1908,Z7260,Z1908,Z1908⟩,(R u56 Z2884 56)⟩,⟨⟨Z334,(R (R Z4921 u26 26) u90 90),Z334,Z334⟩,⟨Z1183,Z6269,Z1183,Z1183⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7463,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3203 126)⟩,⟨⟨Z609,(R Z5104 u84 84),Z609,Z609⟩,⟨Z1487,Z6965,Z1487,Z1487⟩,⟨(R Z2318 u46 46),(R Z7649 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3498⟩,⟨⟨(R u71 Z742 71),(R (R Z5338 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,Z7099,Z1658,Z1658⟩,⟨Z2500,Z7815,Z2500,Z2500⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4271 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5571 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z7303,Z1955,Z1955⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z386 u68 68),Z4972,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1248 57),Z6885,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2173,(R Z7502 u28 28),Z2173,Z2173⟩,Z3322⟩,⟨⟨Z649,(R Z5170 u84 84),Z649,Z649⟩,⟨Z1556,(R Z6997 u28 28),Z1556,Z1556⟩,⟨(R u126 Z2377 126),Z7708,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3575⟩,⟨⟨Z782,(R (R (R (R Z5362 u26 26) u90 90) u100 100) u127 127),Z782,Z782⟩,⟨Z1734,(R Z7131 u28 28),Z1734,Z1734⟩,⟨Z2632,Z7848,Z2632,Z2632⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u100 100),Z7166,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u56 Z2672 56)⟩,⟨⟨Z296,Z4380,Z296,Z296⟩,⟨Z1119,(R Z5655 u100 100),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z7390,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z473,(R (R Z5061 u84 84) u100 100),Z473,Z473⟩,⟨Z1377,(R Z6907 u28 28),Z1377,Z1377⟩,⟨(R u107 Z2233 107),(R Z7588 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3385⟩,⟨⟨Z689,(R Z5234 u127 127),Z689,Z689⟩,⟨Z1606,Z7045,Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R Z7751 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4060 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u3 3),(R Z5443 u100 100),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1838 4),Z7224,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z321 71),(R Z4551 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R Z5788 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2047 56),(R Z7445 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3116⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6934,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2259,Z7616,Z2259,Z2259⟩,Z3447⟩,⟨⟨(R u7 Z713 7),(R (R Z5317 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z7075,Z1643,Z1643⟩,⟨Z2484,Z7778,Z2484,Z2484⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4163 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u4 Z989 4),Z5511,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1919,Z7270,Z1919,Z1919⟩,(R u56 Z2891 56)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4939 u26 26) u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u56 Z1197 56),Z6325,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7470,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3231⟩,⟨⟨Z625,(R (R Z5114 u84 84) u127 127),Z625,Z625⟩,⟨(R Z1497 u125 125),Z6975,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2325,(R Z7690 u28 28),Z2325,Z2325⟩,Z3505⟩,⟨⟨(R u71 Z749 71),(R (R Z5342 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),Z7103,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2504,Z7826,Z2504,Z2504⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4283 u26 26) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5591 u100 100),Z1079,Z1079⟩,⟨Z1965,Z7339,Z1965,Z1965⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z398 1),Z4981,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z6889,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u122 122),Z7518,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3333⟩,⟨⟨Z653,(R (R Z5192 u84 84) u127 127),Z653,Z653⟩,⟨Z1566,Z7005,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z7725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨Z798,(R (R Z5368 u26 26) u90 90),Z798,Z798⟩,⟨(R u114 Z1746 114),(R Z7135 u28 28),(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2645,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z807 u76 76),(R (R Z5377 u26 26) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1760 u100 100),Z7143,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2656⟩,⟨⟨Z269,(R (R (R Z4311 u26 26) u90 90) u127 127),Z269,Z269⟩,⟨(R Z1100 u30 30),Z5609,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1975 u118 118),(R Z7357 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R (R Z5001 u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z6894,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),(R Z7527 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3351⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5200 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1581,Z7023,Z1581,Z1581⟩,⟨(R u126 Z2394 126),(R Z7736 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,Z5426,Z864,Z864⟩,⟨Z1824,Z7184,Z1824,Z1824⟩,(R u56 Z2685 56)⟩,⟨⟨(R u7 Z306 7),Z4427,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u118 118),(R (R Z5686 u100 100) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2013 71),Z7400,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3071⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5068 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1385,Z6920,Z1385,Z1385⟩,⟨(R u107 Z2238 107),(R Z7593 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3424⟩,⟨⟨Z695,(R Z5246 u127 127),Z695,Z695⟩,⟨(R (R Z1631 u28 28) u64 64),Z7054,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2438 107),(R Z7759 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),Z5457,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u53 53),(R Z7249 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u56 Z2834 56)⟩,⟨⟨(R u71 Z327 71),Z4666,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z6031,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),(R Z7450 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u12 Z559 12),(R (R Z5090 u84 84) u100 100),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,Z6946,Z1461,Z1461⟩,⟨(R u107 Z2271 107),Z7631,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3455⟩,⟨⟨(R u7 Z722 7),(R (R Z5327 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z7082,Z1651,Z1651⟩,⟨Z2490,Z7801,Z2490,Z2490⟩,Z3707⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4248,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨(R Z1049 u53 53),(R Z5522 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1937,Z7284,Z1937,Z1937⟩,(R (R u56 Z2902 56) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4945 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z6533 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z7481,Z2136,Z2136⟩,(R u126 Z3302 126)⟩,⟨⟨Z632,(R Z5125 u84 84),Z632,Z632⟩,⟨(R u126 Z1536 126),Z6986,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z7695 u28 28),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u12 Z764 12),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1694 65),(R Z7118 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7833,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R (R Z5395 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u3 3),Z7154,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R Z2660 u113 113)⟩,⟨⟨Z288,Z4342,Z288,Z288⟩,⟨Z1105,Z5630,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7366,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z431 65),Z5037,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z6898,Z1369,Z1369⟩,⟨(R u107 Z2223 107),(R Z7568 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3372⟩,⟨⟨Z680,Z5208,Z680,Z680⟩,⟨Z1591,Z7027,Z1591,Z1591⟩,⟨Z2404,(R Z7743 u28 28),Z2404,Z2404⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5432,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1829,Z7198,Z1829,Z1829⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z314 7),(R Z4486 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5716 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z7418,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1390,Z6926,Z1390,Z1390⟩,⟨Z2242,Z7603,Z2242,Z2242⟩,Z3430⟩,⟨⟨Z701,Z5261,Z701,Z701⟩,⟨Z1635,Z7064,Z1635,Z1635⟩,⟨Z2459,(R Z7763 u28 28),Z2459,Z2459⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5486,Z969,Z969⟩,⟨Z1902,(R Z7254 u28 28),Z1902,Z1902⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z4908 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z6145,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7457,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R u62 Z3181 62)⟩,⟨⟨Z599,(R (R Z5101 u84 84) u127 127),Z599,Z599⟩,⟨(R Z1472 u30 30),Z6959,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2295,(R Z7646 u28 28),Z2295,Z2295⟩,Z3472⟩,⟨⟨(R u71 Z736 71),(R (R Z5332 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,Z7092,Z1655,Z1655⟩,⟨Z2497,Z7809,Z2497,Z2497⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R (R (R Z4266 u26 26) u90 90) u100 100),Z194,Z194⟩,⟨(R u117 Z1058 117),Z5544,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u46 46),Z7294,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z368 71),Z4956,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6681,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2162 u46 46),Z7496,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3318⟩,⟨⟨Z644,(R Z5141 u84 84),Z644,Z644⟩,⟨(R Z1547 u90 90),(R Z6994 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2345 u125 125),Z7703,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3545⟩,⟨⟨Z774,(R (R (R Z5356 u26 26) u90 90) u100 100),Z774,Z774⟩,⟨(R Z1706 u113 113),(R Z7128 u28 28),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2619,Z7844,Z2619,Z2619⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z830 1),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1802 107),Z7163,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R Z2665 u113 113)⟩,⟨⟨Z293,(R Z4374 u100 100),Z293,Z293⟩,⟨Z1113,(R Z5646 u127 127),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z7383,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3031 57)⟩,⟨⟨Z447,(R Z5058 u84 84),Z447,Z447⟩,⟨Z1374,Z6903,Z1374,Z1374⟩,⟨(R u107 Z2228 107),Z7583,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3380⟩,⟨⟨Z684,(R Z5221 u127 127),Z684,Z684⟩,⟨(R Z1603 u127 127),Z7040,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2425,(R Z7747 u28 28),Z2425,Z2425⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3903 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u3 3),Z5438,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1835,(R Z7217 u28 28),Z1835,Z1835⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),Z4523,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5752 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,Z7440,Z2041,Z2041⟩,Z3106⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,Z6931,Z1427,Z1427⟩,⟨Z2256,Z7613,Z2256,Z2256⟩,Z3443⟩,⟨⟨Z705,(R (R Z5314 u26 26) u90 90),Z705,Z705⟩,⟨Z1640,(R Z7072 u28 28),Z1640,Z1640⟩,⟨(R (R Z2478 u46 46) u64 64),Z7769,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4142 u84 84) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u4 Z980 4),(R Z5508 u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z7261,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u56 Z2885 56)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4927,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u56 Z1189 56),Z6305,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2115 121),Z7464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3209 126)⟩,⟨⟨Z615,(R Z5105 u84 84),Z615,Z615⟩,⟨Z1490,Z6969,Z1490,Z1490⟩,⟨(R Z2319 u46 46),Z7678,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3500⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5339 u26 26) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z7100,Z1659,Z1659⟩,⟨Z2501,Z7823,Z2501,Z2501⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R Z5580 u127 127),Z1070,Z1070⟩,⟨Z1957,Z7316,Z1957,Z1957⟩,(R u57 Z2941 57)⟩,⟨⟨Z387,Z4977,Z387,Z387⟩,⟨(R u121 Z1274 121),Z6886,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2175,Z7508,Z2175,Z2175⟩,Z3325⟩,⟨⟨Z650,(R (R Z5171 u84 84) u127 127),Z650,Z650⟩,⟨Z1557,(R Z6998 u28 28),Z1557,Z1557⟩,⟨(R u126 Z2380 126),Z7719,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3579⟩,⟨⟨Z787,(R (R Z5363 u26 26) u90 90),Z787,Z787⟩,⟨(R Z1735 u50 50),(R Z7132 u28 28),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2635,Z7851,Z2635,Z2635⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z5419 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,Z7167,Z1819,Z1819⟩,(R u56 Z2673 56)⟩,⟨⟨Z297,Z4383,Z297,Z297⟩,⟨(R Z1124 u118 118),(R Z5661 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),Z7391,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z484,(R Z5062 u84 84),Z484,Z484⟩,⟨Z1378,Z6911,Z1378,Z1378⟩,⟨(R u107 Z2234 107),(R Z7589 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3386⟩,⟨⟨Z690,(R Z5235 u100 100),Z690,Z690⟩,⟨Z1614,Z7046,Z1614,Z1614⟩,⟨Z2429,(R Z7752 u28 28),Z2429,Z2429⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4063,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z943 u3 3),(R Z5447 u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1839,Z7227,Z1839,Z1839⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z322 71),(R Z4587 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5830,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,(R Z7446 u28 28),Z2052,Z2052⟩,Z3117⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6935,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2260 12),Z7623,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3449⟩,⟨⟨(R u7 Z714 7),(R (R Z5319 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z7077,Z1644,Z1644⟩,⟨Z2485,Z7787,Z2485,Z2485⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5513,Z1023,Z1023⟩,⟨Z1924,Z7273,Z1924,Z1924⟩,(R u56 Z2894 56)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u56 Z1200 56),Z6383,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7472,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3232 u64 64)⟩,⟨⟨Z626,(R Z5117 u84 84),Z626,Z626⟩,⟨(R Z1498 u125 125),Z6976,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2326,(R Z7691 u28 28),Z2326,Z2326⟩,Z3506⟩,⟨⟨(R u71 Z751 71),(R (R Z5344 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z7104,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2505,Z7827,Z2505,Z2505⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4295 u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5596 u100 100),Z1082,Z1082⟩,⟨Z1968,(R Z7343 u28 28),Z1968,Z1968⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z415 65),Z4989,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6890,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u122 122),Z7520,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3335⟩,⟨⟨Z654,(R (R Z5195 u26 26) u90 90),Z654,Z654⟩,⟨Z1574,Z7016,Z1574,Z1574⟩,⟨(R u126 Z2388 126),Z7728,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩,⟨⟨Z799,(R (R Z5371 u26 26) u90 90),Z799,Z799⟩,⟨(R u114 Z1755 114),(R Z7136 u28 28),(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2646,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),(R (R Z5380 u26 26) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,Z7147,Z1765,Z1765⟩,Z2657⟩,⟨⟨Z270,(R (R (R Z4312 u26 26) u90 90) u127 127),Z270,Z270⟩,⟨(R Z1101 u30 30),Z5610,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u118 118),(R Z7358 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z427 65),Z5002,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z6895,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2220 107),(R Z7529 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3352⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5201 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,Z7024,Z1582,Z1582⟩,⟨Z2396,(R Z7737 u28 28),Z2396,Z2396⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u50 50),Z5429,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u4 Z1825 4),(R Z7192 u28 28),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2686⟩,⟨⟨(R u7 Z308 7),Z4439,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5691 u100 100),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7407,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3092 u64 64)⟩,⟨⟨(R Z491 u90 90),(R Z5071 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1386,(R Z6922 u28 28),Z1386,Z1386⟩,⟨(R u107 Z2239 107),(R Z7594 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3425⟩,⟨⟨Z696,(R Z5247 u100 100),Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7055,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z7760 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4095,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5463 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z7250 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z328 71),(R Z4671 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),Z6077,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7451 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z5092 u84 84),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R Z1469 u30 30),(R Z6949 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2274 107),(R Z7633 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3456⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5328 u26 26) u90 90) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z7084,Z1652,Z1652⟩,⟨Z2491,Z7803,Z2491,Z2491⟩,Z3708⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R (R Z4255 u26 26) u90 90),(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u117 Z1053 117),(R Z5525 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1940,Z7285,Z1940,Z1940⟩,(R (R u56 Z2903 56) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4947 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6535 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z7490,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z3303 126)⟩,⟨⟨Z635,(R (R Z5126 u84 84) u127 127),Z635,Z635⟩,⟨(R u126 Z1541 126),Z6988,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z7696 u28 28),Z2339,Z2339⟩,Z3528⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5352 u26 26) u90 90) u100 100),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1698 65),Z7123,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7835,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1789 u3 3) u43 43),Z7155,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R Z2661 u113 113)⟩,⟨⟨Z289,Z4343,Z289,Z289⟩,⟨Z1107,(R Z5631 u127 127),Z1107,Z1107⟩,⟨(R u7 Z1986 7),Z7372,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3020 57)⟩,⟨⟨Z436,Z5040,Z436,Z436⟩,⟨Z1370,Z6899,Z1370,Z1370⟩,⟨(R u107 Z2224 107),(R Z7578 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3373⟩,⟨⟨Z681,Z5209,Z681,Z681⟩,⟨Z1600,Z7032,Z1600,Z1600⟩,⟨Z2405,(R Z7744 u28 28),Z2405,Z2405⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5433,Z917,Z917⟩,⟨(R u4 Z1831 4),Z7200,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4494 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5733,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z7419,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3102⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R (R Z5075 u26 26) u84 84) u90 90),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1391,Z6927,Z1391,Z1391⟩,⟨Z2253,Z7605,Z2253,Z2253⟩,Z3434⟩,⟨⟨Z702,Z5266,Z702,Z702⟩,⟨Z1637,Z7068,Z1637,Z1637⟩,⟨Z2463,(R Z7764 u28 28),Z2463,Z2463⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5487 u127 127),Z971,Z971⟩,⟨(R u117 Z1903 117),(R Z7255 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u56 Z2879 56)⟩,⟨⟨(R u71 Z332 71),(R Z4914 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z6209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z7459,Z2083,Z2083⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,⟨⟨Z602,(R Z5102 u84 84),Z602,Z602⟩,⟨Z1484,(R Z6961 u28 28),Z1484,Z1484⟩,⟨Z2310,(R Z7647 u28 28),Z2310,Z2310⟩,Z3489⟩,⟨⟨(R u71 Z739 71),(R (R Z5333 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z7096,Z1656,Z1656⟩,⟨Z2498,Z7810,Z2498,Z2498⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,(R Z5550 u127 127),Z1060,Z1060⟩,⟨Z1951,(R Z7297 u28 28),Z1951,Z1951⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z369 71),Z4959,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6683,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2166,Z7497,Z2166,Z2166⟩,Z3319⟩,⟨⟨Z646,(R (R Z5147 u84 84) u127 127),Z646,Z646⟩,⟨Z1553,(R Z6995 u28 28),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z7705,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3546⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1712,(R Z7129 u28 28),Z1712,Z1712⟩,⟨Z2620,Z7845,Z2620,Z2620⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3868,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z840 65),(R (R Z5410 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),Z7164,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2666⟩,⟨⟨Z294,Z4378,Z294,Z294⟩,⟨Z1114,(R Z5652 u127 127),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7384,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u12 Z453 12),(R Z5059 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,Z6905,Z1375,Z1375⟩,⟨(R u107 Z2230 107),Z7584,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3382⟩,⟨⟨Z685,Z5222,Z685,Z685⟩,⟨(R Z1604 u127 127),Z7042,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2426 u43 43),(R Z7749 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4058 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u3 3),Z5441,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u4 Z1836 4),Z7222,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4527,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5767 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2042 56),Z7442,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3114⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6932,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2257 12),Z7614,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3445⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z7073,Z1641,Z1641⟩,⟨(R (R Z2480 u46 46) u64 64),Z7772,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u4 Z982 4),(R Z5509 u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z7265,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z337 7),(R (R Z4937 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,Z6307,Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z7466,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z620,(R Z5107 u84 84),Z620,Z620⟩,⟨(R Z1495 u125 125),Z6970,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2320 u46 46),(R Z7688 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3501⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z7101,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,Z7824,Z2502,Z2502⟩,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4275 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R Z5586 u127 127),Z1076,Z1076⟩,⟨Z1961,(R Z7322 u28 28),Z1961,Z1961⟩,(R u57 Z2943 57)⟩,⟨⟨(R u1 Z389 1),(R Z4978 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),Z6887,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z7512 u28 28),Z2177,Z2177⟩,Z3326⟩,⟨⟨Z651,(R Z5176 u84 84),Z651,Z651⟩,⟨Z1560,(R Z7000 u28 28),Z1560,Z1560⟩,⟨(R u126 Z2382 126),Z7723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3589⟩,⟨⟨Z788,(R (R Z5365 u26 26) u90 90),Z788,Z788⟩,⟨Z1743,(R Z7133 u28 28),Z1743,Z1743⟩,⟨Z2638,Z7852,Z2638,Z2638⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z5420,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1820,Z7169,Z1820,Z1820⟩,Z2676⟩,⟨⟨Z298,Z4391,Z298,Z298⟩,⟨(R Z1125 u118 118),(R (R Z5662 u100 100) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),Z7392,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5063 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1379,Z6917,Z1379,Z1379⟩,⟨(R u107 Z2235 107),(R Z7590 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3388⟩,⟨⟨Z691,Z5240,Z691,Z691⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z7753 u28 28),Z2431,Z2431⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4067,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z954,(R (R Z5453 u100 100) u127 127),Z954,Z954⟩,⟨Z1871,(R Z7238 u28 28),Z1871,Z1871⟩,Z2825⟩,⟨⟨(R u71 Z324 71),Z4623,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1161 71),(R Z5837 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,(R Z7447 u28 28),Z2058,Z2058⟩,(R Z3118 u122 122)⟩,⟨⟨(R u12 Z553 12),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6936 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u12 Z2261 12),Z7625,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3451⟩,⟨⟨(R u7 Z716 7),(R (R Z5320 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z7078,Z1646,Z1646⟩,⟨Z2486,Z7789,Z2486,Z2486⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,Z5514,Z1044,Z1044⟩,⟨Z1925,Z7275,Z1925,Z1925⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4941 u26 26) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1203,(R Z6493 u28 28),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7475,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3233 u64 64)⟩,⟨⟨Z628,(R Z5119 u84 84),Z628,Z628⟩,⟨(R Z1499 u125 125),Z6978,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2328,(R Z7692 u28 28),Z2328,Z2328⟩,Z3517⟩,⟨⟨Z758,(R (R Z5345 u26 26) u90 90),Z758,Z758⟩,⟨(R u1 Z1674 1),Z7105,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2506,Z7828,Z2506,Z2506⟩,Z3756⟩⟩,⟨⟨⟨Z247,(R (R Z4307 u26 26) u90 90),Z247,Z247⟩,⟨Z1088,(R (R Z5597 u100 100) u127 127),Z1088,Z1088⟩,⟨(R Z1971 u118 118),Z7348,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z418 65),(R Z4990 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1282 u90 90),(R Z6891 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2186 u122 122),(R Z7522 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3337⟩,⟨⟨Z657,(R (R (R Z5196 u26 26) u90 90) u100 100),Z657,Z657⟩,⟨Z1578,Z7020,Z1578,Z1578⟩,⟨(R u126 Z2390 126),Z7729,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3596⟩,⟨⟨Z800,(R (R (R Z5372 u26 26) u90 90) u127 127),Z800,Z800⟩,⟨Z1756,Z7140,Z1756,Z1756⟩,Z2647,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z810 u76 76),(R (R (R Z5381 u26 26) u90 90) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1771,Z7148,Z1771,Z1771⟩,Z2658⟩,⟨⟨Z284,Z4315,Z284,Z284⟩,⟨(R Z1102 u30 30),Z5615,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,(R Z7360 u28 28),Z1977,Z1977⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z428 65),Z5014,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z6896,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2221 107),(R Z7530 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3353⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5206 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1585,Z7025,Z1585,Z1585⟩,⟨Z2401,(R Z7740 u28 28),Z2401,Z2401⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z897 114),(R Z5430 u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u4 Z1827 4),Z7194,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z309 7),Z4443,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1132 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7412,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,Z6923,Z1388,Z1388⟩,⟨(R u107 Z2240 107),(R Z7595 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3427⟩,⟨⟨Z699,(R Z5248 u100 100),Z699,Z699⟩,⟨Z1633,(R Z7058 u28 28),Z1633,Z1633⟩,⟨(R Z2451 u127 127),(R Z7761 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4119 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z5465,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z7252 u28 28),Z1899,Z1899⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z329 71),(R Z4730 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),Z6079,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2080 u120 120),(R Z7452 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u12 (R u4 Z564 4) 12),(R Z5097 u84 84),(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R Z1470 u30 30),Z6955,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2280,Z7639,Z2280,Z2280⟩,Z3458⟩,⟨⟨(R u7 Z725 7),(R (R Z5329 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,Z7090,Z1653,Z1653⟩,⟨Z2493,Z7806,Z2493,Z2493⟩,Z3710⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R (R Z4259 u26 26) u90 90),(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1054,(R (R Z5531 u100 100) u127 127),Z1054,Z1054⟩,⟨(R Z1945 u46 46),Z7290,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u56 Z2904 56) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4950 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6551 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),(R Z7491 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z3306 126)⟩,⟨⟨Z638,(R (R Z5136 u84 84) u100 100),Z638,Z638⟩,⟨(R u126 Z1542 126),(R Z6992 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),Z7697,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3531⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1700 65),Z7124,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z7839,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R Z5398 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1790 u3 3) u43 43),Z7158,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2662 u113 113)⟩,⟨⟨Z290,Z4350,Z290,Z290⟩,⟨Z1108,Z5636,Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7375,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z440,(R Z5041 u127 127),Z440,Z440⟩,⟨Z1372,Z6900,Z1372,Z1372⟩,⟨(R u107 Z2225 107),Z7579,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3375⟩,⟨⟨Z682,Z5211,Z682,Z682⟩,⟨(R Z1601 u127 127),Z7036,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2415,(R Z7745 u28 28),Z2415,Z2415⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5435,Z922,Z922⟩,⟨(R u4 Z1833 4),Z7203,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z4506 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),(R Z7424 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3104⟩,⟨⟨(R u107 Z535 107),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,Z6928,Z1392,Z1392⟩,⟨Z2254,Z7607,Z2254,Z2254⟩,Z3439⟩,⟨⟨Z703,(R Z5276 u127 127),Z703,Z703⟩,⟨Z1638,Z7069,Z1638,Z1638⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7765 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4130 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z973 4),(R Z5493 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z7256 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u56 Z2882 56)⟩,⟨⟨(R u71 Z333 71),(R (R Z4920 u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z6245,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z7461,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z605,(R (R Z5103 u84 84) u100 100),Z605,Z605⟩,⟨Z1485,Z6964,Z1485,Z1485⟩,⟨(R Z2316 u46 46),(R Z7648 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3491⟩,⟨⟨(R u71 Z740 71),(R (R Z5335 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,(R Z7097 u28 28),Z1657,Z1657⟩,⟨Z2499,Z7813,Z2499,Z2499⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1064 117),(R Z5565 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1954,Z7302,Z1954,Z1954⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z370 71),Z4969,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6884,Z1235,Z1235⟩,⟨Z2171,Z7499,Z2171,Z2171⟩,Z3320⟩,⟨⟨Z647,(R (R Z5156 u84 84) u127 127),Z647,Z647⟩,⟨Z1554,(R Z6996 u28 28),Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z7707,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3572⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5361 u26 26) u90 90) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1723,(R Z7130 u28 28),Z1723,Z1723⟩,⟨Z2623,Z7846,Z2623,Z2623⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),Z7165,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u56 Z2671 56)⟩,⟨⟨Z295,Z4379,Z295,Z295⟩,⟨Z1116,(R Z5653 u100 100),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z7388,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3046 121)⟩,⟨⟨Z458,(R Z5060 u84 84),Z458,Z458⟩,⟨Z1376,Z6906,Z1376,Z1376⟩,⟨(R u107 Z2232 107),Z7586,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3384⟩,⟨⟨Z687,Z5225,Z687,Z687⟩,⟨(R Z1605 u127 127),(R Z7043 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2427 u43 43),(R Z7750 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3633⟩⟩,⟨⟨⟨Z35,(R (R Z4059 u26 26) u90 90),Z35,Z35⟩,⟨(R Z941 u3 3),(R Z5442 u127 127),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u4 Z1837 4),Z7223,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u62 (R u56 Z2786 56) 62)⟩,⟨⟨(R u71 Z320 71),Z4546,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5773 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2044 56),(R Z7444 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3115⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6933,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u12 Z2258 12),Z7615,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3446⟩,⟨⟨(R u7 Z710 7),(R (R Z5316 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z7074,Z1642,Z1642⟩,⟨Z2482,Z7777,Z2482,Z2482⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4162 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u4 Z986 4),Z5510,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z7267,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u56 Z2890 56)⟩,⟨⟨(R u7 Z338 7),(R (R Z4938 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1195 56),Z6313,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2119 121),Z7469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3230⟩,⟨⟨Z621,(R Z5108 u84 84),Z621,Z621⟩,⟨(R Z1496 u125 125),(R Z6972 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2323,(R Z7689 u28 28),Z2323,Z2323⟩,Z3503⟩,⟨⟨(R u71 Z748 71),(R (R Z5341 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z7102,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z7825,Z2503,Z2503⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,(R Z5588 u100 100),Z1077,Z1077⟩,⟨Z1963,Z7338,Z1963,Z1963⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z392 1),Z4980,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z6888,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,Z7515,Z2180,Z2180⟩,Z3328⟩,⟨⟨Z652,(R (R Z5177 u84 84) u127 127),Z652,Z652⟩,⟨Z1564,Z7003,Z1564,Z1564⟩,⟨(R u126 Z2384 126),Z7724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3591⟩,⟨⟨Z794,(R (R Z5366 u26 26) u90 90),Z794,Z794⟩,⟨(R u114 Z1744 114),(R Z7134 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2644,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5421,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z7170,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u56 Z2683 56)⟩,⟨⟨(R u7 Z302 7),(R Z4419 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1126 u118 118),(R Z5664 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2010 71),Z7394,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z488 u76 76),(R Z5065 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1381,Z6918,Z1381,Z1381⟩,⟨(R u107 Z2236 107),(R Z7591 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3390⟩,⟨⟨Z692,Z5242,Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7049,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),(R Z7754 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4071,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z958,Z5454,Z958,Z958⟩,⟨Z1893,Z7244,Z1893,Z1893⟩,(R u56 Z2830 56)⟩,⟨⟨(R u71 Z325 71),(R Z4647 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R Z5852 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,(R Z7448 u28 28),Z2071,Z2071⟩,(R Z3119 u122 122)⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z5088 u84 84),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6940,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2262 12),Z7626,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3452⟩,⟨⟨(R u7 Z719 7),(R (R Z5325 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z7079,Z1649,Z1649⟩,⟨Z2488,Z7798,Z2488,Z2488⟩,Z3691⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),(R (R Z4191 u26 26) u90 90),(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨(R Z1046 u53 53),Z5516,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z7276,Z1928,Z1928⟩,(R (R u56 Z2899 56) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R Z4942 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z6495 u28 28),Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z7479,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z629,(R Z5120 u84 84),Z629,Z629⟩,⟨(R u126 Z1530 126),Z6980,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,(R Z7693 u28 28),Z2332,Z2332⟩,Z3519⟩,⟨⟨(R u12 Z759 12),(R (R Z5347 u26 26) u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u65 Z1689 65),(R Z7108 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2602 114),Z7830,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3757⟩⟩,⟨⟨⟨Z267,(R (R Z4308 u26 26) u90 90),Z267,Z267⟩,⟨Z1095,Z5601,Z1095,Z1095⟩,⟨(R Z1973 u118 118),Z7349,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z421 65),(R Z4994 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z6892,Z1341,Z1341⟩,⟨(R Z2187 u122 122),(R Z7524 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3339⟩,⟨⟨Z663,(R (R Z5197 u26 26) u90 90),Z663,Z663⟩,⟨Z1579,Z7021,Z1579,Z1579⟩,⟨(R u126 Z2391 126),(R Z7734 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3609⟩,⟨⟨(R Z805 u76 76),(R (R Z5374 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u114 Z1757 114),Z7141,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2648,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33850 ok33850)
