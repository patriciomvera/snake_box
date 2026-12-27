import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s41946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244383) (lf 909809593470238742) (lf 90117)) (node (lf 125355869642914) (lf 94565113888808) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1035953265466703936) (lf 1663051) (lf 1663051)) (node (lf 109412288167125515646877738) (lf 1130525564072607792) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 110510650499205) (lf 900803497686532120) (lf 101166881767472) (lf 110510650499205)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 9371981933915436531796) (lf 6107603027) (lf 6107603027)) (node (lf 958549) (lf 5682263782215928414216) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 100064887128118) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 1103466580496564236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204310388959) (lf 101164197216264) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073901723) (lf 954846689523728408) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 137998776467478) (lf 6913040483) (lf 6913040483)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138823) (lf 3441003) (lf 747687703466000420) (lf 1138823)) (node (lf 100066766635142) (lf 954863182198259752) (lf 100066766635142) (lf 100066766635142)) (node (lf 981897982089117834) (lf 9150503904843137646664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324327) (lf 16845832296) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 123154362794024) (lf 999906881764573252) (lf 1155085)) (node (lf 7449600047) (lf 7822320301741961707564) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 1117018059967381604) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089207) (lf 7305586267904576503816) (lf 2089207) (lf 2089207))) (node (node (lf 117108257235077) (lf 109960491499584) (lf 117108257235077) (lf 117108257235077)) (node (lf 105016045559963) (lf 119860995244116) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869909) (lf 1130525561656688652) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 7453376393276635529224) (lf 3260675) (lf 3260675))) (node (node (lf 516127) (lf 119856968712216) (lf 516127) (lf 516127)) (node (lf 125907571876035) (lf 102261695447098) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 1130534358689366042) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522871) (lf 6272586620770541846548) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1071946878650482724) (lf 1409392645)) (node (lf 58826892337187) (lf 1008916274136809512) (lf 58826892337187) (lf 58826892337187)) (node (lf 990904631520952460) (lf 8486529204579442917448) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753462198448) (lf 1130514570432561222) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 385035) (lf 524299) (lf 891820485338775620) (lf 385035)) (node (lf 12282388627) (lf 1116987273641803820) (lf 12282388627) (lf 12282388627)) (node (lf 14161600663) (lf 1130485978969063432) (lf 14161600663) (lf 14161600663)) (node (lf 1007675) (lf 7305649318299359805448) (lf 1007675) (lf 1007675))) (node (node (lf 10268893331) (lf 954873081225707592) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 136354475212896) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 6493920523659648335884) (lf 3162383) (lf 3162383))) (node (node (lf 532505) (lf 918817891968090136) (lf 532505) (lf 532505)) (node (lf 8412670170696942895236) (lf 9371954898024021098554) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941351) (lf 1103503965503078436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3195205) (lf 1071957876316946452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3408255) (lf 891803991053746214) (lf 1105927)) (node (lf 26941055131661) (lf 1144034160575987752) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9371927886321861476428) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 134705073422430) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 15301959780) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 123157785346106) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101239449) (lf 1103490769484300296) (lf 15101239449) (lf 15101239449)) (node (lf 2007261) (lf 8781397851398063046664) (lf 2007261) (lf 2007261))) (node (node (lf 10268893333) (lf 1144034161180262490) (lf 10268893333) (lf 10268893333)) (node (lf 139650796044446) (lf 8412553067204515938358) (lf 139650796044446) (lf 139650796044446)) (node (lf 140202833862815) (lf 1130496975025029142) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 6125012663782550487052) (lf 3391773) (lf 3391773))) (node (node (lf 15235063971) (lf 9371864807339775852568) (lf 15235063971) (lf 15235063971)) (node (lf 1646665) (lf 1026932871938015296) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1130500274902138922) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293521) (lf 747680008495218710) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 155659) (lf 3375457) (lf 828753601236353050) (lf 155659)) (node (lf 125355869642884) (lf 13422362664) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 126450951569472) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315742797) (lf 138001461477438) (lf 7315742797) (lf 7315742797))) (node (node (lf 900803497552822404) (lf 1026904286984699928) (lf 891809488611885104) (lf 900803497552822404)) (node (lf 8707709976289488486540) (lf 123156845821996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1117012562409242714) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7010429355525432049672) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 102263910039610) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 126457259802696) (lf 136351858475160) (lf 136351858475160)) (node (lf 121510733439179) (lf 1130494775330652172) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881521099734106302) (lf 7231979435594699227144) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 981886983952621706) (lf 1035911484024356888) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 15235375299) (lf 8265123229802647207990) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3309867) (lf 882782498147827724) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3260783) (lf 6494019616045590200356) (lf 1204363)) (node (lf 1035927981061849222) (lf 1144014369366392872) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 8412670170690432434248) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503516619794991923246) (lf 1130514569895690302) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81000834017446539126980612) (lf 9329000488) (lf 108864000032838) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 8486421102795223040044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002017000365523092) (lf 137998105485324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023607) (lf 675614717875765256) (lf 2023607) (lf 2023607))) (node (node (lf 954846693886673028) (lf 123154362794048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911211163) (lf 14227947604) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 1130534357749841932) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 8781541966586139164680) (lf 3547567) (lf 3547567))) (node (node (lf 6375596059) (lf 10201415704) (lf 6375596059) (lf 6375596059)) (node (lf 117111747322053) (lf 8043681238323460374586) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 1130500274499485732) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 7453178241490100633620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 792724800862027814) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1144024264971190312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472097415308) (lf 9371981927318366765128) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 974947) (lf 134703462809670) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 8781650085962545086532) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 1843413) (lf 1130493675550572552) (lf 1843413) (lf 1843413)) (node (lf 1007725) (lf 738665112659066888) (lf 1007725) (lf 1007725))) (node (node (lf 100615985488019) (lf 109960491778120) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823216705591) (lf 136354743648356) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 137998642053140) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293455) (lf 7305577262904345001996) (lf 3293455) (lf 3293455))) (node (node (lf 794689) (lf 1116976278525181976) (lf 794689) (lf 794689)) (node (lf 12027628456416746422278) (lf 1144016568390074426) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1108016365720846502) (lf 1130534359360454692) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260743) (lf 882786897804951572) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 83571943604235) (lf 999890383721447462) (lf 581639)) (node (lf 11068532859376786292772) (lf 1144037459110920232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 9371954907919625748556) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 5460866824533992112136) (lf 2023635) (lf 2023635))) (node (node (lf 139273) (lf 1138794) (lf 139273) (lf 139273)) (node (lf 105015642841255) (lf 136351925076026) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711950489) (lf 137997836746760) (lf 16711950489) (lf 16711950489)) (node (lf 1810621) (lf 7305676339897124077576) (lf 1810621) (lf 1810621))) (node (node (lf 101715094446217) (lf 1117018061242564708) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 900819985864589366) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612367) (lf 1103486372377247766) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244321) (lf 7305604284502109274124) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 8486511163792654336024) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1008922871206674496) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 1130511270018580522) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424597) (lf 882806692101259286) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 101165405372442) (lf 548883)) (node (lf 56628540153895) (lf 15033172008) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 139646433312832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315497005) (lf 138001998348358) (lf 7315497005) (lf 7315497005))) (node (node (lf 106507) (lf 94567328481320) (lf 891817192172601406) (lf 106507)) (node (lf 3288719399) (lf 136350985551916) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 1035951066711900256) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 666607517010395144) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 1008908577555300359) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1130507969470382092) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 8191210127429340741640) (lf 2105599) (lf 2105599))) (node (node (lf 221197) (lf 7822194189957278826520) (lf 221197) (lf 221197)) (node (lf 46734412161093) (lf 9371972910223507357750) (lf 46734412161093) (lf 46734412161093)) (node (lf 1035953273856082082) (lf 138001058578458) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211569) (lf 1071933684510949388) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3482023) (lf 7453277329477995986980) (lf 1597587)) (node (lf 26940786663433) (lf 123151745286184) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 9371900862525073948744) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 1130534361105285182) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 139647305891880) (lf 12348883024) (lf 112711552835717)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 1827015) (lf 138001997799494) (lf 1827015) (lf 1827015)) (node (lf 206716307161204) (lf 7305604282303086018568) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238247673875) (lf 126453166161984) (lf 30238247673875) (lf 30238247673875)) (node (lf 9224227824150619963546) (lf 125358956118106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761933) (lf 1103473178103300116) (lf 761933) (lf 761933)) (node (lf 3227913) (lf 74773770665992) (lf 3227913) (lf 3227913))) (node (node (lf 10671579287) (lf 819738699360550936) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 9371864826031473524794) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029942616103) (lf 1103489671851704356) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 828752501322055700) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 3391869) (lf 909828290939273254) (lf 11074084997)) (node (lf 102815948431523) (lf 112157300195368) (lf 102815948431523) (lf 102815948431523)) (node (lf 6376005711) (lf 8265096220299510841420) (lf 6376005711) (lf 6376005711)) (node (lf 1007699) (lf 138002265931850) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 14227767307) (lf 108858631127110) (lf 1695889)) (node (lf 11437260579116744491030) (lf 125356540198966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843401) (lf 1130496974085505032) (lf 1843401) (lf 1843401)) (node (lf 2056429) (lf 828753600028393480) (lf 2056429) (lf 2056429))) (node (node (lf 6715326495144419672198) (lf 1008918476045942860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 96114251527134608588390430) (lf 139653412798566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 1130534358286712852) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227927) (lf 666609717644263436) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 8412616101106624823320) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 981894675969933376) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 138001058676774) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 909808495569223700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1630343) (lf 83565568262155) (lf 101166479114282) (lf 1630343)) (node (lf 97318390292621) (lf 126450951569448) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750395977) (lf 8265123246295321624660) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 6272523563778688778248) (lf 2056371) (lf 2056371))) (node (node (lf 663569) (lf 17046790270) (lf 663569) (lf 663569)) (node (lf 135802505322663) (lf 14630469696) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189211) (lf 137997836943368) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975227967) (lf 765686710423339016) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 828746454143238280) (lf 1144040758518464614) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 5033746499) (lf 1035927976698970166) (lf 5033746499) (lf 5033746499)) (node (lf 9371954918371161129118) (lf 1130512368188047382) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195173) (lf 828752500785184780) (lf 3195173) (lf 3195173))) (node (node (lf 55528088969251) (lf 8486529178191163850776) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 1008926169741606976) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173291) (lf 1103503965905731626) (lf 59930565173291) (lf 59930565173291)) (node (lf 3359067) (lf 8191210135125922136086) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 891797395594592282) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 16643981352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 8265060189303468556360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676941) (lf 16845832272) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155211) (lf 9060220968) (lf 1071961177267748926) (lf 1155211)) (node (lf 4228243499) (lf 8264979109117012951084) (lf 4228243499) (lf 4228243499)) (node (lf 12544308438262509879316) (lf 1144037459111002208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 6272568599774962565128) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 102263910383674) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957909018) (lf 126457528238156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 1130514566540247052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 7453367386077380771848) (lf 3187075) (lf 3187075))) (node (node (lf 1279072873453092876) (lf 10201071640) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 97926090784102505085681668) (lf 900822184887844922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 1130514567479771162) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277107) (lf 8191029990041315360788) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3539315) (lf 891802891542118436) (lf 872488965)) (node (lf 57727649128485) (lf 136347495432232) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713566560397) (lf 9371927884122838220872) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248936113) (lf 138001863278660) (lf 17248936113) (lf 17248936113))) (node (node (lf 918828891648401546) (lf 94567328989228) (lf 7453376422963449479230) (lf 918828891648401546)) (node (lf 3959840803) (lf 1026915280154820652) (lf 3959840803) (lf 3959840803)) (node (lf 1630359) (lf 1130480481410842632) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 10256632915856673923078) (lf 139647037456448) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12685099180) (lf 139652607492186) (lf 12685099180) (lf 12685099180)) (node (lf 15101305045) (lf 134702523645972) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 5682263784414951669772) (lf 3178765) (lf 3178765))) (node (node (lf 14966579351) (lf 7379535382582227583000) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 8486484160886587736122) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526599) (lf 1103492970386636836) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408193) (lf 891813891221798932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 1071957877524906022) (lf 13221601413)) (node (lf 837764100167843978) (lf 1144030862041055272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 111830139851395718072385586) (lf 138003608223824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 15033491552) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503480342) (lf 139650191573046) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1646745) (lf 1103486371437723656) (lf 1646745) (lf 1646745)) (node (lf 2105581) (lf 7453232278088559411208) (lf 2105581) (lf 2105581))) (node (node (lf 1677910025) (lf 1008922874092453972) (lf 1677910025) (lf 1677910025)) (node (lf 140200551866527) (lf 7379535399074901999670) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321423) (lf 1130493676490096662) (lf 15101321423) (lf 15101321423)) (node (lf 3195163) (lf 7453160222693544607756) (lf 3195163) (lf 3195163))) (node (node (lf 6644129827) (lf 8265060162915189489688) (lf 6644129827) (lf 6644129827)) (node (lf 15503794375) (lf 109958276907072) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 137999850012710) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178833) (lf 7010456384819777716246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 7453376411968333201450) (lf 79791760533807327459983364)) (node (lf 103915728511141) (lf 1144050653250650152) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502292496) (lf 9371954912317672259668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 7453115184498247565320) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 100064886784054) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925158) (lf 868416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 666609718919331852) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 855785093397463048) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6107389979) (lf 10200875032) (lf 6107389979) (lf 6107389979)) (node (lf 13356277955) (lf 7822320307239519846454) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348688) (lf 137998776270870) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227943) (lf 765688907835981836) (lf 3227943) (lf 3227943))) (node (node (lf 88255274378863047984037892) (lf 9372062965723380514840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 1035951066443415616) (lf 110514274869385) (lf 110514274869385)) (node (lf 58830516477995) (lf 1130534359763107882) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490139) (lf 8191237156723686408214) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 82470352060438) (lf 155653)) (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 125351439925312) (lf 50032947060803) (lf 50032947060803)) (node (lf 109412288176132714901618730) (lf 138000521297968) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 684626317392527492) (lf 918817895927611416) (lf 7305766433879904206896) (lf 684626317392527492)) (node (lf 6936768500368374268044) (lf 112161729380396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1745107) (lf 1008926170412744794) (lf 1745107) (lf 1745107)) (node (lf 2040053) (lf 6124985639985762959368) (lf 2040053) (lf 2040053))) (node (node (lf 3422773267) (lf 1116992772475125814) (lf 3422773267) (lf 3422773267)) (node (lf 136901614297241) (lf 119860189937736) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350227) (lf 1130488178260787212) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310388927) (lf 999900281473581064) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120409073868947) (lf 981868287690604568) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 909828289194442764) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3457387) (lf 8191102056431446442020) (lf 1204359)) (node (lf 126455045701766) (lf 1026920777309929512) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 9371864833728054919240) (lf 1679437) (lf 1679437)) (node (lf 61030076833871) (lf 134706147819630) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5167521805) (lf 123154631229480) (lf 107764488405060) (lf 5167521805)) (node (lf 1450033) (lf 900814490588217388) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 1144039658134257764) (lf 14832804037) (lf 14832804037)) (node (lf 17114783927) (lf 7453160220494521352200) (lf 17114783927) (lf 17114783927))) (node (node (lf 83572884127876) (lf 112159514787904) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648923) (lf 123159530176596) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869901) (lf 134699570495500) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 891787498379329544) (lf 3318163) (lf 3318163))) (node (node (lf 778271) (lf 123155503644696) (lf 778271) (lf 778271)) (node (lf 117111747289283) (lf 1116994970222854202) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260036) (lf 1103473179177041956) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359035) (lf 828747003763834900) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 828755801064947750) (lf 2483134469)) (node (lf 58827831877675) (lf 1026930672914726952) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 1026930673317609544) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17181819056) (lf 134703462613062) (lf 17181819056) (lf 17181819056))) (node (node (lf 385031) (lf 1138752) (lf 107759119499332) (lf 385031)) (node (lf 12550824099) (lf 1144008871808679980) (lf 12550824099) (lf 12550824099)) (node (lf 16577716423) (lf 1103466580228128776) (lf 16577716423) (lf 16577716423)) (node (lf 2089211) (lf 7453223270889304653832) (lf 2089211) (lf 2089211))) (node (node (lf 100615985504407) (lf 981894679258415176) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823350956087) (lf 139653010145376) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 1103492969312894996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 828743704692031500) (lf 3211535) (lf 3211535))) (node (node (lf 794649) (lf 1026904284635594776) (lf 794649) (lf 794649)) (node (lf 8412670172895966150788) (lf 9371972912422530613306) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143297191) (lf 1130525563267301412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 7305793440084505690132) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3441023) (lf 891803992664358950) (lf 73735)) (node (lf 59926672416811) (lf 1026943867054456872) (lf 59926672416811) (lf 59926672416811)) (node (lf 14966972619) (lf 8486511192379956658252) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 138003608305758) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 15435874315) (lf 139277) (lf 139277)) (node (lf 105015777091735) (lf 125356808634426) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711852233) (lf 1130512367248523272) (lf 16711852233) (lf 16711852233)) (node (lf 2007229) (lf 828755799051681800) (lf 2007229) (lf 2007229))) (node (node (lf 101715094462601) (lf 1117015861950873696) (lf 101715094462601) (lf 101715094462601)) (node (lf 139650796011678) (lf 8486340043499488362550) (lf 139650796011678) (lf 139650796011678)) (node (lf 14967070927) (lf 1130500273559961622) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 6272586616372495335436) (lf 3490077) (lf 3490077))) (node (node (lf 11476983971) (lf 981868288764755992) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453701) (lf 112157300195392) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 134702523826218) (lf 57731139051561) (lf 57731139051561)) (node (lf 3342673) (lf 765694405394120726) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 7010528444612839030810) (lf 286731)) (node (lf 1368103) (lf 13690830888) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1117019159478976576) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742765) (lf 134703329247300) (lf 7315742765) (lf 7315742765))) (node (node (lf 900803498022609030) (lf 1035911486507892760) (lf 891809490222497840) (lf 900803498022609030)) (node (lf 8707709974640019669132) (lf 125355869110316) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1794259) (lf 1144034160576118874) (lf 1794259) (lf 1794259)) (node (lf 8523817079) (lf 7231790284410349322248) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 900822189384204346) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 13422641224) (lf 136351858475160) (lf 136351858475160)) (node (lf 121510733373595) (lf 1130496974353940492) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445881521099733975230) (lf 7305766411889671651336) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 981886983751221386) (lf 1143997876691861528) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8338874188302428700867) (lf 9371927874227233570870) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 891789697402585100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335435) (lf 3285391) (lf 828759099465662500) (lf 1335435)) (node (lf 26940786663461) (lf 102258876825640) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710789) (lf 8486457146985404858440) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538449985582) (lf 138001460625470) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 95117487743109) (lf 136348770959400) (lf 1071965575314260038) (lf 95117487743109)) (node (lf 11215841098488869093392) (lf 918828889097732140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827027) (lf 137998776573974) (lf 1827027) (lf 1827027)) (node (lf 2039929) (lf 6125012661583527231496) (lf 2039929) (lf 2039929))) (node (node (lf 116558232961156) (lf 125353386082368) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 136353669906516) (lf 102816351084699) (lf 102816351084699)) (node (lf 794717) (lf 1130485979774369812) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 909801896888844296) (lf 3383707) (lf 3383707))) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 8265042167208377647162) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 134702523777060) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162431) (lf 693635711844433940) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 855785095410728998) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 954875276826345512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117002666804592712) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 138001997692998) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 13690830859) (lf 1071964470836527172) (lf 1187979)) (node (lf 34638307680295) (lf 112162400469046) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745097) (lf 1103473177297993736) (lf 1745097) (lf 1745097)) (node (lf 893021) (lf 8781388844198808289288) (lf 893021) (lf 893021))) (node (node (lf 10671546515) (lf 1117002668079775816) (lf 10671546515) (lf 10671546515)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825364451359) (lf 1103503964429336596) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326223) (lf 7453151215494289850380) (lf 3326223) (lf 3326223))) (node (node (lf 6510092313) (lf 1143997876692058136) (lf 6510092313) (lf 6510092313)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 1130496976098770982) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293511) (lf 891794095449096212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 102263909990407) (lf 1071947978162110502) (lf 1122439)) (node (lf 11068532859376786243596) (lf 1035953265466703912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040845519) (lf 1026932872340865100) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 5534653800828964536328) (lf 2023603) (lf 2023603))) (node (node (lf 3288473609) (lf 16643981323) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 13422362688) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711753881) (lf 1103503963624030216) (lf 16711753881) (lf 16711753881)) (node (lf 9445858999802391134396) (lf 7453250292487068925960) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10268876937) (lf 1144039659006836836) (lf 10268876937) (lf 10268876937)) (node (lf 1597507) (lf 918834384642506806) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1130507970141470742) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277089) (lf 7453178237092054122508) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 1008889886529028120) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1026937269984591936) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 1130512369530224682) (lf 61030211084363) (lf 61030211084363)) (node (lf 3473749) (lf 999900282413105174) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 7453340374375221149722) (lf 548899)) (node (lf 56628540203047) (lf 15301640232) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813212455107) (lf 1144050653250650176) (lf 113813212455107) (lf 113813212455107)) (node (lf 1941733) (lf 134703731900490) (lf 1941733) (lf 1941733))) (node (node (lf 221195) (lf 1138728) (lf 909831590682116158) (lf 221195)) (node (lf 4228259887) (lf 139649520484396) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (node (lf 8523800631) (lf 666607518621007880) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161207443) (lf 1008908580441292858) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 119860458373196) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1103489670241091596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249067233) (lf 855758702970912776) (lf 17249067233) (lf 17249067233))) (node (node (lf 761883) (lf 8264916047727113371672) (lf 761883) (lf 761883)) (node (lf 55530505183301) (lf 9371981917422762115126) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 1130507970409906202) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 5682272796012252938260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3359091) (lf 792723701350400036) (lf 1597603)) (node (lf 57727649128487) (lf 125351036977192) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 8265123239698251857992) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 1103490773510832196) (lf 17114718415) (lf 17114718415))) (node (node (lf 774698310208405636) (lf 900814492802809900) (lf 122058139566174) (lf 774698310208405636)) (node (lf 11879678096) (lf 8486511174787770613804) (lf 11879678096) (lf 11879678096)) (node (lf 2023647) (lf 138002266234954) (lf 2023647) (lf 2023647)) (node (lf 206716307144808) (lf 7453178234893030866952) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 30238650343447) (lf 9060565056) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224218816401005428890) (lf 126458467762266) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305051) (lf 1130494775867523092) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 999873891047030792) (lf 3260681) (lf 3260681))) (node (node (lf 12819095707) (lf 7379517368183718068248) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 8265096210403906191418) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1130511269615927332) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 6494001592850987663380) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 101166210482214) (lf 13221568645)) (node (lf 837764100167843978) (lf 1117004865827602472) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 8412670172889455689804) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130525565817438282) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 14228217940) (lf 999907975907491910) (lf 1302667)) (node (lf 11437512784544503578662) (lf 126456051843126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040033) (lf 1130500272620437512) (lf 2040033) (lf 2040033)) (node (lf 2056413) (lf 7010510420318724866056) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 1035940073810214988) (lf 1253401) (lf 1253401)) (node (lf 96114251522628260181950494) (lf 16643981418) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12913288357382577569822) (lf 1103466581167652886) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277079) (lf 8781316788803793485836) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 8486403077401597247512) (lf 2885984291) (lf 2885984291)) (node (lf 113812943986883) (lf 1008916274136809536) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 1130507971215212582) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440973) (lf 81370840432660) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1122313) (lf 83572212170776) (lf 7453340383171314171946) (lf 1122313)) (node (lf 103915460059301) (lf 1117019159478976552) (lf 103915460059301) (lf 103915460059301)) (node (lf 53331750363153) (lf 9150566961834990714964) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 7010393326728413020168) (lf 1859795) (lf 1859795))) (node (node (lf 5436219409) (lf 837769595577647158) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 15033172032) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398212635) (lf 1130534357481406472) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826975096895) (lf 828759097586614280) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1269787) (lf 136348770959466) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 100062672191542) (lf 5570617411) (lf 5570617411)) (node (lf 1843297) (lf 1103492969447112726) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 7305649320498383061004) (lf 3227941) (lf 3227941))) (node (node (lf 55528357437477) (lf 9150620972045170425880) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1035947767908483136) (lf 57729259970569) (lf 57729259970569)) (node (lf 59930564976683) (lf 1130525563669954602) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391835) (lf 7305793441184017317910) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 6494001601647080685604) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 17046683688) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 8412634141893413404744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676909) (lf 134705074077790) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 9328656424) (lf 891820490707484740) (lf 1269899)) (node (lf 7449468971) (lf 954857684640202796) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726246480931749908) (lf 9372063005305799114848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2040055) (lf 828744803935240200) (lf 2040055) (lf 2040055))) (node (node (lf 1220629) (lf 1116994971498381370) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957843482) (lf 13691076684) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 134699570298892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 882780299124572168) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 981886979388473402) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076771388835266596) (lf 137999044706330) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359031) (lf 675621314945531924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 891802893152731172) (lf 1409359877)) (node (lf 57727112224777) (lf 139646432968744) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793849485) (lf 8412724213885960978504) (lf 121509793849485) (lf 121509793849485)) (node (lf 17181819116) (lf 1130525565414785092) (lf 17181819116) (lf 17181819116))) (node (node (lf 918828891447050372) (lf 1116987274916986924) (lf 891817185193279550) (lf 918828891447050372)) (node (lf 11289668611578869858322) (lf 9150611975841031946284) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023575) (lf 1103463281693196296) (lf 2023575) (lf 2023575)) (node (lf 1040507) (lf 6493992579054663139336) (lf 1040507) (lf 1040507))) (node (node (lf 10256632915856606773254) (lf 139646432968715) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 138001058529300) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6051198665889813790732) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 837753100688637976) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 981886980462428218) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526567) (lf 1130514568150859812) (lf 131407143526567) (lf 131407143526567)) (node (lf 3440961) (lf 909828289731313684) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 102266058326154) (lf 1008926169741606952) (lf 102266058326154) (lf 102266058326154)) (node (lf 6375989319) (lf 9371900864724097204300) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 16442523728) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 15033171979) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 12482773050) (lf 105015777091763) (lf 105015777091763)) (node (lf 2039961) (lf 1130507969201946632) (lf 2039961) (lf 2039961)) (node (lf 2105565) (lf 747672310303211528) (lf 2105565) (lf 2105565))) (node (node (lf 1677893641) (lf 1117009265149542484) (lf 1677893641) (lf 1677893641)) (node (lf 140200551833759) (lf 7527109351664846848054) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 1103473178237517846) (lf 17114603743) (lf 17114603743)) (node (lf 3244315) (lf 675616915288408076) (lf 3244315) (lf 3244315))) (node (node (lf 11208532131) (lf 8486421091800106762264) (lf 11208532131) (lf 11208532131)) (node (lf 15503777987) (lf 1117002666804314176) (lf 15503777987) (lf 15503777987)) (node (lf 66527500754985) (lf 1130525563401519142) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211601) (lf 8191048005539336503318) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605864921497911300) (lf 10201686040) (lf 891806190077001770) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 9150611997831264501844) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007157) (lf 630578719991365640) (lf 2007157) (lf 2007157))) (node (node (lf 96766755176584) (lf 918834388870463542) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361651925142) (lf 16643981376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 1130484879725854732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 882806691161735176) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590957989897410068490) (lf 819738698689347608) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 8265042165009354391606) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 1103503964563554326) (lf 15101321437) (lf 15101321437)) (node (lf 3260711) (lf 765688909446594572) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 11543085096) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512009) (lf 123152416636992) (lf 13490512009) (lf 13490512009)) (node (lf 109412288176133265261609034) (lf 1130507971886301232) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539291) (lf 882787997316579350) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 999881587628425238) (lf 286725)) (node (lf 125355399856260) (lf 12482723880) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1117018059967332416) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613))) (node (node (lf 7379382255801213173892) (lf 954846692946640920) (lf 7305793455477668479024) (lf 7379382255801213173892)) (node (lf 8707709976289488486564) (lf 116559775957036) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698586323) (lf 9371954915616207143002) (lf 14698586323) (lf 14698586323)) (node (lf 2007269) (lf 6272559592575707807752) (lf 2007269) (lf 2007269))) (node (node (lf 5570256915) (lf 1144014370239397942) (lf 5570256915) (lf 5570256915)) (node (lf 12416630936) (lf 123158724870216) (lf 12416630936) (lf 12416630936)) (node (lf 122610379350219) (lf 1103472078054785036) (lf 122610379350219) (lf 122610379350219)) (node (lf 140203773386943) (lf 101164197412872) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 837756402512576650) (lf 1008889885857480728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15235342531) (lf 8412670160794827784246) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1103472078994309146) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 101164465651724) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3506539) (lf 747687705076613156) (lf 1335431)) (node (lf 1035927981061849222) (lf 1035927976698888232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921925) (lf 8043735289215570313288) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324303) (lf 1130511271360757822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167489029) (lf 126452897726504) (lf 1071964475802632260) (lf 5167489029)) (node (lf 35737416622121) (lf 8265060173910305767468) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832803989) (lf 1144040757645885542) (lf 14832803989) (lf 14832803989)) (node (lf 2023655) (lf 675614716265152520) (lf 2023655) (lf 2023655))) (node (node (lf 954846693886673028) (lf 116557561364544) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015911276715) (lf 125358553464916) (lf 105015911276715) (lf 105015911276715)) (node (lf 761947) (lf 137998105378828) (lf 761947) (lf 761947)) (node (lf 3350935) (lf 8191246156226359771144) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 125354526933016) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 7527172404258653405242) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 1130494776941264932) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3391803) (lf 7010456383720266088468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 828759099599880230) (lf 4630618117)) (node (lf 58827831894059) (lf 1035937872303685672) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464460) (lf 9150611991234194735176) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17181802672) (lf 138001997496390) (lf 17181802672) (lf 17181802672))) (node (node (lf 385055) (lf 13422878792) (lf 1071964470836330564) (lf 385055)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 14966907031) (lf 1130488177992351752) (lf 14966907031) (lf 14966907031)) (node (lf 2056411) (lf 738665111048454152) (lf 2056411) (lf 2056411))) (node (node (lf 10671562903) (lf 1008916276754251848) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956079) (lf 126459138850916) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 1130514567077117972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 7010429357724455305228) (lf 3244303) (lf 3244303))) (node (node (lf 532497) (lf 1035911484024553496) (lf 532497) (lf 532497)) (node (lf 8412670172896167501956) (lf 9371981919621785370682) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805189808295) (lf 134701181108260) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 7453367392674450538516) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3473791) (lf 8781559997477323096102) (lf 188423)) (node (lf 24741897609229) (lf 1035951066443415592) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1008918473831350348) (lf 16040714443) (lf 16040714443)) (node (lf 2056439) (lf 1130534363252768862) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 15436177510) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 126456320278586) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295834777) (lf 1130514566271811592) (lf 14295834777) (lf 14295834777)) (node (lf 1941725) (lf 7010528434717234380808) (lf 1941725) (lf 1941725))) (node (node (lf 10268893321) (lf 1117015862219309152) (lf 10268893321) (lf 10268893321)) (node (lf 1144019321196298398) (lf 837769593363054646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 17114587355) (lf 134702523662358) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845))) (node (node (lf 12013854883) (lf 9371927857734559154200) (lf 12013854883) (lf 12013854883)) (node (lf 57729259987013) (lf 1117004865827602496) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 138001058709546) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375445) (lf 8191120063133374562326) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 855785094605422618) (lf 548875)) (node (lf 30239321546787) (lf 14227767336) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 1144040757645852736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315693645) (lf 138001864130628) (lf 7315693645) (lf 7315693645))) (node (node (lf 900803498022609028) (lf 1116976279532273688) (lf 96764003221552) (lf 900803498022609028)) (node (lf 8707709976289488437388) (lf 126455380754476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728707) (lf 8486529217773582450784) (lf 1728707) (lf 1728707)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 918836587893719098) (lf 14161191059) (lf 14161191059)) (node (lf 136351858475160) (lf 136352864600136) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245066955) (lf 1130500272888872972) (lf 122610245066955) (lf 122610245066955)) (node (lf 9408965512754617893054) (lf 7453340364479616499720) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8043618172539877081226) (lf 94568200896536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 891789699013197836) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3309935) (lf 7010555471708161441828) (lf 1597579)) (node (lf 22542605918217) (lf 1144016568389681192) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 954873079279550536) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1130525565012131902) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112709673787525) (lf 139646432772103) (lf 111063023091786) (lf 112709673787525)) (node (lf 11215908654132681342992) (lf 9150503889449974857772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728711) (lf 137999716098084) (lf 1728711) (lf 1728711)) (node (lf 1693419988264583272) (lf 6272586614173472079880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 116558434312324) (lf 125353654517824) (lf 116558434312324) (lf 116558434312324)) (node (lf 9224227824150620029098) (lf 139652204838996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820749) (lf 1130488178797658132) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 8191264170624869285896) (lf 3178761) (lf 3178761))) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342661) (lf 8412616119798322495546) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 138001058660388) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 693635713455046676) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 882806693175001126) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 1026932871938015272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 9372062992111659581512) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 1130534361642156102) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 13691347020) (lf 909835983359918150) (lf 1187975)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040021) (lf 1130494775062216712) (lf 2040021) (lf 2040021)) (node (lf 1711434936395595868) (lf 6272640657369000624136) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12282159251) (lf 954875280517398604) (lf 12282159251) (lf 12282159251)) (node (lf 96111964126363120197550110) (lf 15435907174) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756454942) (lf 1130525562193559572) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162391) (lf 666609716033650700) (lf 3162391) (lf 3162391))) (node (node (lf 10625756967207314849808) (lf 7822320290746845429784) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027736542807803314182) (lf 918844280247222336) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108012517094375590) (lf 1130500274633703462) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342663) (lf 891794097059708948) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 123154362793995) (lf 7305703380186586021930) (lf 1237127)) (node (lf 97318390292645) (lf 1117018059967332392) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978770998051014) (lf 1035940071595622476) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056419) (lf 5682227753418909384712) (lf 2056419) (lf 2056419))) (node (node (lf 5435957257) (lf 16644137080) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 13690830912) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867118911640) (lf 1130525561388253192) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2089087) (lf 765686708812726280) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 126453166194790) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 981884780365217846) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 1103489670912180246) (lf 17114587343) (lf 17114587343)) (node (lf 3326241) (lf 693631313797922828) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 9150593950447406153752) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259986953) (lf 116555346772032) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084331) (lf 1130514568553513002) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490133) (lf 101165136936982) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 8191210137324945391642) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 15435874344) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 7822338331533634011208) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941709) (lf 138002266783818) (lf 1941709) (lf 1941709))) (node (node (lf 352267) (lf 100064886702120) (lf 104465953325118) (lf 352267)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 9371981940512506298464) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 5682272789415183171592) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1026922978950807610) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 123158993305676) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1130512367516958732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 8781505937789120135176) (lf 2105593) (lf 2105593))) (node (node (lf 1812111373) (lf 100065759117336) (lf 1812111373) (lf 1812111373)) (node (lf 55531042054213) (lf 1144014369366818870) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309873) (lf 828744804740546580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 855785095276511268) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 126450682822696) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 8412697192288196706376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452495) (lf 1130512371275055172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918813498284261508) (lf 1026915282369413164) (lf 130854232637544) (lf 918813498284261508)) (node (lf 1466419) (lf 1008900881645305900) (lf 1466419) (lf 1466419)) (node (lf 1826967) (lf 16845283408) (lf 1826967) (lf 1826967)) (node (lf 17249018041) (lf 693629114774667272) (lf 17249018041) (lf 17249018041))) (node (node (lf 84022336846697872777953286) (lf 136348502523968) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227823600260169882) (lf 14630600794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853205) (lf 1103475377126588436) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 1071931485487693832) (lf 3293449) (lf 3293449))) (node (node (lf 14966579355) (lf 9371765728147973521432) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 8412670162993851039802) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1103490771363348516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 828753600833699860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 999900283486847014) (lf 10000375941)) (node (lf 94569476931722) (lf 1026937269984591912) (lf 94569476931722) (lf 94569476931722)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 138002266128458) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 14630871130) (lf 122052770775120) (lf 1695883)) (node (lf 11437512784544503578646) (lf 12214681654) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843353) (lf 134702523547656) (lf 1843353) (lf 1843353)) (node (lf 2056381) (lf 7231871349203642138632) (lf 2056381) (lf 2056381))) (node (node (lf 1677910037) (lf 112159515033676) (lf 1677910037) (lf 1677910037)) (node (lf 105015911309471) (lf 17046683754) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101321435) (lf 1130488178931875862) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 6124994649384040972300) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 9150485864056349065240) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 1026930672914726976) (lf 13893181639) (lf 13893181639)) (node (lf 57731273498697) (lf 1130512369261789222) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457357) (lf 1071938082557460500) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40134926082057) (lf 774702708119928856) (lf 882798990822244394) (lf 40134926082057)) (node (lf 95119232770189) (lf 1144040757645852712) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553310987325458780586000) (lf 1008922871877861460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 100064618348598) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 15301640256) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909905947) (lf 666609718516678668) (lf 52232909905947) (lf 52232909905947)) (node (lf 69826438225983) (lf 7305703361494888349704) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6107160603) (lf 139647305891946) (lf 6107160603) (lf 6107160603)) (node (lf 5570650179) (lf 1116992771199598646) (lf 5570650179) (lf 5570650179)) (node (lf 6510338129) (lf 1130514567211335702) (lf 6510338129) (lf 6510338129)) (node (lf 3162407) (lf 828753600296828940) (lf 3162407) (lf 3162407))) (node (node (lf 55528357404677) (lf 9371981900930087698456) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874249) (lf 1144034160575987776) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076801067) (lf 134701583761450) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 7453367393773962166294) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 828753601907441700) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 837769590141796392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300426) (lf 8486421118188385828936) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906480301) (lf 138003608961118) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 109960491499560) (lf 909834889216999492) (lf 1400971)) (node (lf 4228243495) (lf 1008900880973955116) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509764628) (lf 9150621013826612281444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130743) (lf 7010438362724686807048) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 1144016569262653498) (lf 5704458261) (lf 5704458261)) (node (lf 11585104749883086422042) (lf 136353133035596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 137998105182220) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 882780300735184904) (lf 3227907) (lf 3227907))) (node (node (lf 253979) (lf 112160387203096) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904068) (lf 1026922976333267002) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304034852) (lf 1130525562596212762) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408183) (lf 6051225691885624573972) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 90166933454884) (lf 2483101701)) (node (lf 57727649128457) (lf 918844280247222312) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 8486511190180933402696) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753462198448) (lf 134703328591940) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 385041) (lf 12483387450) (lf 891820483728162884) (lf 385041)) (node (lf 12550856883) (lf 9371972904725949218860) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 1130484879457419272) (lf 14967005383) (lf 14967005383)) (node (lf 1007723) (lf 828752500516749320) (lf 1007723) (lf 1007723))) (node (node (lf 87421443301523) (lf 139647305891904) (lf 87421443301523) (lf 87421443301523)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832804045) (lf 1130507970007253012) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 6124985642184786214924) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 9371783742546483036184) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7822338331541218279556) (lf 9371927876426256826426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 134701180911652) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522881) (lf 999900282278887444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 882796793409601574) (lf 13221666949)) (node (lf 1417261) (lf 1035947767908483112) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 8265123241897275113548) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 16845176912) (lf 2056437) (lf 2056437))) (node (node (lf 927828394321723526) (lf 15033524320) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957927) (lf 109963645616186) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101239497) (lf 1103489669972656136) (lf 15101239497) (lf 15101239497)) (node (lf 2105533) (lf 8191102041038283653128) (lf 2105533) (lf 2105533))) (node (node (lf 84122774184073) (lf 1008926172627337306) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015844192414) (lf 8043618185729653817398) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101321375) (lf 1130494776001740822) (lf 15101321375) (lf 15101321375)) (node (lf 3277083) (lf 675616916899020812) (lf 3277083) (lf 3277083))) (node (node (lf 11476967587) (lf 918817893981454360) (lf 11476967587) (lf 11476967587)) (node (lf 15503843527) (lf 1144024264971190336) (lf 15503843527) (lf 15503843527)) (node (lf 57731273269289) (lf 137999850209318) (lf 57731273269289) (lf 57731273269289)) (node (lf 3244369) (lf 6493992586751244533782) (lf 3244369) (lf 3244369)))) (node (node (node (lf 79791760605869319544422404) (lf 837753102903230488) (lf 891806191687614506) (lf 79791760605869319544422404)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632368042000) (lf 9371972926716181774420) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 991349) (lf 8190984947447971807240) (lf 991349) (lf 991349))) (node (node (lf 1204243) (lf 981884783653765174) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 17046683712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 1103464381473275916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544365527102) (lf 891813890416492552) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815008776339) (lf 83567179005976) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 8412616117599299239990) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668572) (lf 1130525562327777302) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309863) (lf 7305703363693911605260) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565637) (lf 918828887084204072) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1117015860944044096) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261609002) (lf 1130512369932877872) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3162463) (lf 891795194960723990) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3342687) (lf 6493992588950267789338) (lf 548869)) (node (lf 1026915284114751620) (lf 524328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1144039658134208576) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742821) (lf 134702926594110) (lf 7315742821) (lf 7315742821))) (node (node (lf 900799099506311300) (lf 1008889888475185176) (lf 7453376415266868084784) (lf 900799099506311300)) (node (lf 8707655931444491223180) (lf 119858310889516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 9371981937213971415130) (lf 14295916739) (lf 14295916739)) (node (lf 2007253) (lf 828743704423596040) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 102258876825611) (lf 10134659219) (lf 10134659219)) (node (lf 16644513974) (lf 125357748158536) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 1130493675819008012) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445881521099734106334) (lf 1071957875511640072) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 981871590588432522) (lf 1026904284635398168) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 8486457137089800208438) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 101164465848332) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3539307) (lf 8781397866791225835556) (lf 1597575)) (node (lf 126456052375686) (lf 1116992771199516712) (lf 126456052375686) (lf 126456052375686)) (node (lf 59928820162635) (lf 8265096218100487585864) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291503) (lf 1130512370872401982) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5167751181) (lf 126453166161960) (lf 108863999836230) (lf 5167751181)) (node (lf 35737416605737) (lf 8412634126500250615852) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295802005) (lf 1144050653250650218) (lf 14295802005) (lf 14295802005)) (node (lf 16577781943) (lf 8191029983444245594120) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558434312338) (lf 119856096297024) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015911276699) (lf 126458065109076) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321749) (lf 1103512759985618956) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 891787499989942280) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 126454038577176) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 7822320309438543102010) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1130496975964553252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 7305604288900155785236) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 7305703377987562766374) (lf 2483200005)) (node (lf 58827831861283) (lf 1117002666804314152) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 9150620998433449492552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007735) (lf 1130525565549002822) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 13422362635) (lf 999906876395864132) (lf 647215)) (node (lf 837769598262853778) (lf 12214337590) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568218308758) (lf 1103472077786349576) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056379) (lf 8191093033839028895752) (lf 2056379) (lf 2056379))) (node (node (lf 12282175639) (lf 1035937874786959432) (lf 12282175639) (lf 12282175639)) (node (lf 69823350956063) (lf 15301689444) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 134700107169812) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260687) (lf 7231790286609372577804) (lf 3260687) (lf 3260687))) (node (node (lf 794641) (lf 83569997774872) (lf 794641) (lf 794641)) (node (lf 1630279) (lf 1116994970223198266) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846534) (lf 137999715991588) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227975) (lf 882786896194338836) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3539327) (lf 91266445082662) (lf 319495)) (node (lf 26941055082509) (lf 1117015860944044072) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 138004682096744) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 868363) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 12483117114) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950537) (lf 134699301863432) (lf 16711950537) (lf 16711950537)) (node (lf 1941693) (lf 7231889363602151653384) (lf 1941693) (lf 1941693))) (node (node (lf 12416393367) (lf 1035953267949748324) (lf 12416393367) (lf 12416393367)) (node (lf 4362592305) (lf 9150422830154240180278) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 138001058545686) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785))) (node (node (lf 15235080355) (lf 8412724187497681911832) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 981901273039798336) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 1130507971483648042) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 855785094336987158) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 909828290133966874) (lf 286739)) (node (lf 56628003282983) (lf 14630469672) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385855918090) (lf 136347495776320) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315693613) (lf 134703463465030) (lf 7315693613) (lf 7315693613))) (node (node (lf 1138699) (lf 1143997877296545816) (lf 882809992917844030) (lf 1138699)) (node (lf 3288719403) (lf 11543593004) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 9371972933313251541088) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 7453151213295266594824) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 981886982677020730) (lf 10403111059) (lf 10403111059)) (node (lf 16644513944) (lf 139651399532616) (lf 16644513944) (lf 16644513944)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067257) (lf 855758701360300040) (lf 17249067257) (lf 17249067257))) (node (node (lf 221205) (lf 774702703086764056) (lf 221205) (lf 221205)) (node (lf 55531042021443) (lf 1026920777712959542) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 134702523695130) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 76972793921548) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3342703) (lf 7305703376888051138596) (lf 1335443)) (node (lf 57727112241189) (lf 109955995140136) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 9150539933640156676168) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114718439) (lf 138001460822078) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 139646432772107) (lf 111063023288394) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 9371864818334892130348) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728663) (lf 138001460928574) (lf 1728663) (lf 1728663)) (node (lf 1693419988264583272) (lf 7010456377123196321800) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1237015) (lf 126452897726528) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761941) (lf 1103472078591655956) (lf 761941) (lf 761941)) (node (lf 3211529) (lf 909801898499457032) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 6863008534118911098904) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 9371846811632964010042) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 1130507971080994852) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244351) (lf 6493992585651732906004) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 891813892429758502) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1035940071326973992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 8043735291414593568844) (lf 5436465223) (lf 5436465223)) (node (lf 1007715) (lf 134703731048522) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 14228185172) (lf 8781560015069509140550) (lf 1302673)) (node (lf 65425170161703) (lf 123157516910646) (lf 65425170161703) (lf 65425170161703)) (node (lf 1745049) (lf 1103475376321282056) (lf 1745049) (lf 1745049)) (node (lf 2105595) (lf 6494001586253917896712) (lf 2105595) (lf 2105595))) (node (node (lf 12282224791) (lf 981896878281670732) (lf 12282224791) (lf 12282224791)) (node (lf 96114251527134608856825886) (lf 136354877866086) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424664121374) (lf 134700107366420) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211543) (lf 8191020978444014092300) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 8265042148516679974936) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 954873077803057216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720617126) (lf 134702523793446) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195211) (lf 909808493958610964) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 83571943735320) (lf 7453277332776530870314) (lf 1368199)) (node (lf 103915728511147) (lf 1144039658134208552) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750412361) (lf 1144026463994724428) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403))) (node (node (lf 401425) (lf 17046683655) (lf 401425) (lf 401425)) (node (lf 105015642742935) (lf 14227767360) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 134699302060040) (lf 1794139) (lf 1794139)) (node (lf 69826975227999) (lf 8191120055436793167880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416393353) (lf 1117019160754192486) (lf 12416393353) (lf 12416393353)) (node (lf 5033730115) (lf 1026920777310011446) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 1130511268676403222) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 6493992581253686394892) (lf 3178789) (lf 3178789))) (node (node (lf 1351717) (lf 9371954879332323426328) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 1144030862041055296) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930565173323) (lf 138000118448170) (lf 59930565173323) (lf 59930565173323)) (node (lf 3539285) (lf 1071957876451164182) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 891797393983979546) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 868392) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8043699260418551283784) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941677) (lf 16443179088) (lf 1941677) (lf 1941677))) (node (node (lf 614411) (lf 102263909990440) (lf 104465953521726) (lf 614411)) (node (lf 3154468903) (lf 819749697295401004) (lf 3154468903) (lf 3154468903)) (node (lf 12544308438262509879364) (lf 1117015860944126048) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114800375) (lf 6124994647185017716744) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 1035930178205564986) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909034) (lf 125358016593996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 1103492968776024076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105569) (lf 7305793433487435923464) (lf 2105569) (lf 2105569))) (node (node (lf 172045) (lf 102264782405656) (lf 172045) (lf 172045)) (node (lf 55531042086981) (lf 9372062982216054931510) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280644) (lf 1130512368456482842) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326257) (lf 7305586274501646270484) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3424627) (lf 101166076461092) (lf 1089541)) (node (lf 26940786647049) (lf 7114063912) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 9150566955237920948296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139654017630414) (lf 134703328395332) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7527046280383705464964) (lf 1035922481624170540) (lf 7305793463174249873470) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 9371954890327439704108) (lf 3959873587) (lf 3959873587)) (node (lf 2023623) (lf 1103458883646619656) (lf 2023623) (lf 2023623)) (node (lf 1153058410315284664) (lf 693629116385280008) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10256524826167014998022) (lf 136348770959424) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12685107373) (lf 136354072559706) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 1130496974890811412) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 5534689831825006821388) (lf 3326217) (lf 3326217))) (node (node (lf 12819095703) (lf 837753097870065688) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 8265123232001670463546) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 1130512369127571492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375425) (lf 855785094202769428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3473789) (lf 101166210678822) (lf 11074117765)) (node (lf 102266125508746) (lf 1035944469373550632) (lf 102266125508746) (lf 102266125508746)) (node (lf 6375989323) (lf 954875278302806092) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (node (lf 11437512780695877238806) (lf 136351656640566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040009) (lf 138001058430984) (lf 2040009) (lf 2040009)) (node (lf 2105589) (lf 7305658325498614562824) (lf 2105589) (lf 2105589))) (node (node (lf 13745439023113) (lf 1117004867103031372) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551866551) (lf 139654620758136) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862875) (lf 1103472078725873686) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7231799293808627335180) (lf 3326231) (lf 3326231))) (node (node (lf 3422904355) (lf 9371846792941266337816) (lf 3422904355) (lf 3422904355)) (node (lf 127007486189767) (lf 1035937872303685696) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 1130514568285077542) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490125) (lf 828747003898052630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79790579942186610048679940) (lf 10200743943) (lf 8191237167718802685994) (lf 79790579942186610048679940)) (node (lf 103915460059277) (lf 139646433312808) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396576851988690042896) (lf 9150593983432754987092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 7305541231908302716936) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 100059853537291) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 15435874368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 1103463281961631756) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529118) (lf 792708308187611144) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6107127827) (lf 1144050654123114616) (lf 6107127827) (lf 6107127827)) (node (lf 6644392003) (lf 7527172402059630149686) (lf 6644392003) (lf 6644392003)) (node (lf 6510321745) (lf 134700241387542) (lf 6510321745) (lf 6510321745)) (node (lf 3211559) (lf 7305658327697637818380) (lf 3211559) (lf 3211559))) (node (node (lf 10773096719422698307588) (lf 1143997876692402200) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512069) (lf 1026943867054456896) (lf 13490512069) (lf 13490512069)) (node (lf 61030076604459) (lf 138000118644778) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 882787995705966614) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3391851) (lf 7305658340891777351716) (lf 1597573)) (node (lf 127005875298467) (lf 100059853537320) (lf 127005875298467) (lf 127005875298467)) (node (lf 981896882577490058) (lf 918844282260521032) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 16443179112) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 112159514787880) (lf 107764488208452) (lf 1663115)) (node (lf 7449468967) (lf 7527172396562072010796) (lf 7449468967) (lf 7449468967)) (node (lf 14295916741) (lf 9371981942711529554020) (lf 14295916741) (lf 14295916741)) (node (lf 17114783975) (lf 7231799291609604079624) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 109960223064128) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 139651667968076) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321755) (lf 1103503963892465676) (lf 6510321755) (lf 6510321755)) (node (lf 3252619) (lf 8781532959386884407304) (lf 3252619) (lf 3252619))) (node (node (lf 253975) (lf 116558433779736) (lf 253975) (lf 253975)) (node (lf 112713432342723) (lf 1035930175722225722) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 137999044902938) (lf 125909316706469) (lf 125909316706469)) (node (lf 3424567) (lf 6125012668180596998164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 999889284209819684) (lf 4630585349)) (node (lf 1400875) (lf 954873077803057192) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 9371954905720602493000) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15973843120) (lf 1130534361507938372) (lf 15973843120) (lf 15973843120))) (node (node (lf 647185) (lf 1105984) (lf 8191246189211708604484) (lf 647185)) (node (lf 12282388643) (lf 1035922479409578028) (lf 12282388643) (lf 12282388643)) (node (lf 14967005335) (lf 1103464381204840456) (lf 14967005335) (lf 14967005335)) (node (lf 1007707) (lf 7010501413119470108680) (lf 1007707) (lf 1007707))) (node (node (lf 100615582834835) (lf 918844284475113544) (lf 100615582834835) (lf 100615582834835)) (node (lf 35738356244527) (lf 15033253984) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008927827197329612) (lf 1103489670777962516) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326221) (lf 6272559594774731063308) (lf 3326221) (lf 3326221))) (node (node (lf 794655) (lf 900803493190172696) (lf 794655) (lf 794655)) (node (lf 8412634141899923931268) (lf 1008908578226700346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 137999715794980) (lf 135805726941383) (lf 135805726941383)) (node (lf 3547567) (lf 101165002719252) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 7453376409769309945894) (lf 13221798021)) (node (lf 26941055131685) (lf 119853881704488) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 981896876067078220) (lf 7449862223) (lf 7449862223)) (node (lf 2007267) (lf 138004682096720) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 15301640203) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 119859250413626) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950549) (lf 1130511267736879112) (lf 16711950549) (lf 16711950549)) (node (lf 2007277) (lf 747672311913824264) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462613) (lf 1117012563684425818) (lf 101715094462613) (lf 101715094462613)) (node (lf 139650796044470) (lf 8264979114614571089974) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862863) (lf 1103475377260806166) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 6051225687487578062860) (lf 3326235) (lf 3326235))) (node (node (lf 12013838499) (lf 9150503878454858579992) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 1008918473160097856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 1130534359494672422) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260753) (lf 828753600967917590) (lf 3260753) (lf 3260753)))) (node (node (node (lf 79791760605869320014209030) (lf 83571943931928) (lf 855785096081817648) (lf 79791760605869320014209030)) (node (lf 103915460010125) (lf 11543248940) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1035944469642133588) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 630578721601978376) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 1035927979182309430) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 112163608428616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1130485979237498892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358887647) (lf 909828288926007304) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120407194820755) (lf 900803493189976088) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 9371846809433940754486) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 134700241584150) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 855785093665898508) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 1008900880973791272) (lf 94569074278532) (lf 94569074278532)) (node (lf 110514207752328) (lf 1144037459110920256) (lf 110514207752328) (lf 110514207752328)) (node (lf 109412288176133265261412394) (lf 1130514568956166192) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3211615) (lf 891795196571336726) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p41946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e3618b548f471b0c363835f15aa2d5435c82b706321e9c421879f142e1e8c89882331c5d278e36286c313ee278c2a284d313d549ae8ef8784a4d30a8c933c61f0c7949964218840a4c71d2406452619b2608246b5525f8cfa1a2c92ec6b10902148441f84990fcf214c3f34c11884238a25d0c25b1bcd1ede36387b724ba43fa5cac6c70f6e2e825b9cd891b2619c433286c71aaa0c041668b650f6f1b0c3db833d069230423dbc6c3172a0d045b947a3a49a0da43db87a2a4bb0d0c5b2525b9c521164718525981361b1c12b52578ba643b2104c1b10411495604d92538d8a1b1c927525181361b14363803b1a7a493e084818aa49b0adc1a4831890bb217c42e914aa497362c2fb8d98a1eb43d46625249851e0a446e5524788d615c290dc45b08ae486a922c5c3098d490e07a91cca33704248cd524183b607fa8bbc0cf01a645da91fd23f19f6063c681523f832e0644696523d854648ee36792398da2191291bc06d036e0b8c0a85235833e06746aa5233833606740cf8d8b04123582918c135020203fc696522f849648b606491a70f051e064258780a42b0a8c90a522b81ea020a914c6c51bda31646f5522790761de2912c1630105488e41d8730a4431b146728c5919c5484e03382312425487e0328136a43b1b1422c845d2437375c62c8dd4a3af01948eb521990be1e8a90bc6c518b239123c8c7830f220aaa90ac6d10d9e18f2909c03b00ed48466eb85b51c811cee426873aa41f45ec155520d8d8a36246cc85b518b2365a877c6590d9a43bc41946fb8e561bea905c67d0e56452a904ce45098a39623bbc777240f21343c151dba3b61de2902c06723e9480e3a0884b0e71480602c80b6a39b02648e6472588b2117472047238f9a0324392874a8e331dd43be87190e461cb43e591d4a3ff1d14064471f81921d043a287190e3e1cb43e391d5a3aa01ea8fec0c907961d148fdc83b0f8d47e603380691ba947de0e7825aa3eb075410b51f38b6a47c61b883d0a3df00bc12d51ed8d8a116422e8dff18b237f2104c09b041147ae62c8e46a3d3020c0278d36a3cf365c62c8d98a3cb01dc00181348f2321343c851e3809e020a8f0cd0b0322362a8eed1dd019147668ec80c8a3bf20ec3a851dd8ea2476e41d8744a3b31d1c8898134a3af03243a2871f0ea204ea3cac7230f29475600383caa3a7024c04a8d8aa3a3188454651cf90961d328e6c04d0165472e2fb84f714bd467e032919ea393019401e80e902b2471e03b9179819245e439651c580de0b84110475d90561d726d9cdb319920f9c6db51c38d8e078c12d51c18d8e1b0c170835ea32346443ba51bf834a04d28dec7190e9a04da8ddc84b0ee946e60358082a36f21343ac51b58d8e1b0c8b351b3851a46c60ee825aa35f212c3e151ad889e01a40d491ab81921d1438f87c7079146a60648759234f21343a151a58d8e468e3618360a34345e43b34d519aa2064404c8d28a2e319c4332806d00de0bf48b8519f8202467606487450e3e1d4409b519b8366455a8ccc0570165465e3a9882b0ef5465609a807723271d348c8c84b0e59442e04f910aa31f1c8c3be518d98b2131a8c5c04d01054626430881f90a6207a8bfc77d01921c8c3a442098d8e1b148bf42018402007410451878d8e1b0c171835ea30b1b1c3629183813606228c0c1d5042945fe087818ca2fb0aa48bdc0c90f1e45e642587409aa3063c0c88d511a5245de02a80b2a2eb1b1422d845722e7393462c8e56a2e31b1c36180d706c945be8b58dc8a2db01bc8b5c1db044102260358088a2d3129c0945167819e0d828b2c68b0df2458e87086aca2c31b44367863aa2bf007c8aec03303fd456e34891598df21cae42e872b109f213c36651578d8e1b1404d818ca1c71a2c87151558d8e1b0c1af51538d8e1b0c31b80db06c11e86388862f0e111ca639487a0a2a307940f38678a29f051c17e514d8d1a1764356514b8d164512393c8410e4e1eec1b45149a21a00d23dbc72b0f6d451e34986fa8f37217c3cd51458d761bea8a1c67d0d61450630a86ea906f20dc32c47e990861fa289fc7e50fe3217c3f8513d8fe2217c41e513b8cf244e601780310b2144de0f58254a26b14f430c83b3087d202e2bc88411086202a899c70f0d6d44c6349834305a544be00d8031077944b60ef81dd223544ae88d9129813a077412a427383ba09cc1295127898a12f408c512580d603e404151238216048a87bc38121ed316604f846107021082629ca4b18b217846295121824600bc102511f855644763ba884b0f1d0cce36383370665446e36383328f57212c3d5511980e21a941ef5117826e44563e4911390561d4a888c0d501b200d2887c6cd1022210c42a510d83be078433c510b88c61082884c63b220f11ac06e51058a761112881c44d08f11ff642587fca20314ec22450ff8d861b1c5e450fd80d603e404350fb8f8643e642587d8a1ef027c2308418a1eb339427b8cec8f731b341b4885110a61ee2879c5230d7e101430490f189f61b343f890ef90be213a876c67d0d5e1664875c83f101f214c40750e98a761baa873c6bf0a46101428050d78b86435a872c51f09f9438e35786f921c320f486fc85f10b9437633986690442173286dc67d0d1e1ac2244c487091200d286cc6c1056e0cf418b50d783c608a2356c67d0d59) (ReplayFast.packedGroup 6 0x4a249598da6a57345bc94482c923aa06cc0cd80db01ae034c3628221006610847148ded012a0a648e4823b1ca945be94482c923aa05cc35881b30336025c8b785f71bce0a8495992b79b4e472495ac23b1bed4ace06b916aa2df0b2406b806325664ad495b85ad23e245bc2e1916b1b6d45be16480d722dd4ade06d80d70d8608a431b81db1b914ad604b928923aa06cc0cd80db0d864adc31b80972512018c2d691f10b86389c95a8deaa56f38c46fc92b585324722959c0d700c6088411381db0b5a47c49538dc90476399a953c5c31b6e08ec72551f787ce0f2a8eac209036a35f494e81b31ad623dc6ae92891ac20a64074819b00c602540648749100a20b43a2883b0f8e1d04425872d02e61ac406d80d701a61b148fb91d51b0617dc6ba8421006649d4950c5ad0445475606d80630d8618dc2e185ad1ae236041f691d4a3ef08240da8d7d253a06cc6b588f71aba4a246b0829901d2066c031809501921d24402882d0e82212c3ec80d723ee35640ed82230b5a49d46c185c31b0235c46bc83ed253f15d423d52758dea18b28fbc20923ed49462108031031547de11d8d8091ef082406986c50d8e494447b929f254233fa483c0d30d8e460410a91f71ac123de10481b324a235ac14e80e9120e19c4332820b0602018c6b1823106ce23dc953525181d249d448381730d6206d40cd80db00c64944118822d256636a2928c9070336494414e8159232b018c39a88050efa08540078005232949d648381b50336034c03186c7256a494414e80e924ea056439a88050efa460410a91e5a3ee37ca39ac0630e6a1d548f25275a56a494414e89070336036c03186c324ea20ac3a3877b042a086c00585ad019218dc957c45f22e949d648392aea3b7476c10d5251920e06cc0cd806324a203a40ac927500ed4ad6116823501d2241c0b986b1036a066c06d806325564ace94a882b255d4ac636286c30d8e2e2c1a08b5ca55f1d4c0cd92ad80c6056409c52ab9b8e4aa612c8df6a53720ac3d84b738336034c03186c50d8e05645b98134920f06cc48382cd25364a8e11a8e2ea34303248d081cc920f06cc10480630d861b1c6b580e9053a4a8c94b823106ce4a9c483834912754a9e10481b31ad60d9c0da8d7d253a066c952c0c90e82212c3c782aea547082494f8cff01a61b1436392a18316082408481971a554a7e10481b51afa4a740d98d6b053a03a40cd8063253e03243a0884b0e5a4954695803b02b601dc11691991ab14a7e04a80911ac24a4467f529d8d8a115c22d8d7518b235c294dc1b300c60b3492880e902b201dc396884b0e9a494a3ddc7bb04b5494e0d981590336018c92992999a7a03fc09b525381a6494a94bcdfb059a358a94ac29703aa025436187470ef6032410e85ad0c4618dc8ba8e64a34f005406491a70e351e2640287889b531b1c6d48de1236302748d8425983ba0962949c7b50f994a4604c86c704e2095a901d20301914a3e02b8275251b07740ff528b8e86032287cc0c908f643e43a05289813a470a943c0f705650966363809d04da0962942c1db23894a0e0c88d08a503064467f527fa4461cf293ec101026949ce1898248a48b1b0c4f1c6c7108306cc1b047bb805e062a3d3c09504911ac650b87a30f4e26ec939807313c6491493e868b0cfa1ac442088430f762be41b486c706822b9a93ec23d046237741708e2f06ce2be2898c67d2261062604d86c50d8e0acc0678188a4bb026c36286c724b949ee1a08368a4e726ec3d1807313c649141818b52a48b0824338866502e2466c17d4d2da48a18da5b9c0fd03151e9642987a493c726ec4d4820902b6056492a8d2a937748ec5b98d2d137601ac02780f902d6020a4ddccc5142e26ec93987a305ca36424ddc9e3137605646aa52798fc649de3da873e93c7278c03187a305921b0c363836124de03a40cd81b71aaa056403c92758e5a212c3a6813893c72dcc6968a170d861b1c03a89bb06c206ec6ce8d9102da278c18749bb96e634b43d186710cca364c4dd816d02c20bea4ddc6c30d8e26ea937c039007a340c918d1991b0d2dce6c887a316e6068491a82e31b252dce93a8d8d023636443d1926f247e46646c380f70132054c16492791b262dcc1728d5523860acc03292311b16474c12e87530532074c415927696e749bc6c88a171b122dcc1168163198949e693a8d8d023636443d1926f247e46646c380f702a60b2417082e31b123554159806703a248c412e82710ea6362c8e9882b052e49de3c3824aa4eb046c91f80ef0f4649bc6c881530592285c0b3816f1aaa48d46628065246208dc118874d1b0e3624425805705c2076c3c78d9303fe0a4c1b3825d0559466604c80f704f64662937cd9124de361c08d9275198a01ac028922b247d49d63d186c30d8e2b9c5aa8af913520d040ab8d9305c63552939cd8924e308d46cf49bb93ee26ec1a089c6a4df1e8c50b86c30d8e2b9c5aa8af91b220d046c982e11b1208bc6cf46af8d5e49b6366883f10a6214292ec01b0315478e4158746a1ff033c06b91e28f471e8c3db8b94977f19f492e47a38f4645549308d930d8a1b1c48c8e0924da34f40c486c50d8e2eec87f81b51c5a15140aa8bbf09aa26ea936c6c50d8e2eec87f810922ae06d47168545177e05b4269830aa2631a2c35747a38f462be23f9c8530fe5)) (q (ReplayFast.packedGroup 6 0x24c0dd8d6b053a03a433886650602066c06d80630d8a1b0c3ba82170b5a188c31b8d631b0616d46b88c591aea11640648743109a1e0c90e8d61062617dc12746238f5e08a46aa809301d235ac0cd8063172a44746c1862323d91ebe06986c7039e075412d8d608eeb018c15281b9037635ac1148d551aba03a4483829d0eea212c3c787af055e4a5a3d7c1b9054a03a41148d55012635740dd8d6b053a066c031877d100a1d24064877910761ebc3c280db0d8a19b433286c3243a35840ea8313069e093c3128d830c6e17346bc8c59089a35d290ec229037235549489280920f024c14e819b01b6034c36286c7120e1df43bc880510761d243d780c9069a0c4c6b0825b006610846ba844d1af136b66f282591b5947b614f806301d64a9288ec29101b61b0c31b85ad042e4474157517d87be0f8403d483590a620d432c4d338efa20143aa813a97371b0c3638a29143b0d0450e4b6d846a398a3c3c1d506261d9e12e82488e9b1b1436186c725620cf41a18bbc85531b1436186c716da2fd41a48b9a854b0aa469982a505521e1c0dd8ddb045236240ac80e90336018c93e874d10961d9c0e685751bb145e602d816d0245455608081368f0f1e1c699c2c922a92dce031822d007a01da154c2a916e61e1a154cb7304520a940ac80e90336018c6c48dd324fa45e43a88d09031e20ec69987af22ee0aa46e582991b4b0c4c1a64b7384520a940ac80e916e636246e991791a12063c6999177055208a46c48dd31b960c4c3638ada85530974031929104ea37346d28293046e00f4154807724461e4a8bcc229032236225b9c229059a364c04980e9025e066c06780d300c6369c71591bd006e00e401e803f1a2236bc71280b3016a466412e8439252e38a41188291089a45f2152c15901d204bc114819b019e034c03186c30d8e0a94164835f16e60b346c980931b4e38ac8de8037007200f401f8d111b5e389405a919908724a5c7148231052211348bc807ea37b08a46c9810102b203a40cd806300f246f43964ba181a61b1c0e781d51741369e0978229037a38ac1f58d0d8962389a5b9c6c70d860a94164835f02b2374c19e83431ba226f41148d89031e05b469942a582b203a409782290336018c3c38d89012649f43a68753109620ac396874716e603241528da5007a01dc11d8ddc854b03a406780d300c60a9403b8037007234248cc80b31b9a09d492442a5845236241528dcd23324a0a5b9c0db0d8a19c433686650d8648746d98ddf1bb618dc0dd83011ba64ac43db84071bae31642e6478782b203a4114819b231a1e1c6c68b731b0e09646c5829724e246525b9c15901d208a40cd80db00c61b0c11681d1232a1cd414f88051b421df48f64787833646345b9815901d2018c049927d0e9a1d4c425882b0e5a1d1c3bd87871a1a369c01c822d00ed46360ac80e904620a448ca478780c605640cd927d0ea620ac3bd874d10961cb407480db0d861e1c8c6919500ee0a7c002803d1a5a47b610c91d58b5a18da8c6c22d046a4aaa702c1911a1534b66fc82591b911e1e0318159033649f43a9882b0f0e1dec3a3809301d2036c06786c303aa0a5c064821d0b5a0acc31b825d0496092494a8623062606ec7184b7382b203a40cd806316e6024c93e874d0ea6212c415872d0e8e1dec6968231045a08d46d391991b8d369e0cd80db0d8636a40ea8297019208748f685ad0c6e3812696c15901d2066c06d80630d86465403b8291052e0a7c002803d1b52086494885ad0c6e37e25b9c15901d208a40cd8b73232a0a4414b8d8d2522362a5b9c229046208b447bd2311b1908a606986c50d8e06d447b822924a6376a114c1b50412036c361928916e634b4114845f08a2116c8ba86370b863912696c6c50cca19bc04a8097231a37b2114d289036a06cc104819b00c608a46f380e91a5a369c0644d2da512036c33286c30cde0a846968df89b4f47540ac8da6845347540ac80e9045247540d9819b01b6035c06980630d8a1b1c0c5802f006203f421081350ea620ac3a387c901920a6414d82231c5238c42d685c323e2389a928c299051e37ea6d3c22923aa066c031874510761d4409c4b73a51208a48ea81b50366066c0318e2d1be603a404a82991b4e03243a2883b0ea22dca6d3c1b501b6034c36286c7257e49447294229a3aa23dc0da81b30336036c06b80d300c61b141648da71bb638b494480e902b237cc04a82992566370c01e92b5239201dc396884b0f864afc7298c590842391c019836b06f608a471d85ad07ce0f3295fc0db0d86115422c8e471cca4aee2e18636a56b369c0da82c911ee376c9598dc30476398a6d3c8f701a61b143638da724a7494c3dd8dcaa4a723dc9298db323aa05640d98dd301d2066c0318095053203243a0884b0e5a377403c83f51bb1494e01d92551a65486e031803f07e601e26d9c6c52435369e06d80d30d8a1b0c3638da708ae117c22d91750c6e170c9288e409b4f47546d987c910561d4c9298da7007a36cc3e1884b0e5a4a248ea8063257603a40ac92b500ed4af61508df8a57736cc3e3883b0e8a066c03192ba9b4f36cc3e3883b0e8a0b240d9819b00c64acc6d38daf2577025414c92b981d203228b7c367055d36ce16480d722de4ae48b580db01a6018c03986c51b7631642108db706d60dec6d983c89b4f) (q (ReplayFast.packedGroup 6 0x66c3db8e2f1cba06dc1f58d6f1b011ede1f680db0d8618dc2d6819b00c630442a081bb0f6e05640808d95222e0f2a6cac007237930460c98c111c5a470470e4c1187da036c36186370b5a066c0318c11036e36546b7c1011add304606d80d30d8a38ac2ba847b0fba20ec3e383cb06d60dc46084d95832608a40de91c11acd363691187dc9adf018c0ac8137222a0f3a6b1c6c3257532be14c83130022004c0bd8409049d1c7e031871e99571c8c1e74b6d98b2394a52dc15924f91c963928e4d08aa395a3dbce2d037235aa311c741019117d692882931bcd064e0c980e90452362404985f50336018c3118ddb1b6603243a0884b0fb237746ec82a58aea0fd423d41938bea036c36181930c6e16b4311822900c60a946ce809301d2296c3db80db0d8618dc362866d0cca173472c8c59089a394a52dc2a50c462db23dbc19b01921d1441d877901a61b1c1bb91f523c90a962fa80db0d86064c31b85ad0452066c06980630d8a1b1c3db82a501d2296c5ca825b0066073c2108377012e36625cad1d31b1607541bb4a5b8d8a115c22d91e6854b024c3db82a50bea036c36181930c6e16b40cd80d300c61b1433686650d8e03a42e683c718b2296c0e7800f000a075412d922908ae13dc06487410e861d143a3884b109a20ec415872d0eb21de4401807702f6086c1a481c30a9d296e1bb84511277115c72847b7854a064c3118229046208b411a8d9f0f6e380a483c3eb08f51ede06d86c30c6e1b4c362866d0cca1b3c36385cd1b8e15f472e8c5904b215d472a8df709ee0dd61898bb6854b17d406d86c3032618dc2d68375036e188c152819b00c649845d08e2d012603a437792a306ed1bbe362845708b638a462c8e268beb0dd40db82a50bea0a74148829724c2379c3778dfa8beb0dd40db82291b12374c14c82931b963734948928283270dd40db819309e313c414f82a11ba513c66ef829d1c61064e0748375036e188c114819b01a6018c36381931bbe36847188e6522ea024c064874110961cb43b784f11bf2096c12b81cf03ba09746e4822d007a0ddc03d81f90baa399a278c2291b42024c0cd806322ea03243a1884d0f06033c18981d5049209746a8419381d20dd40db862304521b140c98ddb1c5a36742788df3062617d422c845d0f5f47ac72945f589e237cc0ea82291b3a024c0cd80db01a6018c36280c90e861d14426883b0f061f1c12785f71ca631642108e4706d60dec2da91f71c7513c61148d9d0126066c06d80d701a6018c36286c704b600cc0e781dd0842370c729822d007a11641bb80c90b5a16d43a08e4710961eba0c9c0e906ea06dc0cd80630d8a1b0c22f85f503261edc04980c90e8a20ec3e384f1120e374c6eb8dcd0dea24ea483ca5b120e08c41168da894b706dc06986c50d861b1c0e781d11742096c6d486f51bda24ee1b384f717e9241e22f819b00c6024c064874510761de43a0884b0f1e06dc10a82c9120e034c3638de71bf6095c12e82aa920f1bd449d8367120e1d3249dc09308be1b143618bf523da241e27b8dfe8f6f0dd40db845f0452066c3618d891b26363437a823106ce24ec8f6419386ea06dc2fa845f0452066c04a81931b12364c6c6823106ce47b22fac45f01d208a40cd80db01a6018c36285f50d6236243db91d31b16492c06485f718b210843a2920d1b2e0dac1bd883b1b2a1f1c8fb47b78452066c06d80d701a6018c363825b2522096401981cf1a06361c0488039045a03241bb87410b5a16d44258d970f5f1cb48be45f588be03a40cd8063012603243a2883b0f8e064c27887471056200c1ba81b70f5e1bd42fa84f71bda4a440c88d188f5f379c377d291032234422fac19b0aa513c606d80d300c61b143638401084200cc1b5837b04b637a46e584f12451064e074819289e316d48fb41938c460dd436786d30afa034c36280db036e117c0cd8063012603243a1884d0f061f3c3a3882b0f62064c20e842318b21d0442587d90d861b1c27886f506260d3c27ac1c9178113c67158e270aea0fac23a41938126117c0cd86c50d721b0c36384f11ba62e846578e2909ee17dc5dd824b1916103c20883150dde064a278c6c50d721b0c36386f506262ef41a98bc909ee13d427885f50bda375c65982cf059643ba3bac5f717750dd615282291aaa188c6be80d301b61b1436383751ac2096c01984211aea13dc6ae81dd1ab208b436986cf1af215f42ba8a5a86ef45fc10b4375854a188c6be929d1aba1ebc1148d550126066c06d80630d860a5c1ba8d830c6e16b43ba82170efa20143a480c901da35e21bac2a51aba0a5c3118d7d253a1ebc1148d55012632ac0cd80630d8a1ae436186c70f6e35d427b85f719162eec377831501d203243a1884d0f061f3c125840f0822064e308837506ee064c87747b784523554049819b01b6034c03186c518b210846b8836b06f616d46b783e707961f1c41d87452571188e15281b91aba188c3bac2351b01188e15281b91aba1ebc1148d55012606ec6b5829d01d219c433283010336036c03186c50cda1b0c31187b70e9a1dd46c186370b5a085c2e68d790efa31644028d750e92113406447758f5e08a46aa8093053a03a40cd80630eea1df440287490192101c229845d242e35d23bac29d0d861b1c10a833d068628b2311c2a5037235743d782291aaa) (ReplayFast.packedGroup 6 0x391c1f580d101aa113407681790126018c0d387311be60a6406487410e86212c42687d90f0611dc2118405084a10a41268e3b1a420974900473180c61b1c8e1825b1bb6077414e87311b850a9615280c89763212c3ec84768173064c36986c50d9e1b446a880b9013e2ec205cc6c3017213dc0c986c706c238a26a8c0b909ee1994337846908ca45dc26340b983261b4c36286cf0da202e404f846517631074210802723cd02e66a88299176213dc0d481790126018c3618dc91ca203b422880c90e821d0c3a2884b109a20ec3ec87830f8e1de405c86370b5a46b47208d631bae0b340ea821c8173394422880ed01aa036405c4d5189ee06a404986c51c62354404f8465004e10825d8c06d02f2064c36986c50d9e1b446a882991762027c232841d0842479e06e837b0892479607b8644976313dc0d4809300c61b0c72880ed08a203243a2883b0f8e1de45d886370b5a46b47208d631bae39548f0c23523e946b6228917d80c60fac1e74bb1812613dc72880ed0352018c22880c90e8a20ec3e38743109a1e0c3a0884b0fb201b406a80b981a211a472083eb176202e41244d1980220f225d8c063039e004c0ea83cb2542375a05cc6d30da209745d880b30172016421f4bb19ca2114436986c30da21b1c2228d19014e2ec42a284749aa313dc0d480931c62445c6a892289c631b1c7288ded08a202748e1825b0f6e073c0ee8e30a2ef38a48c38e14a22f1b1c04e825b00661b1423284209c63018c3618e411ca2375c6dd846901da114414e822d0c6e16b41bb4d598b9a18da6a8c45b09ee024c0c986d30d8a1b4436387b7013e119420e842100660dac1bd84491aa2356412d8dee9ab3024c07683eb23593546363829301ba096c07b8de08f6f018c3638ded1ca203a404e91c304b60fac6eb81dd053a36ec398c0c9045a00f4152c745244601ea114cd631c89064e07481930452036c36287b7054a365c62c8d63222d18966c18e3102020d3e189817a854b1cc415281bb069e1edc36286c30d8e35646a88e0318b2496c1898bbd177618948be4e039c9a1c946d3c453242d35466ac873101b6064c3db82a5037633fc0dc834f247608a494491d30336033c03186c501921d043a1884b109a1cb43ac87830f9e35443b38c591c0604040bd83131c52369c0ac8e39000e01e2701cd6b1aea32bc71c47679c4e0c4c3b34d598e62036c0c987b7054a06ec67f81b925123564701473181b6064c3db82a5037633fc0dc92891ac637ac71383130e610a9615291609aa338c46a8831304ba05ec007824897eb1b143618de71be637e437a854f03922fd2152c1930f6e4784114928923a6066c06d8063054a47943f181b70f6a33fc3a5c74b019137266be84f71ae933fe67f82990536389c6b18e3099ff4a246f38deb1ac637221a7c34f037205e467f80c70e62064c94487b71ab2031c0bb8179247608a48e9819b031e06448be845308b2485c6ba8d451a3246648bb8dbb04ba074c124878510761d448aa517da2e6113472f4d59a45211646fc47318f6e48ec11481932512474c06d80630d8618dc6b18e4b1ae237ac72283f5032205643b38d150f0a466441d92a70e6133fe1a781b90376064c94491e719fe34ae6e4917c99ff0d3c11481932512474c0cd806301921d0c3a2884d10761e0c3a8817702f206e491d822903264a248e9819b031e06448aa8d2b19fe46646ac4767831e06446a08d15233245dc3b38db69c0708a40c9928923a6066c91d8d611c06466495b51e78f6e48ec11481932512474c0cd80db0d8618dc6b18d711bd6389c0c882991a2a466495391c91b6d0d3e1a7916123cb064c11481bd23821edc06d8d631c211cc6398807e869f064c3db834f23c3036c3628d4d255e391c95f8b6c9a9b358c72384511c890d3e0c992890f6e45fc0db91bd05320c4c11491d30336018c36280c90e821d0c3a3884b109a20ac3ec87830f620a941a78e471cca31640c781911ca6353469085f722ee0974126434fa37a0a6418984f722e61bd41a786c30d8e063c0e089bd02ce058469d51738d8a45ca152c7b70326036c6b18e471c960a9472251bd8d8a389c7168c5909ee38a28bfd22909ee37ca3dbc7b722c145f66f3829b1c6145d637a8552826f055c09b4d599ac233fc6ac91770ecf074c3b3515580c6056409b511d819e0aca88bc193251208a43588e67a496368271cc5f70821380e0c99289045247826e4c299257936ce16482209b5311742278e5e8f6f0f1c91d8193251208a406d80d300e61b4c32e86c50cda1b4436387b708b611542278e591bde366c72e8e5103760fb420e84211c560dec18983ff0b4638e42248bad0b2a46646df47b781b61b0c31b85ad032608a494491d30336034c03186c50f6e36a46fb8e5d05320fac0648d950e8a11dc41d84230f8e10741e583711ca936a603180db0336064c944822923a61b0c31b85ad0f6e0fb46d48db30f8e1f2441d882b0e8a1d4c06482991b1637cc0dc8d6102b245526d9c063079d36a603180d301b6066c0c992890452474c36186370b5a1edc1f68d950676035c2a081bd253e37bc14c871f047636fc70c82e522d5365636287dd0fc620ec3da87c70e960f2c064836b06e20a642108dec9b03474c6c58d9b1adf0a64608c57521f11ede0c982290f6e364c8e08d908f6f036c36186370b5a)))) (q (q (ReplayFast.packedGroup 6 0x24c008837102f60c4c3db40b981d2064c8d280b8817712d417e40b9a3ce02e405d8d0ca3ef0dac1b892711ca1479e05d921d23ee479a93ec2ef06c947de0c986c501721b0c8fb85710ae6018c1f5916124a7113c36186370b5a494a71dc45d078e018c71d836b06e249c49088373079d49c6362925b813e108271dc45d00c638ec1e85253a41a0f3a90ec3c723ee485e6599160a41b1f0c42587d908f548261f5806306e20f228fbc0b923eb11ac8b040bb81d202ea8f0c4671c89470e03780dc9b0734749488dee996719b433286c31ab102ee36280b90d86064c05d84630ae21b3c36884030c891c961f884748807027c362842106f6009c20e86d101ba03dc88040bb817202ec90e90f10172100c05d921d08960c4c22c844d080e1c941148e5e8e4b1b1c225833b0ce219940ec87251966377c26282cd06022d920ecc66d0cca1b0c8fb40bb88060a640d380b90126018c0648743109a1d643c187cf03b2360c05d90f1896239026c1c1d908060a6404981a700c603243a0884b0fb202e43788ca91c9637f46c18cad1c8213146ba4e4b8d8a1b0c0c985710ae636a61148d6308f60fd47254d838d8a02e436181930de215c42b984030532024c0d3806301921d0c42687830e82212c3ec83130a8237f40ea824f080a32b48818d07a41235e2659ce4d098a360a656c1a7012647d2654c4b11c99241e03186c30c6e16b48f08e5c8de3119c2358e4c83b3100c14c8093034e018c064874510761f1c3a1884d0f9e1e0c3ac83130172150435c8907017632cc1b981d907910dce1f58e5083b31e0c049801306e6093c29285ed21e1075e06882b281770c4c14c81a701261ae436186c709f213cc65785f7081a093c48c824d1792108c30881d303b2075c12e86f1014e43bc6548cad00ae02ea483c4030532024c0d3806301921d0442587d90172064c36286c31a0e395c23585711ca215cc4834d0788060a6404981a700c603243a2883b0f8e1d0c42687830eb202e46578d071b4f018c3618d5107a216b431b8e5e9aa311ac72f4d0780c6341a201c0b9080610046a891c3222e36a46d39172a3871004914844f1bdd35463628463013e108401986c704b61b14361819308c615c42b9809f08420dec1b5841d084610049148de91aa20f9c3e1884b0fb211d46f744038172483420184b10e49100e8e182a1034e02e4049806301921d1441d87c708064a246f68dff23d712c46f54dffa5120dc46a8c0631bde341e1f583c88807470c15081a7017247cc2018d070172069c0498d511bfb12c46ea4d518542018c064809d0d8e095c12e84b10e82212c3c782a11bfa08c41554d078542024c0d3806301921d1441d87790f8e0f1c6838dd7242237fc118821700260f42683c09300c603243a2883b0f8e0dc468383c907d63762683c37100c603243a2883b0f8e47aa201c09d0126018c06480b90d8e0964948825704b609740e78d07096239043a1884d0e361d0442587390126018c6db8d15007a100a683c09300c603243a1884d0e36341c01e92171bae0dc46a8521780c616d411683769a0f1d0c426871b0126018c6dd8d0706e200e46a851f38542024c0d3806301921d1441d87c71bda372c8f98deb098a485a8f9c06323e5470e05c920d067619c433286c71bf2395c04e91c31bbe494c3928407098a0c046c182cd02f22d92929cdf9013a470c6ef833b09e2069c049806301921d1441d87c724a6393426291f51b05494e1b8925307d6397a929c063079134b63a2883b0ef21d04425872d1bf202748e18ddf067613c40c980630d8e34b411681d116e6096c10a8153004a00bc16482cd02a2360a906c1a70126064c36286c308d615c42b992012512358c6f59249241a37dc3e183ed10961f6423d8deea4970b348ca5249a43a3904918c44d1c89487622a844f1ca13736149829d1b99485e8fa8d60a41b1b0c23580630f6e0dc48ea83d0a4031b0c235866d0cca47de31b84b10b9947d608091ed859a475a5e0d1ed0126069c1898bc0a3db03b472c4bc18d8a31648f68e651c8e117414d806301921d04425874510761f1c8fa806f0e8e20ac3d88743109a1e0c3ec8e59178238042d68223044e073c164824f0c420d4a5e0c09f0d8a0dac5e051f59cca391c22e80631bb616d41e751ed8d8a316472383eb1cb147ae2da83d088071cc42018d50a3cf38ac87dd1c11c3138ee2da8dd89783107c21184768e6300e405441759ca21b4c36186cf0d8e15f42ba8bc08173458436280b902ea027c62c8465083a1084723842306d60dec71d83e70e623962718d2230f091cc622780ed0d8618dc2d6847721f638020bac0b91ca6396422681930d861b1c39881751be638c40d383611c5938c636186370b5a02e4729844d01da024c0c980630d8e468c71683651c62370c7238d631bb6398c14b81d523c308d41bb4dc3889a018c1b88dc2a3471b0c31b85ad089a03b40498063053203243a18745109a20ec3ac87830f8e1de46578e011c8e358c6ed91e11cc538060318dc387d60f2a0bac0b91cb203b4049819300c61b1c04e91c304ae096c6ed825d004a077406e8dc3056208b4700829102ea483a398c0b91ca639643988e2d22ef1b1c0c991a29c630b24729844d01da024c03187c70f9220ec41587450ea6032414b8ddb05de296c6e44d5182ee0052398c0b908d2) (q (ReplayFast.packedGroup 6 0x1194234893b120e389c6588deb1c8e3904189829917762ef406485f30bf21bcc3a1884d0eb21e0c3e7817b195e0416082840a9277069c0d48e2c920f024c031893b0192241c4b082991c1125861ba9289120e37921a5c6d30d9e15d42be834a9277241c23283eb234a3822483c46908d60dd403786650cde18c4113878785ca131a1a5c6c50d861b1c5db8c85190609141a58de686eb064c36186c706c20dd23b7d1db019113c614b918086eb0dd471583750172064c278844b0ede07643c384b11c051e1e22e8e5e8edf112c362876f255e399422e845916da25823b7c44b0d8a32cc62c893b1cb113c60d383750126018c3b7878703b213c4064874510761f1c72f8e3b1bfa1dbc1ba8787034e024c03181d909e203243a2883b0f8e397c71d8541195a341a3c3c0b90d8a19b433286c30d8e119c2358d5123c237642e885b51772321c1a08bf28edf069c049806306ea1dbc3c384f101921d1c41588031cbe39640d380b922e91e1e0c98cb300e24a546ec8def053a0754483476f834e0dd405c809300c61b1436186c701aa1e1c27880c90e82212c3b78e591bb2397c37a8bbd062637bc6c1825904b6095c01c8dbf039e097411681f6820b14c4082810321dd1e1e0d383750126018c23284691ca237647228371053a03243a2883b0f8e0f44378c5b31cb90dd61ba8c390de20dd40c986c50d8647d42b881d90ae634341f5920d0f0d34663e28d15909a1f3a378c3750de230e6225844f08a611340ec91728de30dd437881d909e212c461c4d09813a037261cc1d90126069c03180c90e8a20ec3e387871baa32b425a8d708f6f027c20e478780c60fac68446f1834e0dd4049806308ce11ac23184f101921d1441d87c70de237549048dd68de3024c0d3806301921d0c42687cf0f061d04425873908c6119c06a80b90d8e1edc1f586f11c821e1c207840b0bee001c68a47b78126069c03180c90e8621343e787830eb21d04425872d08d6119c23180b90f6e39043c3921108151ede04981a700c603243a2883b0f8e1d0c426875901721edc1898d1902f51ede04981a700c603243a2883b0f8e34b48f985b504b21c7c6e1822d1b750dd604986c50f6e34a43d783751c5a374c71381a900e231648b081930d8618dc94a85ad1c5e379c1fa82971b8d1ebe3628451089a1eba1bac1a71a521edc05c80930326018c69284f101921d1c415880312c20dd46ed8ddf0dea18962ba854e86eb1b1462c8093034e018c0648743109a1f3c05c86c30d8e0dd461c8d6f06262ef469081a7012602e43a1884d0eb212e43124d6f8e8e20ac4018743109a1f3c0d380b9012636dc6964c3987c201c404981a700c603243a3882b10061d1441d87790e8621343ac80b90d8a1b0c1b5801100260f7c0bd85ad062608741bb8cad1a5a0d2403a822d22ea27946d681671af90dd63628c590e8621343e780b901261b0c3638d6f18720c4c5de83751a4338e471a4c398d8a31640388743109a1f3c05c809303261b0c6968d210dea30e494a922908160fdc2128de89adf1d0442587d90e5a018c003921d00f1258636286c30d8e391c72686f5177a258418992951bd5349605c81930d8a1b0c3638cb30c6e01c462c85ad252a35bc6928ddd1b960fd418983d9175134960d380b90126064c03186c50d8e0a740648743109a1f3c6e383f51caa37dc20584290626349448780f701b9371e03180c90e82212c3ec84771c7e08d41168e551b8e10a48cc8d249c7f018c064874110961cb403d800506ed35be0d3809300c638fc6ed8ddd07ea35bc6e552958d8e027412b92778562037271fc013034e024c031829d01920ddc3a18235045a213472a8dc70eb21e0c65792a89a531edc6948e2708d2458271ac6f51ca536de36986c50d861b4469086f50a9e11c42058c6124524a442224d219ca637cc205929108523482694c7b700c602e471a844b0126069c27880c91a5236dc3a3882b100638fc0d3844b195a45d425c8d7c9a531d0c42687830eb2069c04991731a5a32bc6944e3f834e112c6ed91751bbd34a63a1884d0f9e112c06880d50172024c8b9840b084610942148e3f1a52016405a521d838611ea6dbc0b90d8a1b0c3638e471baa393437a8bbd062637ac12c8db7045a298271ac1a70896035404986c708ca11a47208dd5053a03243a087431096213439c87590f061f3c3c3840b000e32bc68acdeb2522095c68a825d01511e1e14e80d101aa024c2118425085238d468a929100b237ac3c380b6a423069c0498063000e32bc03d8deb045a09646db47b78126018c1e3844f07d61edc65984f1243a38b40d49210a43b0f1c3db8cb309e20fac227809300c6069c908c0c90e8a20ec3e38d0886eb1b3c369857d01721b143638e651a5a15d41ba4d09878e0f241e7836b06e249c49088e568f6f1edc7168dd30352458422780b90126018c2328e2906e234246e185b31c5d34263e287c7109a20ec3e787450816032421482970f9b34449488de68f6f113c1e3809300c6069c3db84f108da03243a2883b0f8e1d0442587d90e5a03541f5844f00c61b141e4836b000e107c03c8423038611d23dbc465034e03541f5844f0126018c36391a501920a6414e87b71b960dc494882570792342412e87cd085249dc39851e7885231728d2c0630e861d14426883b0eb21f1c1e481a70172) (ReplayFast.packedGroup 6 0x12c43d7474d8172064c6b191c31b2e0ac40c446b18d8604dc31b85ad03b22f0405c819300c619c43328cb300e212c494a86f305520c041048d891b3e0a7411a8b9486eb2f041e3844f07d632cc68383748bf31b4c36286d10136026404f8d03088a32c46cc437581721bcc9448bc10326018c8e182b1031236046ce413781721994337846b08d217e409b83751b3517e605c846b0de611a422580d901aa2f040c980630d8a1b1c3ba8d97012a0a64104818d019235c407e81090e8a350441d81570ea204d45de82cd1ba904de05c846b08d21194332866f026e36641bac209098d04de3589289017211ac379844b01b203545e0819300c61b1436385f90412063401780fd0212088c2d68dc306ea1f2414c882b1ac234dc3a981368bf3025c358928907d602e423586f308962f0415180631b160a642fc80c908521d04681884b0e5a367c93788f7047601ea358c0b908d61bcc232844b01aa2f040c986c50d8e1ac46eb89611b320a7404a8bb08d6302e423586f3089603540c986c50d8e1ac40c6802f04b61d3414c8a5b853a372a3a6c371012e0fac5e0806323551ac605c846b0de6112c5e08d89053a0dd420ec5b31b3d076605c819303b210268c28d9283b302e40c986f11782102405c8193083a07646b191851b2d07663628bc1081232cc62c841d0d8618dc2d68a5b0532025405c806303b21bcc3d780c90e82212c3ec86b11bae39541fa8dc68d632f0405c86b1080a440c23b83f50aea398a20ec6c31782102431b85ad14b60a6404a80b900c61b1422783eb1a0e1bcc064874d0e821d14425883b0fb21f1c8d684771b3a394c211809b08392f0605c819301da1bc68c28d9a881302e423586f308d2119422580d901aa296c14c80950326018c36286c701921d1441d875108122ef43788d9b041206346bc80fd021204dc6a44bbd8172064c03186c50d8e365c104818d1ae200bc07e81091a82055c5dccdb302691bc605c819300c61b14363874d1b3208240c68d7501fa042409b8d448813296c04a8299017211ac379844b00c603243a1884d0e3611a423280d508122ee46ec86f11ca1102604a80b90d62064c03186c50d8e365c6ea8e41031a075420480fd0212005401d8d40977302e423586f308ca112c06a81930d8a1b1c3a68d991bae2ec6104818d1aea03f48f64a5b8172064c52d9289230a362a5b6d1af0e59296e5b680b903261b143618a5b196618dc03883c718b216b494a92291bde372c6fb8097089a0a741fa84b10de6371a52dcb6d01720354232846b08d2296c3ba89610de60a743784b6d81c203b46c146f1812e112c03180c90e8a20ec3e3874d0de247c23bac0b903261b143638d970eea37aa52dc0b903261b143638d890eea372a4b0c0b903261b143638d991bda1dd68f7818c8e9b02e435884050bf11bce0d581af1afa08246ce45f9812e0fac031842181922ec43a044039bda09646dd437580c6025c3918dc2817303a405c4373a36e1f12154c74d05510d3e02e9168820b0c4c1668b5c817348ec0c983750172112c0828373020a112c22a845b0d8a1b0c72c8e51080615c2082c44b0d8a1b0c2278453089a1ebc8b985711ac6100c72040b9833a10841ba928903261b0c363810501720d9416482ef069e0dce1149160869f024c0318def06e60a6c064874510761d440318a5b1af102e6082842106ea4a2405c834f045238ac6548def0bf2397a1a7d1e1069e37bc1b98e2b0eea17e636286c30d8e0c4c37a8bbc86e7397c1a7c4691c890416210837521f610841ba92890172024c0c980630d8a1b0c08286f31a5603243a18745109a20ec3e787c71c5617e41a78bc10ae2100c5b6837306e230e46d345f98126018c1ba9289084204143798d2b0bf20322379c0630d8618dc6f785ad1c5647dc72e829907da47f2082c42106ea4a240498063020a1ae469580c91c561d0c42687cf08421ae41ba92890172024c5dc8bc108c6354461c8e508d7311ac72c410588420dd494480b900c604146958e2b0126018c06484210bf302e436286c30d8e25841898bbd0dea397a082c0930d8a1ae436186c708ca39447158cb51bde0dc414c831301922eec5de87430be617e4379884d0eb21f3c082817a884306748bb8420920f15d44ae4421920e0dd40498063084233fc064874110961f645f98d21195234347164ca9a51202e40c986c50d861b1c3ba85711952100c8f58313177617dc87847758d8a1b1c7238df31cca316418987751ca534866b18e4b1c8d2fce0498063120e0dd42108cff01921d0442587d922c2241c1ba85751b5110864838bf3084245821a7c74510761f1c3a1884d0f9e1d641ba92890172024c0c980630d8a1b0c5e0857108060f245b68011069d2f0605c80931cca37cc5e08c391ca510861f583c706ea4a2468384211c59341e1f5819300c61b1436185710ae6494a210c0b900e61b143638df323460c4c2108e5297e70fac1ba92890172024c0318bf2996310a44a74bf38a820d2c6084421921e2ea420e8421073e0ffa483c375120e47045f9916108d238425f9cbf322c130e61b88e3897e719bc483837503261b0c363836505de19941e3846b098d241e483916097734a246f9846316db1d1441d87c7251237fc6f649618e8e20ac40180b922ea34b2483c375251202e404980630d8a1ae436186c708d6))) (q (ReplayFast.packedGroup 6 0xaa2488c2991be637bc27b834a8f9b112c22a8d4c8efb03e403780f101c634740b7918a8e931b3c369857d0d8e01a46f58e471c8a0c4c2ba89108d7311a46b141c78172334418981c68d6301ac02880868bf31b0c4a88341170513e627c84f321dd153e04e86d50da21b1c8d982568807153c06491e3100504163678105247105763a380c8820b1b1c08280d3033605746c98d991b12025c033829d080609246d082592522095c22c8d871a06097402185f901c61bca2fcc4291b35100e6c4829d00ce366404b819b01b6034c36186c70c6e367c6cd85ad089a17e412c929104b6361c68181cf045e100a2fccd991b36113406d86c30c6e16b46cf8cb3012e362405c8cc5033617e407381371a0517e66c581d5053a019c05c8cc5172a032411787451b22361c41d8051224a1de40b1821d059a3552201c0e706ed05768b0815d1ba638a405c8cdb0d62041406780d701a61b4c32e866d0da21b1c7158e2f080608fc12c929104b61f346d785a5088a0074214822f010e29341fc85951c49100e0ae8e291c56113408280db0d8618dc2d68e2f1ba62e8403380b919b61ac4049819b083a1dd41bb822f1b5e01441ec90fc826f013406780d701a61b4c368813682bb458435881050336036c33886650d8618dc2d6815d1bae395425c83011aea0b342fc8403045e2e6c50f45f9859a040414e806703aa17e20aec10501b61b0c31b86b1019e035c06980b90da619c433286d10d8e057418086b92522096c222801d0e9225843be8ccc92c30b349404749855205e44a846b98ce219940ae8301020a1ac404980cf01ae034c05c86d30da2107435c896106261d24666804d026f04dc05a474981b61b0c31b80cf01ae02e43a482cd198201343bec3d9010d1d260ea806701b61b0c31b85ad03361b4c36286d10d8e25445b28b5d043a10fc203877d00b220143a480c90e9a0fe487e49619bde372c6b0844d01e232b235cc6d30da21114702831312a24a04166928282bb041406780d701a61b1c35c929104b600744b0815d0105258605c8907832232e235cc10503721ac41e389070d72258418981c7019e035c0a2918a92c31b3c369857d0d8a1b0c3638def22fe37cc2ba8b89190a0d245db46b983721b4c06d86c30c6e0f1c06780d70da2111435c8313038e05141ec808a838f1b3c369857d01721b1436390f519da071c67449518d8a1b1c5b28b5d080a2d6a483c14f02091ae636786d30afa1b146f78d0b22fe37cc2ba91e68d63041406d9216820b04148b0415d82ba48fa082c6c7020a027412d80b90cca19bc35c80d108d611a4358890719891ac608286b908d211ac06886c7013a096c05c86650cde1ac466d890792a2131a35cc6c7013a096c01292948d63024c3588105013a1b1c12b825d04b64a4412c91f919664924068890712a21ae2483c0b9120e33924a8c02f004a19c4332895105f205940a84951804a00749124907817233346748cc919720a74021842901ce1bce90180a8820b04148b086b1920e364c0d586f30d623552483c1a7034a24ec6b586b1898a1ac247dc04f009a48fa2fccd33043904160829160826f10fc1fc8086820b19c43328137060202e436986d1020a26ec6c98d99198a36246aa8d9b00d603e416686b908d2037404c88fb0bf1041609b89070d7201c41e38469096219c433283010da61b14368810501f2037404c844512a238a48de8e2b196234424a8c6c50d8e0c4c479890f123224346e48405059a375a082c6710cca0c0405c86c50d8e33346608cdb21ea0412483c6710cca0c0405c86d30d8a1b446688de71bda372c6b0806b01f20b3435c846901ba026448088fd11f7111420288fa8d73199433786b1098d092673389ba826f04dc8b041758dea05d20e3c575176d04de036841d01721b4c36786d1026e26ec6cc8cc51b3603e407882491966037426280990bf215f46ce8445080a15d44a84137826e12e46594137826e107423582490eea23dc0e380f10d7123de0788e50838f1b3c369857d038d1dd60788e2a838f13dc36286c70626071c5db474d817203c467441379bda1d346fc84591b96019c6c5841d23a604dc3ba47af82ba020a09bcdf908b2372c033874510761f1c3d784c51bd60dc409b83d08f5f1d1c41588031bf211646f984f717e91dd606480f11bdd02360b2808c8e9b37bc05c8cd101f2362c6f6806d083a1b4c36286cf01e2092490080dd0afa37cc27b8906883b107414c82971ba5107652d8de6849311a48fc846b0896474c064874110961f643a6841d059209244dd8d931b32366c6ce82a90aea101423c4249889611a48fc80c90e8621343c187590e82212c3ec846b01a20acc12e8249062638ac7168e271c5e1d4e1f4929e883b112c23491f901921d1441d87790ea636246cb81d5083a08723a9c44b08d247e4064874510761de43a1884d0f061d6423491f908d60344159825d04920c4c6e98e271c5e07542d9821c8493092400781d502f6375c27b8dda8e9b1d1c4158803089637b46c58def1be613dc378c5750a991ac62358cb2817345dc05c440980c6102406445f5889611546b18e268813018c3a2883b0ea22ee205cc0b924750dd692885f51bc1076623484c683270dc48d540b98172458209bcdf90b6a372a05cc0b90326102405c81930de204dc0ec80b90bf20dd43a68cb30d62) (q (ReplayFast.packedGroup 6 0x5d405c86c514be4664664822f19e105d605c89071375041606486c70d860d8406780d701a6041409bd2910bf2007409b8175010504de05c89071989041636380c90d860d840679187246a034c08282b301b61b5436891611966062436380c90d8604dc1b042098daa1b440c4c28b00a244940bac169247d041605c8ccd19a20a5c2fb817519e503260648e150192382408280c9083a06240b986710cca082417d87a301361b143638259031601ac01782208313041492e806b0da61b4437780cf010e0ff421f40c9831204140b980b901924a241ba82a924c2336c7148dfb00ca067c124809701de34f407f81550dde06d43a0919c8553041405c8407031203249448375020a0aa4206474188ae4afa377d1850209103604b82090172334c0778cc100ca06ac92a8cbd01fe05548c281b519da115c8ce40c983120414104817301721d64064926119b638a46e98dfb033e092404b80ef052234f407f8155230a06d471686ef2339032608280b90192101e1548ce4819304140c482090ce2199418080c9055305bc92e806b0106033c8c24249821205a487f915681930aa40b987a3080e025c6e682090eb2026c05c86c50d8e333466980ef19820b340d580c90e8a20ec3a8818d249e32f20c6c0ff02aa04d20c4c249020a062470480b919b6497403780f90e810626124928900de041410481730daa19c433286d1081a0bec0c487a322d60884113828b031a007401785ad01ee021c8ab83e101b6066c0da83fb1c2a05cc3d182a90136025c203874300ca38647088e1d01e2365494f47438412026c6bc8d7d1ae203c494f80691b2906361249289020a02e46728cd1031a17dc679440d8492103407c810524ba01bc3a0c16f01051ae601883c2881b092408280b919ca063467980b9251233442fb84590532082466080650342025c674874d01921d0c42687830f9e062412e824b0026074c2068cc90852466465c418d8342025c944806f01361b1436186c70d721d4c2d686370446036c017818c8bf31b1c12d441d8172335a124c105049238a404d86c50d8e1eec05c8cdb24ba01ac07c8083012e05cc930819f04121d6420e8e2b0eea1134064874510761d447048153033e02e466d81692531096612c82a884934584082809b0d8a1b1c3dd824884b310146b387410bf1092608282090ce21994180824901f201ac36a86d104b20acc145804d245613640434741859a37422fcc5f916d5096608282090ce21994180824901f2107412c809502e61e8c028912521fa054c1f087790566466412e8e150efa0aa43ac8407080a359c0d580c90e8e1d04001884b0de61f6423b8d1c8ef30924028876782de44923acc06500ce35723a3c0c90e821d14425883b0fb21d4423b8135059a376212cc06b041237b46e592331ac237bc04b8067059a113407880c90e8a20ec3a8877904b204d40a9815523d1096603386c301fa003c8ab821d01b64752124c1730f46082404d80b90d8a1b0c3638ccd19ca3304033829d012e0684166817519e611642fb8cd124b20964948825b04ba332465c802f01c6010c3799157080a06d45c586f519d905d604b806701721b1c674874d089a03243a2883b0ef205d410e81cf03aa096c668417581721b0c2d6863708d233c42d98ce2820b05d46cc81052512092435c8d9706e211546c98d8b0532474c6cd8d9f07d201a436181a101e203243a08745109620ec3ec87c7079616b431b846b253e36722fac033078509360ed8204845304fc08c4175a47645840ba810500de02e4361846b0d7218dc2d6822919b638a42fa8e2b0eea389c71780f900d20dc41f483cb0f86212c3ec8477084a1e1c7124229820a1b0c0ba846b0c6e16b435c928923a6069c1148ded1ca223dc7208e55053201a422783e9195508a60d381050d8605d423586370b5a1ae494491d30ea603e415987b106261f34126829904ba1ae43b380f90d8618dc2d6806f01e2038c3be822910d601341b881d3010e49cc1f0878b25260f2a126c313053209743b381a701921d0c42687590f060934939800f000a074c0bd84050de61d1c435cdbf04f634723e6c6b908d61b1c032806910d635c40dc91c28e8f0c4c14c8767034e1d1c06487410e86212c42687d90eb21e0c1269273001e05ec20281c922051ec63b3928900de37bc6fb8deb01e20fa4034837107961f0c42587d908ee10946f4878780a60ff4043477d81e2038c68e476788aa48c23a3c29901f2069c03780c90e861d143a3884d107620ac3ac87830f8e1ec46578da50592088400e802b010e470c1f083cb0ecd1d4e05c8cd10e9a33a46718cf105321134034837106970fa48fe4175820a4a248e9893b02ea38a471684f722c238b422b92890d7238ac3ba8e27069615d403481c781921d1c41588030a9905d60829289038e394c6f683130ea605d472b47538172339407c806f0cca19bc35c84c702ca23ec04141c7838e45823a4d22d049d071e49d81052512474c0e380f90d721d243e68911056609743be8e1901e203243a1884d0f061d643a0884b0fb2387427b89511bd61d4c6fb477d81f20acc12e928912221d2449d877d01921d043a1884b109a1f643ac87830f0e39646f784f712a30c4c939800f02f51e1e49d92890f0e37cc7318e47062649cc1f4824d001e11dc202817a8f0f199433784f70f0e) (ReplayFast.packedGroup 6 0x16241034d1183560b3409a4d0d891614cc2aa85129a17039c02284310151341e0c29183022e144a3c8c25f0f21340e2dc85bf0cf133fe2c8867899e71a8c3834cf1870a0e0c33c4749812a0a64189874899db464410b4ce992760ef2672c6330e0d338e24084fa99bf07445b991910429336e1fd808499af11443114cd380da06dc06e4cd18d421c4c2ad870a999b06e40a84cc9832e3daa5d0c0f9174133160db82e306b92e860278ba093770a5c0ea809500ce26ea660c51f0f3132f614d91fe997313bc0bd4cb58a7a1baa658c363057a446a657c1bb220d32b61b683c89957017c1de4ca992760f0261cc21700260f2a179c2f305d619e25fac96100ed2fce1fe808885030a0413f86ea92c325843964bc186f20ef25dec033077d2ee637386dd0c892ede14885b1223e085a32cc7a90cb126ee931918f0f1226ea5d8c2c502452e860b491b89377085412782c913750c5618a90ee973744341034b95a32213c25c5d22300f52e26234837907bd1dce0d28772970716cc5b5c36d07952d96350870696bb041c0a84b5b834a040490f428788d20372141c2870dce0a0a52fc70506c51ece27891970f65296e8e787b293770c441ae4961a39e20c24a8c37907811e4614781d30f22092a49dc37f06fa19e2488c07723261eca3c2c7130d42156c38347738e5a473c90f41f783ee1dcc3c24907809e46e247dc7d70f8d23de3bd9113027521ae0ac87b290bf1aa418047ada40e1eb217fc6a905f10bde17b866b05fd216e080813a881301bc204485988be49d242bc1a9233d1bce04886f286ef019c1bb476f80ce1dba37dc6bb0df51c66034871890ab067c8e44853812a49ca392c0ed0e492146228929e909b0a4c8b7484b88be45d2421c29d195920ee22b91f090731aec90548378d76438a419c05b224106360cf818c9063067c8aa482f833e4632416c44f1c011cc6048873090571b0492648238d76459240ec6bb228d01ee031807a80ef018c03b407d80c601f203cc06300f101fe031807e8c071af430145ff8d7a17fa300c6bd0c0117f635e85fc8bf71af42fd44ff8d7e13fa27dc6bf09f5166e33f859a842b019c10a40a9812202a2125c095049505ee049817a879b01a41e643cb80d20f2a1e4c06907910f4603483d0879f01a41e7421980ce086210ec0670439085e03382168437019c10d413b80ca04ea09cc065027104d603281348817025c205440f812e103a24ec6810939126e340849a89331a0424c424f812a093a208c09708211bde35d86f6862f1b0418b45018d7e140227ec6bf09f9204635f90e4863b1b0418e431b8d820c6a18cc6c106311ace33e86b2892f1a0424b46f98d761be237ec6bb0df9167633f859c8b2f19fc2cb45998cfe16620bac06d02e9203642188368f3f210c3cf47c3908620423dfc8530f851d8642987608e3b20ec38e477390761dca311c84b0c451ef63df87bc8f531efc3d4478d8f7e1e323b2c7bf0ec91fe640687f88fdb20343f647d7901a1f5a3b1c80d0ec5206e4188822903320c440c47d590621f52409c83110251c8642f8720900f217c40e47b58f6a20ba402c7b5100d1f8e3da87e29007201441647cf900a206a15dc82b05751f3641588028ed720ac3b5471b909a1c6a3e0c84d0f811dc642687708d9b216c36647c790b21b323e1c8510d991eee42b86cc8f332154366465990721962390c8330cb10aee3cc82ba802b1c8400a471d8e3a005238dc71b002913c603384f08f67040403291be8f6303d402691b88f431b0c3d047af813a44da3d1c68322651e2e02d912284e702741394419813e106205bc099016d169634285a48f0f01bc86b422180de088220dc09f0835107e04f841e844b01bc112422380de088a113c06f044d096e04e825a84a702741294255813a095212bc09d04ad1c36361870c8e131b0c384432f8d8e0cba383c6c30e0d1c2e361870a8a2b1b1428a45178d8a145a28cc6c50a31144e362851287bf01c41ef415180da0542042c06b0109022e035808a816b026405a40b3813202ca2d1c6850b4516ae34285aa8b4f1a142d345a98d0a16a2254c6870951021e03580868d6f1a0c35b43358d8e0cd2198c6c706610cb6363832c830f026c0c34185813606120c5c09b0315146e362851a8107100404145f9813a17e23c1c0b924411df602890fc8ef302e46764775817233923acc0b919c51d4e05c8cde8ea302e4669474d817233423a3c0b919991d1605c8cc88e8702e46604741817232f2377c0b91989103605c8cf0880f1c4c37543d38c321baa1c5ce8f032a39e21bac0eb24250aa630e828484b306440c78f4a849308ac15542098fb211e209bc57109161462082c8050f65020e064924501921b0c363835f019219c4332810522e20bf409b80f9041202742fc801d028e020a104c13701921994338810505fa092407c8208849303e406486650ce20bf48b891cd019206dc07c809901ba0134338866d0cde09ec915808703da04fc01a80b507a60e7c1c54209a2e205d491f418980a244920bac04f0f5d04de20e810581921b0c363836101a6035c06781370d8e03243618361019e035c06991870da619c433686d10cde04140ba804d23164664043816903da046401a80b5073e10fa0bac6c701921b0c1b080cf04120aca082c2c9020a032436386c306c206ec05c8ccd21ea))))) (q (q (q (ReplayFast.packedGroup 6 0x8b48155253845a3cc2928c07100de493e2c385cc927b1b8c49e524da372007411052498e661f241f583c9000e01e21a6c1a1069949168c98138a47f0a441bb47198e32085a91cc25b04aa0af491ac337065d48ce0e89231853e085a5c5cb8b0fb948b602680f501092fce0298bf2a45744441ef522988d20f7a672c71119c948961bd84188e131a8c3845221a2a2088290ec4f702f5216e0d2885aa42f01940d69262a42712341c48678a4230a5c10e464383c6095231fc63f0db2190a905c1ab0275482629b84151a59480e07a8086a40319e48fec4650712106a8fcc7bb103617ea8fbcd63220947d64d2811d164947ce08e88cea3e320fc40785968d3f18bc34f8706a3df1a3435651ed890647ae3548678a3bb18348ee51e9809e02228f3c5830b2d478e0a386a909b2478624585131bfa131a8eec3930bbe165a8edc5870b4537de2d285a300be37da27dc51f0a8a13ea1d0c3a1076200d235cc01b0d71474e82190510bee41628e6c21120ad47262c391bf87b21732676cced00f546f6317863aa36719f42958d92a35b1a6c35b47a18d3e1e827fbc33b0e113d6e0f9859c9eaf3fdc7ad84251ead3fde214842d1fed469614b8622a34700ac110519d854609aa8b9c53b22e546463f6849692ab18444aa518d8c3e1be28c5cfa303223d0a8b9c61522e522e630488b8929f14c4292894ea30f026400c809d0056081414551858bc243b28c0c099013a0a24141861b22c145fe0c88f3a906f19f41a48836a2ef23f41898f66a2eb224c0f988e0a2e7027c04c844491fb23f40c888fd013202740c78f3e92ab182c4aa51718c3608128b7c48109313d8e04f809b0a6a3d8a469c87b023a234a890cf9303223cda7b1c4850a3123e600c802b03fd23ce89088f911e600a4069815109b63d8a7d0c09901363e7c0cb8f609ec7240c19e8936927b352414549058f76204c2cb48fd8132027404d8f63032e3e8247cd12111e623f449e8905068223e249ec33d069224f247ec8fd22420cec36d86a122d712d43854d5588aa35528b4c5870cf145961459161803200ac1024d9f9b3e17f28abc09f0136455624585650a35448e36087bea243034c1ae802902a202647b3815f2246026c8064f678132026c8908f6691fb23cc01480d302a205840b391570052034c0a88161228a23f2493c68f22a923f647988fd0d1e0adc09780d301320d74493833d05aa448418c87a50f39456e39482d4a2af05e404c809b1eca065c7d1515585aa450c394c7291091451e2a284fca28b027c04d913789161462899c03900f249fc39848f3923a23ca7b6c197031e3db26e3cdc70f3144966f984969ecf3e940cb8f66a243063c0c88f44923b00a4069816702a123ce48488f301a60d7404c9121123a448e0c88f7ea243026c806891d83920cf41a1891319a2247288fc1e3044543fe1f9823b0b2a290a87ed21b14ab464c09a4a4b94aa292c1c98a3ea1f71aec305862122b543d636b86cf21e307a40f58678a1d719e40f5911aa1cb02541479262a1c7076c11150d788aa0dc41e88d19082140562da83ce9fe3106c92d8fdb8a6e36ba7ecc23d20ad3e6614e81af23fd3e5e0d9832903093dae34886f89ccf09b40ee82529ccb3e1c0208fbe9cc70144042485d90ba20f272fd0eb0d5939762c1859a9cb3342406e809b2235395e21484251e8d395693690da9a7b34f41e44e5388d21c1a5b6c44f07d60b665b683ce85a30b4432682d89ca312c41c287070b720f7a3c8c5f70f21393602d81289c97170c1124e4781fe040479c4e4580ca4672718ce310f4d39060ea87a69c77017c01a4e3983a609943d34e358e261c1a717c58d0d4e19e2716c0af051138ae22e85af079537f62308dfc9c533e642588f969c4f067c8ee81389c4b06cc194835c9c3b0ca412940b781ee02da70cc34921b643848a24e158b021662708c5e10d59381629c86ea9c071a74700c7150d6d04b60848184824f04b400d81269bff0e3424b4dfd87020f7a6fdc6130c890f1630986ea87770eec00f83c49bf31c543754df786f60ef26f9c7ed0f8d37be3038d9a9bdb1f9c40785970ca6125a6f5c485095137a61a0831a9bcf0ecc25445ff909e201c2ff4de5828e378635484c69bbf1aa417d4ddd8f76376e40d860086fb19cc2d285a300be0df41de4dd9876616a26ebc6a9028e0bea6eac33b065d374e2c580349b9b1b9c36e863a9b97151427f4dc98fda211c8a14dc78fd212626dfc68b228536ee2c58589006936de32691429b6712142894daf891614526d6c3370dd5360e2908d829b53156c2be4da786421baa6d2c6a10e15367e40d87ba9b3b15943854d9b812e02546c34d95a4ca20826c9d26d2285364693291429b0f160c3004d83890214026c0c6a10e1935f603387cb23f6463c8ff800b042d35e604b84590c4535d600d81fe9ae31b9c374843e9adf14dc28c4d6b80b202d26b3c31306a5358e3db925b06f644026b0c05b040935766b081a51ab935866b08fd9035a40526b0c1ab034e06bc7ed4d5d8352069c7f84d5586e20fb46a8c3cb16db2db403d4d4d80ca20ec88a813a869b0a4c1b3834c9a931a141024d45807e03ac11e83f300f5350601f83e7079634f65b680789a6f013405a4d338046061a696c5631a57122c2894d298362043c0c24d258c3a111a690c5af0c51347633c910d006a) (q (ReplayFast.packedGroup 6 0x15d4228924b0592083485b92c110d934ce04a809720f2421c1948231249642e23d3c07100460a4414e829721063e5c836420d819a005c059825d033e03fc0ad80e9007601c4030862325164764396920700ee0dd477a820d1f961e9c83648a1831e01c480c45cf9d4204cc03886dd0dd2173c2be901f031e34cc1fa88a120313c4e14b88549a6701c47c58fcd202d22862aa8d328b9f3dcc099807110fe3dcc37486e30dba3a84038806b0eb204cc2e78f7708de22847898ef49eef01c40c790169ee73a84038806f1f9a407c7c58f7708de3dcc8618f7c9ee701bc0388f77019a2284159822d04f23dca80fc19702653f3606b80cd0046005c95a80b29e2703347894ef5a57601c480f822d205d3b0606682b29d4301ac0388133032e3a8473b446f8aea11ba750c06b00e201b4750819f01fe055490f87550f2a033400b80b304ba3bd47608ee89deb01ac038806d1d42067c07f8155243e1d3c903806f1dae035c011829703aa1e9c188818521a53b06066801701660974037807100d63b5c7e582711d823bd4115829101de0aaa7e5c0cd002e09d40594eb78dda0d8a2e7c017004a0a040ff43e78a7a120c254413387ce173c038806b02664a7477e41338b9e0f9c75b81329e3701c40358f1b1e2e3c8c1f78f269e37220c78e83e31e61221e35285cc91070fa478d413380d604cc74843e791060fcc1f385cf00e2221c0388eb71f993f0e35284c684cf099c054488380e2173c1f3909b1d6e3f0a1f3c5cf00e2221c2e783e707da220c0b68fc89107173c1f383ed254e3f222e7c8830046005c95585ce9f731ef41b445cf9f963ee42e7806b1d213f2e7dc806b07d60fa47494fb980e23ee47e552758e961f8c23c4fb9a4ea220a444c24321b1220e038806b1106129c4448e86910701ac7dc88831e020fb485848839f7201ac1f588831d0d3ee603888831f714b1633b92c38cd6131a960c0d70e260d8a95fc6231c8a1cb400180769c67390c1f88e32a57b07541bb5205852e481266fc22d19bd4aee1518231203d4ae61648362a56f217489852b5866e0612959c42d081548fe115923ea563009c00b86870d0a0f023bac0830ee94abe290916ea4eb129c0b69274a557129c0b68124a53b3c141f28efa9f9701ac7468fcb07ea3f32928cfa703223d22861c2311141422e3e491fb222647fc004921e9e370f9478d505ba3f60f427f9c5830c0e16627b4c5870b493bde77b8ede9e4b05b41874eb782da4a9a714c5810b2d379e14e924a911f0f9c86145cf87da3f4a2e5c5cf0cce172a446c19f1e6d22267dc83ed1f7d221e44383f307ce42a2443d09b07da428a442c3e7213d220e0118017025511be038806b1d6e11bc77e83f5215121fe0cb818f1ed111ce8e7813488df22241f88eb707c221fc038806d08de11cc95781591fe50f1634283c488e711bc4448eb700da056c0ac8e2888df222475b847108e611bc1fa807100de01b400b802520c63ffc7e680ff10621d3c889873b0e662dcc1ba903b211607fc12e827b0e623e32434c4830a7a379a3bcc6a524a115de34586f688df22241f883f51d6e11bc23884730ef221fc0b6888d1106221c359883f107a1f9c86f886902360334038806f00da01842bb849d110a1a1c29e84a7217e3fcc224905b1e1642dc8a5888f0e221c1437586411e2709f41594f0b859a0a7471348899d6e01ac0388f251e2611bc239888902a605b4746806b00e201b4750819f01fe01bc76b80d71c8a0a7c14b829d1e523ba4785870506c20ca4869c18f1d613c4e0358071012e024c7908eb10a1e34ca444c3e110fe01c475b806b09da01b475084711e4e0fbc78b92af1d1a055444688830bbe0ecc4444eb787c60fac1f4846f08e211cc1f0887f01b2035c037806b21a63c1494a8edf1e3a4ac494e84ed02a64aac2b887110c7634cc3828eb710863c4a94ec3e907d601ac43f83e107c63c749578e9321a64a5406c80d7253a1c442b8815525554a7643f90d300d60fa41f583e31e3a0f849589295255e3a4c07f806f1dbe036406b863b033e055494e92ab053a15c43828f12a563009c00b86150c260efa955c3e907d601ac43f83e107c63c749578e93252a4aac86952af82da129c27652ab833e13bc07f818f243e3adc3a7850f1a2a4a9479752a98682452a953c023002e048a952c3710815467e0d2919e9a67035c699477981b2035c03586c30d8a15c43bc52a3a53e4a8673481911d014a7e0cb818f1cd94a7672284cf10d14a669408efca52f01c40358efd07d23c126a8c013000a354294ac07100da01ac75483e91d414a4638a91aca507108c1e151a78c26168a7adc39b0f821cba745c60f1eb5221e44384710c2a220a099c07102660fac1f88fc2826701c40358e8d07c63a2a098c1330262469a940c3eb07e2426a93fc72d235e0f22869c07100d649fc86983f51e4949fe1f583e91e65411e30d86ea9a830db46a0501f80e201bc0358ed7203e08dc8234e9b82aa3a6a7cac15902b63e5247bc8f7043949d60118017025149ce1b4926f8f7a219a77bc22b1ded3a0e1f69002925316cc741487f89b621fc0e081c9110d21fe49481c310fd3aee1198ebaa4c309b415951f3a3e621e2810c06f00d649849378ec5a04208d4762526f80de01ac117823b1db54986037806b1e62419c116903c8f471a5c3d1525d8462) (ReplayFast.packedGroup 6 0xd403081c9123d24ae29b84490dba105420b809f12661a0412881830a6e112420b823f013e10041d68035039224aa4a0c3b7006a01844a052cd964a2ca4960c67f2539233e04f83ad119d4a5e36e809f12670f0400b805f25824ad2495c92b253a24ca94ad163259a4a52601cbd5180630145ce8c0718022dbc2ec9296a39b2bac57a8afb2462177c8e652cf83c6096a966c01d04b509be34286eb04de1912965c6970e154b26084812aa577161c8f0529584ee14dc8b186c5252a09bc7b952958dd6096c017812b2576065c94a516384ee144429b8415082e1b1404f8337030609443759163258f4ad401a844900be4b06158828ca577352c2ba8d46a52b346c2ba8d1ea2c7196c93642778a2214dc20a84170d8a08fc04f840104ea10e413b80b1015e458c94a86d711b24ad495385a90cce3dda953cb3b24224a9c59f5295813e1b1411f84010dd619ec34288d9256a2cec9089295167d4ad60c080dca5572c945949211254f19fc94a48cf919e00d294ec6bd252b181c94a52978c4220da94ac5831bb94a2e35d927d8d16364a936c06d00e2131a925d26d0d65458e28886c522c600bc0c1825a8cab180432a8583063a2b8a924c68b0d1e1a241808ad8a2c709c48b1863ea47f2b9c6f48b54a4632be490ec60715e9484636086bd15cd47ce86d8ad8a2c709c404f86450dae1c4431b91f322c5480e57d91cd0bc2281a8f9c1c9117d17fe35e85fea3e306c426351ed8d761af45aa51cd95f62be457a8afd2262160c6ca8600a2c700d435290f09ca312dc7284e198d2638623a4c1a70e9122862e988a0927b1b7c49e512b81da492288bc5db239942de07982ae9f33019c7cc4b6d81da2db26a6c1ad1a99359e14c8d669a4311746904bb784662eda72ec675216d099e3038e5c8087010c133488387da220a87cc1a92439434e34391eca02b117480a4dcb8a3e372a7bec7170c893dce30a864490a70a64429485181e22142426c0ef1099212e0d7884a907701a441d4eb7889a3df26d0c1b51ee536660da8eb69b2f06dc93e4d8b868620726c4c1bb14bd0636032818c8e63038439848e381261b1404b8d9918b2365c04a8d8b2512362488b8da10cda199447150cd8d8a1b1c0c580312306036c92d81b3019122e630888b88d3f1c4434f50c3809a480a473c0b500b2239a860c37b095142fe00e825497172e2c4284d9b8a2a19dc88d48e7803e01546f5841e91c716d42e888e291a31eec3ea843491970af417c48c78c0a239c30988df1b3620943eb80970122185446590bf086e0e4c46383970996234285fc6150a62232a85ec33b0e1142ee2eb81f30c1e385285cc02f0036081285bc32f066a0cdc3d7508d83b60892844c623210f00341e44d519b2a450a10ccd510431421633a85cca10719dc17e507da32601e238ccd510e3141ee23581bb0e0a15c283cc1d5242141b62b28daea0c31c4c385503980b604aa810d0af216a17dc8384e5d872e397280fc3eb08dd406635385870b8d405e88d826d225528f61cb839514793ffe0e8829d042934de07a8d369ffb121428a4fcd836a04b27e5c67912763e2e2c780349f131a2c8b186f69efb0dbc212840a9eef43c412d4cf386c233cc1ae4f7388c6143c2b84f2b821e48da78dc61705653c4e00f81229deb1a942e34ec1836e0d8a741c29301e643e273fc059016538ce8fd83c892c718342cb48a18d1a16048f886ac819b16d4918406180c20334450806b00c201b494a8ea4914301b41f58e8290db14f4254476988fe125a099c5210902125a030c06111420c3c03084cd23e604ca1bac6f721c2450a106c1d1247d0186066813306ea38cc73f83e900de01ac76f84d5019a04cc1ba8e331cfe0fa4227815301fe018426d819f01e2083490f886d12c6477c7858e450ed20a440e687278e4e1aca73fc15301fe01bc0358f2b1db611541b8819f243e1d5c94983d10b663cc2719ce3307c2009c00b8e7f099e0ef273fce33026610e40cb8375019a01ac73d83e91cfd3ade28781869d43196c2634273863e09ca699c19f1a6539060ff85a89c670dd478d4bf59d6e18b21bac0cd07da0fac099815300de38cc833837501d20fac01d80ff20422fd21bac37507d60fb4846827b1d8138ce1f583ed032e3e3a718c1971f1134ce0778e4492c31c4437548a180d6228494b8f00914303341f683eb216120be0cf87a781fe487a3acc1ad243d11be23783f107e64342237d0bd07ea43021bac0ff0eb108362b9846e819b3a84099815b01d2035c066807100de01b40118017032e063c10690611ffa3e2c80b819f0166061412e831106ea4664138903920f62dcc0e882971c610dd601180d7030a0c4403680711ffa01bc83090890f4e0dd4118924b0e5a42ec3c08f971c8241ea106cea100e201b41fa8fff1d420fd4038806f20c604cc75083f51142065c038820d1f191d664b083748b9f14dc222420d81ae008c0c385cf1d4204cc0668017016a02cc106919904e20fd41f88071105e34cc21c8759207641f404b822d1e2534ce1fa83f100e24302417c07108a211343ac84390a1e42fa3acc071219908360cf802301ae061418883f502b603a403887a70eb234cc106844d21991d663d380cd002e02d4059861d01ae008c0c38537033e061418883f102b603a4038806b0eb210e42878e33210a42fc3758231105e))) (q (ReplayFast.packedGroup 6 0x46497f8ec124694736128894101b2027c953848923994ba63508678a39b250495383290d8e0cdc06c823f26564732971c18701a200c492d51cd8a7a1a1c37587171bf24b8c9938401254e13948e649e78382279a8e6cdd925d24732995c2510a7a027c1d984a9021200d4994c3890b454c9e29e86870dd64c8e38b92d8a54f006c00f818701b6496a6c8c68b1b21376633e867f1691139629e83a909ca042425449418a7a121428a9323047e096c0f581dd1bb24a9c38b840112814a9e242853d0a2a4c8c12d81dd03d6376411f84010afa250695392d9258225026d2c7111b494c9638792caa647105420b86c50a7a1a1c04f833703061bac95a8485002e139438b891f00c207244a2491f80c2247a272c53d075212a42728122a56b060c128853d256a00d405783b508914c8619b86c701b23394385925b064a0d641c3838906f619e472c86e1015e1122955c02f04b5036601380d89b0f181c6c3523f861e36aa89ec69306861be206cc0d924b533ce35285d090cb14ec972460388761c446c0825b0066496c06d8cf288771194432426f887609bc30190bd8caa096a406d25b0ff70e243fbc37b0b4519560f581dd0b49180e11f840125561a0499086550c061fdc94e8ae316622d2c0bc8d830ff61ea418d834115e91fde5738b350fee05e43fd87a9247e48c232ac6812422213c3f887f7253a1954571817916611fde57393231669180e34092110e221a7c89e929d15c62d245988b4502f212042c2868d1b061fd43fb87fb101a206c3d482b70c060c6c568861f217944f65738b4716a62cd45a681790ba61a3489e532382f2360a990c7152633096c01992c7a4b6119431d486584b600cc92d48258d221884963882510360cec432482589021af42c28691258e2084412880d0ff20ad498c8d82a63f0eac8ed531d85f64c6e0d8810f030d484e232921324b54c660b99234a62f161c988531589b6049a989c2210b954c4634c85c6a61f136c1c380310d061b1c34d84c724260af40a84ddb8b0a377221dc26f087611946ed930d8db618ea27dc48109f54c2e3508ce4a61300d41629301891e19e27dcc69719c9376e232841301b6036419b86c7260a4b9431f8c5908023ee4138844904da1b1c19b8df9047e376c2d286730cce4c026edd303071a4b349848277058a48d40b98ddaa6132cd459f8b55090213ec89f84969f7309c4224838d04a2316404f8401006a061c1db83ad1f714bb633984c69f730a8c36383371bf208fc96692d9239a4bb419d836309da1aa40a384c708fe125c7dc87eea60f4a7458352ed84ee094411f9235247219dc15a866b098e04bc976530599ca1c449705301a6024c0e97f8362a6030b1491a810f098d4bfe247814d1bc14bf66f6883ea5ef19cc0a68118a5bf0534750c48f023135662a292b6887709bc92d838906f63a8421d827104da358c2d492f70db61b846ac92dea5f71be497ac61f0c754b7e11f840125bd356692d838707124bd43638c591ab20c9433c869925f318dc31d4d5984a248d491c866b0442356431d52f58d2e4bd297bd25b06f609c4224443b84de496c1bd83890b4610ea97ac6c725e910ee128826f24b6007c102843aa5eb19e4192870aa5e71b1c1ac92e288771004137925b004e3a8419b92eb051a10ec04f80af01ba4b9497981bd06760d6413b823f25ea4ba459a8b3f142e2d1c5a98b550a8a178495b52f384a20cdc363823f025e06dc91a923925c60ad413b92f325ea4bb694e8b4b16924bb456852f5a462480c57a52f395f22d4c56a8b5525db0d0c49352eb8e2a1912750c26f24b60dec1c486c7047e05cc1958ea104e209b46b185a925da4baa63acbed039231d2975c40125d64b62976d25b07120e1c34190f49d4309bc92d837b0712094419b8ea1051a168c97652f18c0e2fda977c6db0c894bb6973925a90131fc440452eb84ee376e6ed92e9a53a4b6a6fcc6831bf12efe08e8bbea5cf007c1024ddba462376c5774ea184de496c018818703620ca41958389070e0cdc3638c5908763a82972c7170af93a869718ea10dae19e4972863ea27b360c89e86aca5cb1a9431b52e38e221c2c970c65b0dd54b7e13b92de9bb72bc457a8d830b06376c3fb52dfa5b24a7496ecaf525b7072459d52d995f24b4e0e48b3e9d433a84375426f8a6e09bc6d7485d90ba450a963c5850c42180a94ac1dd0b51458e1d6844890cb219437c4fc1876e3ef60fe85a890cf0eac1ff426f90ce09ba467cfb71f821bd47de48678e2e14dc2be42778cfa1a04595426f82e609dc467826f22c6100411f92a715e62cfc570823f0e221c545a18b4106821a2c18d87a910ce1be43108b3d0b0e4b4a8b1c25103061b7429b8415082e027c46c92c684df233c29b86c522c609bc200823f254d389e0328e26919f09dc46792949bbb1af46ee52bb8cce4aea96bc6bb0f7e4b5641f91308cab1b343dd87a910361952462c061118936566ca91eea52f1a2c87650f58d3619e2467c5110802233c94b90f5047e4b3294bc8cf0a224a5c87ad0f50cce4b4e969863f1cce1692969c6dd0c7246c414652d1907e1ab287ad0f504b5270e0e189c2a52f100411f868112664a744a0c1c915e924ce0e48af892570ff40b848cf8a6e112420a8417013e060c128892b119e250494b492b84a2060c29b8449082e027c49583ab076e) (q (ReplayFast.packedGroup 6 0x29fc32a86850d7a1a0436384010f76206c8c68daf0a220c8c9ad92e315194d6e2c286210bf5463636386eb22231c5c87dc1c91511195630586091505142e32a9341004e1004888935b0db61ba4285833122360cec33a82bd26aa1a049ae86bd16962d245458ad121f61a4c3df8b4510c24634988535da5ea4c9a9add111004e1b1c2008c6b26874d5435e86810f8e4c9c3eb861f26860e5c21b80a715224d2638a863aa6872c746e68df8a22319549a080270622100488886e90a160cc488d833b0cd619d49aa934318ea07de34081f725394d0e35e868116962a2c34587bf21f621845a293430df14446013911098eb1a0458f8c75264e4d0e30f85c6a22310049a0911126aa0c44635934303ef0e5c2c186bd0d021f1c3cc93270fae1f0c14d843704ce258c05380a503a638e42f081f6a68731ac200868115da4c9c30f863b0e2e4cf60e48b1498d72bd40e492e51675195632a8c6b259b14c45884c6b8a5e19562008027047e4cf432a934925992ae69a1933f253a187c2bf930726222d22555cab90c1e18345554ab99572184463553598c16182455353578e2a4d461598dfea693009c99e865508024d0411f9110a17f1a0485f533d805e0952888d1ed0d024cf485fca8f168e2c6c3088397014e1f1c3eb84368cab42fc32a80331c830e241bd8e408cab106c32a9110a67b1a049a452fda67a18fa013c0270a564bf4013851d25ca2c8a97ec52f004d315e297852b0a6231423fbc057016914262988c56804f0cdc363809f04de14243fb87151bf2142c198911b0cea0b0c15e92fd06c63ee420d802724ee191297ec0cf01b6106c00f837b016a0a2c2d182048fef1fdc9ab91ef95de072459147f7a6ae1fdc96c4be185460a123fbd3570fed24ce41f881f0bf6187c5b247f79266142419b87110d3e09bc9a88be10d0a33cc285911b0cd619d467287f708352f865f08afb15ea2bb457b83970ba64bf48f753518d3e4d449a9c1c916814d4635e868103922cf458a868d26a12b4e5688ad3268b174c8f7493384de24cc9a98b3f24da1a143408b4716a62d5458d860d268a4b5a5f0c6090c0e2f829a9d35326af14cc97253558c12181c58b5353926609bc35e868116822d0c58a868b26a318246c94933926609bc0e48afb15fa2bb4304868b0d7a1a046c9534f8c422bda96acded25a931d658b8b190bff188499345098a121a14936826f26a217fc9aa8c7504a24d3c9a8823f26a54d5613782510a124d442ff868524da08fc36d9201269a31d49a9c40104ee2c446ed8b26a6a31c54322826d0b4a47f431d45ff8a1217fc342926d25b14d3e9a68f69006209b46ff841a97cb2f940e48c66a69b161c2d285a303fa0dec888841a8bff10041379341047e094428485ff26991fee3fd841aa69b09bc284868524da4c4e58a930383922bb2936c7170a6633ca6ffc4650c8117fe30486811bb617fc9368dff0c3e4c4a936c6090d02376c2ff861f203237fe35e86810f8e1fb46ee8653169e37fc95352018926060c28a4509847e09bc19b84012606142490048a1872e2282900c69f259a49b4340930725822c6c5a683970c1a2282284c7110d8e1a0c34b92cb1bf21c1c192850924014d2e1ab86a30e154c1e58b8b471bb62d125f1cbe3039231926edc6091bb537ce6f9849ca60708fc13783370d8e10048f692cd0d024d2c6fc853309ae4c0c26d92cd25b21a04983929d0f8e2c5c8fa87ed072212729a5c40104de08fc93692cd0d0247b49a09349168e2d5458d868b0c1a364a9a4d343267e4a7430f857f0b0a3bd45a253478d8e0af47175345968e178450b5343a60e17fa9a0c38108c2106a99fcddd260f18249608b16a6074c1c585526d96924b045a951f188ca18da137c33704de49b462c91f104de0cdc93693030db6036431d933d813e11947164cb1830e32c2961c6070f7d47c606d925b070e4b0c8f8533b82e613fa99ccb21164a2bbc5668b2316562ca459685450c0e0d0c41c53378c3e4c9a99ac2bd06aa0cb2981d26d2606036c92d8387066e09bc62c9335258706cc0db92c322354cd619b80db24b60e1c62c91f1865a0cc433591f0a6070cdc13793030662446c33182bd19e61c441b153038d8e0cdc137926d18b2061c01882c524b60cb49829302928b01844a25329a4ee4ca40fd8284a4db09bc29b83371b3606049368511266a01b40389337065a37841b15337866e14dc6cd807100da14449615335813e09bc20a8537066e366c0c08e2ca6671af42c186072663443c2cc532f95fa48c496b8afaa65349dc01a80b1051149b619b8537082a09bc04f92f30e2233cc330865b24da38b2993c6bd0b06181c8fc4e2da4ee38b406e531991b6072446052e9a652496a971c58725571a9433c4dad819e4b8a679c6c71b5929ae13791cd217a09bc535843a98071b0c974443b8a7a4b9421d4a6b899a09ba301c5e50bb229aa21dc941239a132c30192ab08764b3c99680d918b214f411f84010906133c86081e903d633cc98c86cf21a64b649608c0313cf07244f352a78cfa37742bf85a2a39b094404f894101b24cb424491cca183027c01a8123218147364a091cd0a7a094434386c7066e1bac388932d01b231642679327254d4cb629e83b5265702c422452a782464a9a993cc5900620b1497f925b246a036c1b152a7813e12a41bd8035058a) (ReplayFast.packedGroup 6 0x99c30a86130c2e0c8e29791ed217d0b463e787ca84cf1af401386130dca100413382d118d64e0429786150d7a1a043028aed0f3249940e48b1521b6134c58e42d184ce1af401386150c261004168832315964e04568432384ce1af4013840106464e0435386152682184c200852f18ea47f428843238c261b9463542d19416099e01386170c2a4d0430988c70c0a0c442008a8b15062a4c9ba8397064629fc3498a8b15060e5c29685830d7a1a041a187bf267e1e643e386fb264e1e7414d87c30fae117c30f8267086e10cc2e58e3901ce082c3c4921705a1282e35e80270c2a184c20093850802009c9c186bd0c2a184c30285850bf6208440d87c3270e42ec9c08a0aa70f1a0458b852d0f754e0e30a86130d7a4e0c310938596324e045a253838d7a2c7c5a593818a5a46329bac6150c26185c36f86c708022a2c5418a7b072e0af419186a70a2211948fe89fb88360e1c33c45118d4e18549a086170b8e0e2420d80d1056618fa191c6170c262a2c2c18615150618148e88a8d0bf620843e189630bae27ea013d3750a220c8c29b8da70c3e1c4434f80270d8e10045428b29164e182c2c285fb10421f0c9c1938116494e0e34f8b27217628329bac511064614dc38886c726ea4e0634283218dd61a8483683210e154dd62888323004e4dd292bc5810d1a495a6d3c7110d8e360438386690cb6369c28a53758a6e1c449a5869f0d8e4dd45a38ad5169a4e049658df9064241b29c0c5810d2a2a3c3078b530ba643b40f98a16a6eb14bc34087110d3e10049ba86ab0d2e1c1c30f937d26ff4c9c9b7537d8c0e182c54553758a5e1c449a5869f26ea182c35e86810f7e1e6441f87c315a62d245a790bb14312b4e86d8ad2a5b71af4297868125b62bec57a923115ee4dee3df883f26894b6e340852f0c76187c99392daa6eb1af45488a8b151a29ec30393729ba716ac2d283b71ba51446191853725ca1442558c1c915612fa62958be88a2314448f7476996862d5c29387688a230c8c29b92e50a214d6615e86a705f927ae0e089ea8a234d642888af315f64dc60e184db133114468f686c7004e0c8c29b9359013e4804288852f0d0a1a0420b840126ba43ec0e48b41167e236430587c70f761fb440d935b167a3da434c91db071a0edc24b803508fe44329aec1c916854d6604f86c7004e0c8c29b92010a223474297868126b21da487d81c9167e2c1430592d70bca28423b4d1ed0d0a1a043638a9316aa2c3c30587c70f3239543f69265057a45345a885870d4e168c33c838d0ed134761d584490b46490c33a886700e234729acc52f0d0210048f68afd14fe2be430587bb25ae206c9ad8af7263e2bac2f28a06a2d31aa48b44d1d8d0a0eac22485a30b5619cc33380571a39449634091249cab1a0456c8b430d1e149c6c94d9b81ee18fa288c323004e47b42888a8f16aa2d1c3078d9b0a6e2be40e4857d167d366e340852f0e2a49f45a94511a3da14446cd8e550a5e1a04200935c9cab100457a93750a5e1a045a58a8b15a2182c3df886125ea44f26cdd1ed0a5e1a0438b87151b362b1c9188e5515f5366e297868126e2181c3cc926526a6072486d8ace8a2347b429784010a22366c9ac8af4a69f4d3c57e4d9b88024dd46cd537983924dde0e089a2a3a3474454953758a5e4d628b1cb430c422cf26cdc52f0d0210045a58a8b0c161eec40d935b168a1a9c6cd8b490d6e0c0c72cc1c11349366e35593748a2347b429786810e2a144457e923124fa2bea288c7150e2e14bc34085372402105420b809f08024dd4303929d264e1e6411f87c31b3614449a986dd057a08fc99a86070e2e1b5c36381c9168623643108e59167a1a9c33c858f006a02b42249163071a2c142ef91e6a6eb14bc9b8c68116962d24545868b0c16364a9b3c6970e0d47e630f91f88647009c191871117de4dc49a5869f08022a145888b29164a2c9c566860b0a621af433f937326ce2caa9b9c6950cfe174c35753718646009c34f840126e21f4e2978b1b151e2aac5a38b4d072e029c2c084370fa61f0c4b185d30baa2d4c26b8b0aa6e31c449a5869f062210040fb850b0a5e1a0434f871126b24dbe35e8b45169216143dd869710361c1c30f85faa6db2c7458b93678d2e4cdc38341f78a161af429786810f7e20fc96681f721b62b42966cb19268a2c5a450ca8b150622845464323864631e629792cc97df39048ce841a86470c8c59483232682009c20093671c82106c232936126922fbc35e8655164e09dc9b14befa33a2fbc38b81c918f14d9e191802708024d049b38b25165619fc993871525e94dae33e8d92a6d3187c151863ea6cf19f428586bd150a2c4459280a70b064c9c3e387990c3e1f5c3e1843723ba0e34580863f07fe4d9607c82b2a31b0e5c30486810f8e1e6494e87d70f8610dc13282668647009c1918681080247b458d8a8f0c2242fc36687c71c821e3420d846523194d8e3dd881b26b5366e36d86dd1b354d867b485cb203245b29afc1ef1ed14d5e0689356a6b31a049ae450b8c0e4d62191c0270646142a986d35315f50c8e720841b08ca195435e868106461b343e3878d231b4c348ce86dd23190c8e720841b08ca4c341914e418066007c720519d81a24d428c6c7d70d0a1b1c20086eb0e2e4c4c0538437071a168c2d591fd03de467431f43239526)))) (q (q (ReplayFast.packedGroup 6 0x5dc59480270a4e2b5430a85ff141609ba450c2a70f7117fe56a86150a4e1c5434188ef19e509be0bb8ad50c2a149c0138b210a4a09bc592867f18b210049ab925b071217fc99b93108bff05dc2938ad50c2a1c540138b210a4a09bc9ab8b250c0e19fc3558401164e17fc4508c828bff19fc20085ff165931ae310935b23123daa5a7c61326912b5601387b70a4e036c20f8c59261d2a2e54582548f3b1e74169820b0b9524ce6a8935a904b0af419a47f9813e036c209803506c60b1419646f78c0e397c8f3452782ee009c59585270e2e1bdc3fc81770e2e4d2c566869f164e009c590882510ca2c42412c6070d7a148c9b946f78a4e1c5c0bb80270dee2c9430988250ed11bde29388650ded231e303935b0ba6365237bc177165a009c29382771642316420087b7083e2c4406d846500620e1c1c485230bfe2c9c37b86a5118d1bde35385c68a4f05dc59580270802149c388869f164e1bdc3fccd1d16491bde2c2860712664d12293c02702ee2c84591851f18b2100459685450dee184c3fc826f1c822a1492d860b08ca149a3fcc61318b210043db8b1108ca1824293d3610a4e2c9a37bc1771646009c5908b2d0a8a2cac345851f04ee1af42008b250c0e1bec94e93390f8e0cec11f82bd0ff24cec19a4527a6b6462437b4177804e05dc3888d1d02ee1c440138c5919622d3c432802702ee1a7c388934b18d62d3c63a852715a937fe30787be95ab2cd45a38a8f16a62d3456a86bf0c1e4dca68ec6130ed20cdc63a87b7083e036c6728dff00620e241bd866b030e405c2d44c6b98d6219468e4dada322205268ec177004e1edc232878518d51da6309876898d731ac30981770e22009c5a78c750ed131ae0bb8711004e31646358cb1a5963ee41ac930f24b5320e92d837b0066185438880d9013e360438383590cd6095406e8dad0c82446c07b86e9089131d630a8711004e0364363809f066e23bc679930525e6196c9908e2c98d705dc5a786150e221a7c20092da969f05dc013930b0f6d2cfe88791e69573200c3e54177804e05dc37386170c2a2ae2565c2210ba12ae63db80db083e00c4019825503ed2a2e2c592948a4f14842938c829417390492d8465269123be28e826e904b1a1438b833719e614ec3db841f01b637fc018838906f607dc13685a88def188434886f68fab120489247d383e643b23e1c2b506590c8e2908527165d0656290852d0a4e31720bbc02702ee06541918e4124b64c8c8ce432382ee009c0ca852f0d02100459a91ed16aa2d1c54783230c1e213c3f884fb10ca2cfa0cac1770a5e009c19b826f0f6e107c06d803107120dec0fb81950b5209b49918dfe832b100401381770a5e09bc5aa86bb0a5e1a0459a8b1b168e120430683970f32213c3dd87e90fe21f5424d8d83032a10da3b4ce41233a496a219c2bd22364cd40c342bb8dba4d42133c7170c7507d608e89ac82ef14bc013817703ea09bc35e852f0d0210044128799109e1fa43f8880704ce282c993861f0c761c5c38a8b4116ae13ec59b426798b21004720925b08ca4d5c9b08b5726b62d3a0fac7b7083e00c423280db0a5e1a0462c86c70802099c0fa85930fa608fc0fb86e9066e4d0a0fac7b7083e0aec23286bd18b2100442781f5100e10ca15dce4126ae2d220fac41f006200cc3db846501b63164200833703ee08fc55c8ddb26924d345a741778d7a14bc340802718b20c4420087690c0e2a2c137929d264e213c11f861f0fe205dc0fa838f05762bc427d863b0e2e2bca15dc52f0d02213c3f8863b0dba1c5c15d438f8cd619d42e342bb847e446c0b98d830483072459741f59672360c31d81730dba1c5c88d82bd1ca905de29786070d7a1a0442788070fe24c9c8e8817726b62ccc27d8b3d0e2e4bd20bbc52f0d024a7412086070d7a213c3f887990f8602542c18b3911de2d442408d830d1a174c9b990ef02ee4ccc8f382bb03ea0e3c00a4a8b88021edc20f80db08ca00c43e9823f1b9a07da3e9c52f258107de0c381f68ed31af42978681004e316420087d304de20943cc884f0fd21fc44038a0b1c82496c232919d26c21c5c3b4935b166613ec59e47699c82496c8ce87170db61aac62c86c7013e1da472a92ff1a39282e2978b311696120427d8b3b09aa47d424c48258c164df453f8e4124b644448ce47d3880231643db80db08ca107c01882670a5e107c1bd83890b461af4340927d169510ce58f8b1726b64d8458c4267830e1a0430493550caa2c7c5899361066e2c64412823f03ef32c41984027804e181436c86df0dca184c30a81f704ce4d2c2198b290d3e1af45888b25164e2b34595853126e5144630f863e84cf009c30b861503ee184c3028a8523da2c445968b250a62029c1338b2b0c262c9433f8b290c2a2c449a0860508021eec99387d50c3e188421b8b27071a0e4c580863f09d6172c28883ff01f24932133c67f162214c434587bf107e384450641f7804e185430986170802099c34f81f70fa5231e26384d502a110ce363869725963ee4383841b23fa0e1c28a83270cf107de0138267080214bc35e86d90d3e1a0430a86130c2e181421987bf107e07dc8c692cd26d907de297934b0d020c440fb936e886714bc34f86810c26185c36c860508662a4434b87071143187c9bf44338c2e184c30a869f0c0a2282133c0270802) (q (ReplayFast.packedGroup 6 0x295c2ec85db147d295e61585e514ad2e1e347868d170d2d463468b509aa331bc1964d1d8d161a3c3468b9290131afc35e8b348af3147c2bc880909fd32c633e924a9917184458d4c89865e0cc404e8c6e9907026c04e833098eb120c6014c6f85860b1401a4c678d7e1af46444c61909e1fc487349618d0a184c4b04bef87662cce1bd841a95871a1436382c30b1619e2557cac30c12182c5574ac3958618446374ad38c2637e2565d2730df125162c58587245524ce30c931e8ff344340ff47d58d761afc64547c3857a0d5c197479d8d7e1f523b4c37b083d10de387936681b3009c3ce80d9086e1da23cec0270a6a4b943b4c0a725b1166630b8cf28877184c2d541f78d8e10ea053c027099a009c05380d903ee10de29c84e1086e107c0198031003e0e1c86041f783ee4c32272c1c915f510ce353858f0cf10ea664d81c9182507de05383a90f6e4c2c0fb42bb8bc228520fbc0270f3a029c1d482bb03ee160c3038337083e00c43db80db0cfa100454587c283ef029c62c83a90f6e119420f8031057610cc19b80db03ee139430b841f06f600c40198599269a4b722ccc23f0cfa1004983823f0c2e100495344338c2e1004365894515961a2c9b089330b310aee05382bb075319f405386bd004e1a1c30a853d086e0ea4388869f269633cc3b48a8b26fa1efc41f8ad28753029c219802f0066496c06d83a9066e09440fb47638c860cb22cccb3d0a3e2cca219c027013e029c06c861507524cb4244853d066e10dc54591cd17de164c2cc84a908661fe492d80310ec52fbe96e86150a7a027c06c932d09120cdc1d984a908661fe49744433857a10cc084911a95ab095488d4acb9662147c59d43a9804e029c21b86bd07524df496e8a8b0cfa1e649328d930d661a2c2ef8a8d89962c3a545c52b0a4a2cba4a2c9450a3e14a46304a6b8dca18ea4a2cc690a4632124a0c5df145d1f1e35383628f8707dc11f8ddc8d5f19f4357479d8a724b923b1c4cf21810aee20f80330f6e095401880db01a207dc37382ba8b330cdc30a837b0872496c14580db217207da21dc2bd21a510de29e92e4875314f430a87690766390436e844924b6034406d8a8b0166006c0fb40a7814e10ec01343218a562ff2053c321004e029c21b84850a6a0ecc3eb851507521b2c309840125ca14ac59e879d0b0a20fc40f935b0bf62d0c30f8da6886f009c29a920125ca4d0430984010b3239045f7841b0e2211943e19361086d166630985350d0e100467985990e221f0c21bc68b0d9614c4295893318c5029e1908027014e10dc35e867d0f8e1d8c1d984850a6a12a408d85150c2605cc0cc80a1089122fe33e927c8f3b2cf48a68b04886f0c84053860b086e105420b8613004e121429a85150302480404f88bf14fe29ac19b9328886f029c190860b004e0ecc3eb84850a6a12a408d85150752184c0b984370f3a2a023ebc61323b51e763058a8d229a20fc0e48761151206640509100886f009c24285350a2a0ea420a84170c260604900809f066e25044629328814f009c242853524021454972867d064205cc2728437014d16663098598814f184c35e868708021f1c42787630fae201c0538cf30e222bf49ad859915ed10de35e84010f8e213c3b187d7100e1e740e484368f3b184c343840119e61c440e48b4326b62cf42cccf6903f64d32288c58b03f61692272c60926250c860138321087714d457d92e526a50c8621d84e5004e14d428886cb0a561e7424285350a2a0ea430a92e50a6a1a1c3638a89160a177c2cc8321168516662c19131107e203c2cc81f31421144697288e686431c4419044e588764df401384850a6a145420085110c2a25141d48aeb15ea177c33e93270c3e369c99743a98c2a0ea427284a900aa11224a2c6150cfa14d435e84010f3249940e4879d264e187c6d392e51b7e2d0a3cec4c9167514469be867d02e61af420092e50f8e1d8c3eb84370392029e57680a714fd10de5448b15014f029c21b8199071a046c254443b8876185c013868724da4c3221dc79d004e14d42428515087614ac20a84170c2e1a1c93683370302121404f8511256a49dc97e4511802e13944a2443b8f3a185c0138535090a14540c0843b082a185c29a868719e61c4419b809f0a2222fc9188afd15ea49dc3458583050a07bc8c28a068a23185c343867d082a49b404f84010392236459d92770a224c9a505c5310a56319a477c4650c7d231e295853117bd1f0e295853118d11e7630b80270d0e49b498680270d0e185c93688e70a6a33cc38885271bb2121428a8181118e1e7457a9341066e100499392c10c3e4d3c11f8363065a19ac33a82c315951e7634586870c2e49b44739355268214d46798711066e060435e840103922cec567834326e61efc99392c1167a187c11f879d06c61f0a463c0270d0e185c93688e71bb223bc46348e78a5614c458a48c7857a009c343861724da14d467987110a4e4d5419b9201090a1b1c04f8401117e2bd44638af70d4e4d1c33c841b0b1e034401a88e70fea0a2c11f920291df0af430b80270a6a1a1c679871124da0cdc90084850d8e027c20081c911b22cec99392c122c608fc35393470cf2106c2c780d1006a239c14587f58a6a12142ffc05f00b612a2293d35d15f909be2a287f510c6372c8a581731ba905de3098e40804f) (ReplayFast.packedGroup 6 0x41b24fecaa713f92aa62268476954f4e7455685db0bc217945548aa7153e49061ec86a50b0e1f5c9208dcaa73b27f426684d7273949061d892410b994e7654f85dd0bc62aa49ce8aa6a83b14bca0dc11d093950662c683db0b99505e2318418a82b14943df524b8cfa14c4925541380be4e4aa08c06d1912043c01a540f8b6a16c4854401586de012c00a42a580c60a923d3c1ad0f4d503622a837107913d760d6813a9eab3d7473582351ea93ff629a8ffca81703ac03d54098e6601e2a03c69b12693fae7f581591e05501615b82d2a80705cc41554018916159426353ff8cea199c17e53fd856e0cf416953fb80e201bc03686a7278619d418053f98c260ebc8ed53f78c2e1b7431c828ca47343c491c53058b86088a895c44f225542de14a90b69acf069c6b3482f82aa20ba8f3c60726094626303918892c31b0c4b04fc18c3a3f02072c60723cd010e07280429d3714cc74d45118c3614429fac6bb1791476662c80c88263019409844f98d7e13e242cc2a110b13c2e0338f0aa11701948ec48578126215a221c0652115110622186e508814fce1f8803f00f134f60ac912b07d6444c4188011000634f29f8c093233d4fbe02891489bff19fc6ff4df38d0237ca9f6c7131b514fae2918798a7c31c4c29993e0a7d3013c04253e78c2646f29f2c63301b94f8e2af8ce4a7c3155c2be53df8a8a20729eec05301114f6e04d809f0a314f660a682fca7af4db49ba53d58cee377a9e9c3dd27a318c477a53cf8b120e9c2d153cd8b5616942c483bc8f3b14843ce4bd997ae18845ec53cb8cea199c17d53c98b8219e29e3c3410f7126be1a089aea78b06ec1b053c38d4e1732609c25b05112e8e353848917452e5e5cb8c12a783162c62853bf857a453a860c6a921814ef65918133165d4eee12d828a84d3090c1344f958bb62f5a74dc5551b5d3a1e7ca8e9b1d0d4ee62f2924aa47b48f43a84bc98d821af45e453b78ae2131a980c3a7090e12a2850c6a52601423e04d809d223522ce84790a10dea429243acef30c7d01d643a889100ea22ca9c9c09f27254ed60dd832ea7671b7431e53a58d8a4e929d8c34106314ebe0998af082d305a418753ad81960aca9d5c41b0b1237da9d4c2f910be0c3a9d3c5e50bb229d29d2d36d23d7122c8f553a3826e145a9d0c17708354e7e1218316a73b184c3eb8f6b1ed14e6e779863ca733017c2d153979de60aca888c67503be44429cac1b1021e05426bac02f1ae94e4e1bd8034a5af19f496b5391883e16241bd85a8a71f487c9c6c0090c454e2e93880c898d71824635538985f2059c18053878446453a5e5c46707bd2e5e5e5833d172d4e16914863ea2b71a2c8ad8dbea4bb1aa472a4c498d4e2e8e9b6867896cf2d9c5d14a2b86822d6250fcc490bb6292250eca2b143a287a115c22b1d7a497480e538387d20fd477e538189564dfe259910ca6eb1aa49804d938cfa34746c9536d857e4db2996c06f26594dce16f8678a6df12ec25786789de7034431b422b84563bca9b6c2c1006928ae1a183491455454e8a980c8a21f1a2c88743758d160dd29b3c64b092d4d86187841ca6bf176c53b4ba397460d245ba4c8598d21014642534fa69e2be264bc621192d08ae11b822b1da14d5e78290810462415a9aac6a9091e0b0433c5351942a4d362ec8a08a29f1aa48a75349828e0bda9a3cde509d94d0e1a08316937b0cf44de4ef3a08a4974779533f858e24ea5b3c34306822d9a99dc14f1bc14ce6085810d0cf142ee85d86b6a66f11ac23492fea6434c8482282351de54cd649a93339132176c497532f94ce0844649532d80da035c1b082f6a65315740a784c6a6471ab48988b50a64308cc11e8ed0a63f124420d4413a20a358c209910aa6270e5459f53118d4a1722987c5df0bc22822985c0cf06c54c1e18782fca60b160c2fd52fb8d16218497d52fd86ae1e82979c35719a14ba635385c8a5b70d0c1b452b5872e4ad296cc55b0d3d4b3618286b6a17f42fc42752cb8a824b9295ac39518414a9e1cb8395182d318635e852318c14a7635286791f1716347c552958bc229a293ec3a3095149ce32b84fc8edb1f8c3b647d38b06181c3e9526d81e2108242ec68b10b91f4e2f087d2a49b054c18652318c2a1122901c60f0c0e2b028e8c0f308ed4736388870aa37b1c448de47098e221c22510c5e1144146fe2e985e114c9450638891409b0f207c2008d868ec70af43b188ca9d170c143d14a179d16285a8cec2c515a9464618186b6a31b18546fc51898b0617f2875c6c721d62b5259fc6bd167d46163c68816a2d307cc4bc5163872a04ca555c2110b6d0a1e03882868a17142c555515d8cfe4cca8a3c055025144462d1805f03fd443e8a190e10df144062468c02a1df19f494550e788c61eda860c48d0cf142fe3f884fc98bf1afc35e8c5ea17713ac1824fb98742168a7b5c05f1cbf45741de4e5586c60cba653c6bb0d7a329a720c48b0cf138b6231841a9c2318cc31d4dd58d4a46fa2d3c5870b4d372e3098f6898a3184c2d24195832a31426e4c68f1b9204ca645c61326bd202e40591428cab19546458a8e9b4f1204408485f828e217a6cac48121cd31c600e80330779314662885290a3e313a628cc510a4631c2632c68522d11f5635e87d4956b12048a34aa5956a18243058aa4956b31943088ab494af))) (q (ReplayFast.packedGroup 6 0x34c2088675211e0d82208c02b0b9a501433c4373813e026c29985190cd219cc2e68eb11e521c5c35b89691156178c4a541318b5a39dc09884b506963d8c277809f1d460dc422a80991cd600b400c809b09160f446b787c5078634549598e9e86973b8c73b80d501a600b400c857106e6132426883c11106252a098c0a51dc6027c04e809b02623ab47758e991dde13dc208413182623b8c05280d306960d8c04f82e31dfd0d2e77180a51cee0d2c208c0d306c6027c04d86a705c60bbc9e186730a3638044af434b86e211542d680d301360f443e5918f06c60b2417790791d5613dc76e41319cee04c47534245894e0f02098c09f1d460dc404d8e9508b613dc04c8e6b0b5a0914208840b084610b409893171d3d091622d905b0fa104c604f8ea3013239ac0168019084610b474f83bf09c60f0a052cee30b5a39dc04f8099011e027404d88ed1212244c48e8245026235740528e6b1d323a9c751829908b60dc4752824780d2039c1a541319212244c48e824501aa00b49c580d3013e026400c809d01360dcc7b1883b1c7239c47758247026e14dc26b83c302623bb2123c09d013e3bac04c8e71005a006427383c1048e3b9a71cc5ad05320c4c71c42478882220c1234e398136027c759837108aa01a404783d11d6a4a4ca1d483b86e63d8c06a802d2716034c010809f0032026c41d81370dd214dc26b8c890786220c485483b9ec6027c0168019013a026c27385330782146433b8883066a242a1b9c0d501a6134c2b840a59212244c48e8245035616b4034809f0132023c04e80a51e5a39f4777845505320dcc26fd1fb01c647fa1b9c09f1e5a0dc422a83d0814b16b404f802d0032027404d845b014a3acc775831305320dcc1e883cf06da0f8478c838b899a0f021b9c09b013e3acc080809d1dd6026473c87c50f92481c8898e390eb23b0c1c58153106502962d68099013620ec3e291b706e602947368313020243e21b9c83b0f921f34889845b0356027404d8ead020213dc42d83730692154a052c5ad107647ec22d81ab00d2023c04d8299014a47fc0738eb4848b16b404f8099011e027404d8e731e1a3abc77282451d3a02947884245813e3c3404c8e73005a006412284e709be0f044418f090882091e216893e848b027c78680991ce60354016938b01a6006404d81370ae214dc7b184d707863c3c098c883085224fa052c1a502020dc422a84f71a9a20ec86b87c50f9246dc68a911321f2102c90f8245048e028c052813092271a6470049098d32380404d809d104a0c0ca3688f128de245444b887d1212178c48584e70396244aa37c341118551b604c8e73005200640cb81231d113b8e77187a0a38b027404d833706613b8e8e287a312e6027c04e8ee31dfe18bc2fb8f0686e7027404d8ead1dde20ec1b990f8a38b18bc01591c50b953ac606982e106c539de04d8eb10132064473b544792d2175c4555317805a00644ab83c3080a3d8c4af4f29805a00648b9944707fd3c86245851a9daf3ca42d88ed69dd30274774809f1e423ca42fb8973262e25b26e9c6191ba551ae37486dd0dce0eac22485ab23323dcaa34c03300620b1aa33c6bd0c12519629887be976714ac2978bb2a85700c42488d6f2856144a203c6c3080d2fc6295852517e1518e19b946104a23542a30c035030632227dec61b07723ef28c2c28b01ee02d25b2c56516c9166e67794611cb509ae307826b230a166aa2bc3f307ea0fb471b94571c851976370865d026e026c06e546187d63922a2fc3071c3d517621c8d6aa8b7284459d81f3151151660cb8d0ea8af017ca27545588720f0a9f9c0ed27e5514e06c8512967f181c59f54518ada3392a27c6850d0e25428bdc0f322f5513626384cb2451456634986bb06924562555c6951555512e82b8fed059a425aa24c6c10f7114361c3850d24b54b466b78fcd9f9a144a878d0f104a93fde30f8ff69bdb37b49684bbd803a2ef2a02c2e904414f5e3d193d70962172a9ebc2e124414ed630b91bca5ab186c8af50498c361692819d3d700693b26350856f0e151ca61a4868f0bb63b243949130a04b0e44296860d0bbe4b5277bc1b527693b261089404846f08dc77b8ec8846f08dc118822d206508de81282372091511e1e184dd077d1ad635a830e81d7018c075828f02b9511625792209ac3076c6b054438a8a15daa20c1890b5550fe9c5837b01910c5e1a482b7062d3d9630c85aa821b042408685149ec3065c7b24f5b832e063c7b04c0da12216cc825421b853a086a5cfc5b327392dc66068b9f06922dc21b7c03f06de10b47ad943d81c201eaa1dc1a101e21d2a9fec69504224ff2867d0cf047208bc82250cfa05608cc80e50658d0214bc3df505fa19e417c2d79064a19f16cc2d890ce9f3f3cf40c88f9e9ecb063c7b24fad9ea206447d64b4983e62d228d1d1a301b950e611e807ea86f00f403c5435844e088c1739150a86743c412951a185264682a18c37108aa0f2aa17c03900f150b615b8318a85706d40c254299f260564740517b852a45ec85b533f806600c499f542782aa3d0aa12c051040a07fca11c61b0b4550860f18220a83f013c094539d9afa0f2c5ffc00d00260dda4f7c9ef17fe070c4e549ef839207044f746298c1618a255cc5af07a22ae431442d780ca019c16b4aad8a66155c28a4aa78a6a) (q (ReplayFast.packedGroup 6 0x27c04c809b04b2332404f8099013609647d444eb921e2434202891889c7008444885e10bb622d46e588b689bf07fc6e5446f92aa22e44fe41258e22023a05cc09f01320eac220408f8c2a18ea010c02111d901d636280d501a6027c04d93a2804300840168029003200ac03a84d7245501d626d84cd0d32380423780190052049446988fd09be032c04280d30042027c04c808f01360c14164807505660dcc25c84b10d3e0d846ae84e301d202e479b8f4b1e9e3d14723815908ae099614c908a8173034c1b0809b13de06447d288c301720d0443e4075860a0064014812511a623f426f80cb010a1d0401080990056026c03a8205095a319416e8893254208d411e8fb280eb006406580850132027414184e300ea099427544e38132026c95044df87b20082132c26504c23eba237c4d311d90ebe33f9326848f05647f3412982ae3eda05cc07302b650a2052c3ed08dd008605280b9019602640148019013a00ac04d88ed00421a7409482350c72137c8c08f1b0e2a37e414586b7040a0c0c0918247075e234c7cf43af825208d4010869d019618e426f91810e2a1adc18180b9003200a40918f1b1bf200ac04e8099051608141238fa10696493c1d7809b1ec6138c3e8817907da250a123c0190052048c1a5809f0132023c015809b04460b9417085ad0fae128c46988bd11fa45dc79c8fa91f4a3eac7d38f9308aa0dc40d58299048d137e094802101960acc11d823d00c6027c04c808f00320274015809b03fe137c8159031200e40bc7b7902904460b94170845506e20fb407085ad1fba40b41e581a505321c8a31cc0210d3a1b7435b83030c72230a32ed17f1f3918e600c80290246026404d87d107da070426b88808253008434e8e01060621cc0e0889a8043034c948802111362254094863906c622c41a18f668c734a4401081290132026c34b870f217622741f687d0825305b41824021846a4a4401080d301aa032c8d1809901360c140b6812889bf032c00c802b056607fc24fc235047a08ec80d44118132006404e802b05061974102434b857a423a098c0d5013a026c15e81370c6e4ecc88d40a5814a04c4476869d08221c5435b8303069624c40e0888a8697006401481230056088c1a543af922e225c2ee84d712150dce04e809b057a0cca1a5c09901364a7c49487d082533e840c78f9e814b029409890190b0e4f0c1b9834b11da406431c87d70b0e4f0c35385ad01aa027c04c808f005a00a400c809d01361adc18182e105ba4e2c632849f0252234c7448e691d0a3a347478e811d22069c14c845506e2091a1b9c34b0d4e0264014809d0136184c3eb8dcb11f20a2436e86d511da1adc8bc830305ba319424f88d325410d2e1a580190132027401586131b9637ec36e828903fd0d2e208897301960064043893312ae18243eb862f075e25dc4ad86810a5a0dcc151809d0136209448d89730d7a4f1c49b4131814a04c406a80d30042032c8d1924f0d3223b2098c0a509be035447687150ffe1a5c098863706963ba23ffc09901361adc182816d25451f4643f92508cbb026404e861b0cb91f1e06983628697035431b802b044a3b5c2d9834a8f5b136c745465d866e0a22281c66b210913ae04c809d1e7e3cec12f8f4089cf3cec2ca8f46814b029426fc8ed0823032c00c808709d646e21b9c937067622ac4bb86bb01a6032c04e809b06c20af484783330dce1b7415988bb1efa3dcc1538a0b0f71081e0b791b8826f027404d8357104902961038373014a39dc47294470b5e16cc37682c90132006404e802b01361e8c11182051d723b347558e6f1dc2074c13281371da6359c3d68852826f1bb417187051d2e04dc76e4207814a034c103841112e2245c1b08931068200640158223114e0814769822f1d7d104610380a51cee16cc20885d701a600ac1b082231162225ca378ed28823034c015896b122a0d84496834104463b4a103c373014a39dc00c809d0056026c15e8333040e23942d98411116a45d41118eb88823175c449438b9d763ae21b9c0a51cee0dcc1a585b312de0e2c205c0d50c6d0d2e06a86370056089404f8ed9013a0d2a1b9c02b044a027c04e837308163b641a5c34b1dc216bc4b6440b8b6625bc1c5c5b3013e00b400c809d09ae13344a383c107ca3b9c78c8f1f052e11541b885f715710dce1b985b312ce25bc26b840a86e700ac1128373071625ba205c9470bc6229a1c5c02d0032135c266894707820f9476a43738052034c015822507163a5c0a8837309d623b21c5c02b044a1bb409b8edd0e0a0274766809b1d563b4c14c81a5013e3b6422a80991cde01a4047837307c2137ca064373805a006446485d507ca25a41c58ed4826f026c75581a5013e3b641b88455005a006427b855310021ffc8fd8d150792102c1f083e508460efc76a41318d4219ac015822501a6027404d8363066a04c4480896d12ea24642d983491da504c6479802b044a035404e8637026204dc1a585b311fe25c41a4891686973b342fb8ee0826f3b942fb8f14826300ac112809f1e1a3a8c76c905f059a23fa052c0d31dc602943e38137069604c409792ed0b9a02947718eb11c023b8c09b834b12d225dc4af88ab0bc6252c79489650a8a3c0a09bc09f01363c8477180a506e61b1406a80d30042032c04f809b026e197437485030d4a) (ReplayFast.packedGroup 6 0x17d46da8dc31b8a16b42d982231b451cf601f873d04f636f41f888ff00f2488c39b87dd121224046dc490984f636f409e86870fc621446e0846312121edc058812b1b3234bc0c78d849213143c4848d8491ff1a0c47f49098d0e063c69788fd80aa04aa39ec03f071a04f437086870c2e112439e8d1b1a0a0fc413688e9117201e439b87e310a2347c47e846b1202345c20c850f1a02063c81c8cf69203109455448fd9a4e114c7168477084a345a39ec13d04ba22a401f868311fa36f4685873d244601e447fc153247d23f601f868711d201e439781970e7640e46858d4691d31a1c0a9815b1c9a23e2470d45911f11dce37a8c228beb1a14343801d0be9166e14f82351c7d076634286e30562185c93b8d090132459209ec683027a3c9409e868703b2054c09341d98b3604f40838685217236ac0848d8f01d2359407e877311f904f60118029005e196c33186830cc20ac409e830f03b2238408c8d6511d203740d982fb1c0e08844ca82cd1b9d23a60ec859b0d0604f41878685217236ac70b80ed0062006c34388ff0782382c87f8e1e91c31a0c09e830f11f2043c33dc18f1b1d07662cd813d02b623e209ec59b00e61a1485c80fd0d06054c0ec819b027a05c418382c90cf634bc6ab803b026a03a48898733115223a233dc59b007a00bc0ec86630cc204f408c81b30cb61a0c2cd807302e20c1c18082c9036a066c0a980fd0dc21b5c343861701d215f4470934707c219ec03c8a551aed2386982863a8cf707643318661027a04642cd81b50dae0ac430b83e125ea19ea0ecc1410cc2008c01492770cb61b5c158861711c2076431d48ff8b3600f422580730062006c34286d70d0e185c1f088ff00f21cdc3f1847708460f0c1ff48ff88d218ea47ec8a9286d23e6341830f1a7123c634183071c1e16cc6e7459b8562006c472859b0036232626c80868b37339c2cd82b111e22322479c683060e3352478c01b11ca05b466a48c98562185c4708cbb003623940a98ceb10a21f748ef88c891cb46e445e48c981fa063c4648d8f021e1d646b248c98d060c3c18382c9027e06340b78cbe8cf71a1485c867b007a232233dc0ed0d0a42e400d867b04ba2394474872d0e5e1cdc3c087710fc621447308dc1032e08ec68f8271016a37c421181d308ee11f40fc80c7089a14ac993824a91d3056c03c48e581da353c6978d4b04762e2a470c0230052198c36b8661221206e40da811891ab49e423b48c9807634ba454c2b107c2166c46488a91cb638dc72183ed04b2339a45bd11f21c60a2a454c8d5004222a4464859b07c21b8434286e30dae1a1c15886170c76339c71b9457077622c414588b7088923562cd8e5a9193166c46483f31cb523262cd88a919cd22f6341830f19a922ee341945e917300cc00f893c916b038c05448a987c2166c26f8e168b370f842cd83ef07e233bc26f8e1e8b370f8445490c30b3622c471e83f519b922c602c944e8b37166c1f483f519c122a636b86170c760f8437086850cc61b8c34382b111620eec454844505164ac41bd84651a1222d41e048b78cc61b8c0388469289e037445ac01d04b63bdc06c48b187c238f41fa8cdd09be382a454c6e10d0a1a1c1dd805f088a0dec1e048a78d0e054c093830f02b634e2451ce450886227e00883c8913b226c81b9057045a3c1244dc89b046a08bc75e489ba03a08ec7684897866606cc1964895a6424d5a449c9af136122468888200910308bc11a8eca90ff220443f488b86820d0c5af488183860704518487f930a07244be46998ae201d406e449f89b60c121c5c115030908de11b8699093e0e2a439c22306011c8e1a18a2a8d3308dc11c823b045e3b3a31cc69d232113ce0cb8fd289c70fac1f18f1c89bf03e40b7808a88df03e412cc053010d04c6297853118a9008601580190196008435587230c2621cc271825d0566096423788a70446245c09881ff060e433a237c4e30e46097400c802b09bd0966271825d0e4621cc00c802b04b2137c49842598196138c12e82b300421c8c43982590cfa13cc2f282a70c721a644a4896d01724f9c23789750682512234cc6bf013e027430582430d9a41bc3c6840504d2322c43f44f38622034c04f809d013622a4453860b04864f9c4588361068241cc80584f309ee20e2271c8930e4621cc34c84e3117a034c1b991c506c64f9c47244e3803200ac0ff84e28d3300842f287230d3223a430488cd0172232243fc9470172254a34cc8e90e461a649f3887311c91a6618880d306c223c412c80210bca18e435f867d109e48643f887bf10c221cc391868b02f21a6443f893112424fe4492487f813e026c1a08de90df217dc80946999b2a360c34c83411bd217dc37c487d8c123182439c0210bb6226c39188a904b2176444e80b9113e101430485850c721afc33e884f100e17ec9ad861f11621e140e488a29077120c955463989de18e2395c67d0f711a6649189311266248212cc029003209640958f6311a9096646a80211ec61a6447488fd04b217cc2fb872b22ae23c2395c6bd118619f4395883a8e471c8c010483b8d161be419d83410ffe22f2391c72311c11ffe04f809d01360cc419a86e90cee146224cc481023a12623a0c8d5119a23a420282588e47178444946998a5e14c4295894d22e6256231cc52b0a4a253c8b9895c84b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c404548298f9a20a2458c1631e8522a62da836d08ba0f4209ec6bd0279229e241944c912f3d848c5489397d60d045da47b396e22f1419e8b928f032e44603833d17851dc63b88b6f06922e723b8c34306822d8239ecb7106860d045b14595896e1652261c4bd0986454233dc661137a272a330c8931369196e5b38b968b2b12b433c447d89ae11de26c830e87870cdc44b41f9804e44720ecd36d1bbd06364c6811d150905d63888ec8827b1afc3608bba809b395c7e34047808e3f3c2168f4c808f10c42128f4a804f009c09e8687008e0b2447983c30d06011c16483071a720134a2c40ffa3be20ba026c0470592009c47982b1009a1982023c02704ba07e40378175008e22f44798ce7197e054c078819f08ee05c465d82e1032e03fc0c68cd9196e1d3c138827b240e333c66381d304ca214c2258451198607640da8cea88ef196c3318175004e011c47988bd02da0bec0fc813d0dc6185c23e88b7043e11dc02d8d4888ef07e4013804711e6185c37188b7043e01bc36b867a808f04f434383c303f2165423b81750dc6185c39e9421044235946d58d390516378c0e7806501fe063402390c3012a1d3c1fd83fd0e36383c1b68e0a8e7b07e42ca847702ea01bc013865b0cc61b8c36b82b10c2e0bec330801d009a088c33dc28b0c7618c412d835503b1198646488e48b2b01441264175804e0ac40ba85948cbf0f5c9e8447d8d0e23f2126c685049907e601381f9199611dc6e741f983f211f40138595917a051c479447d83f20ac40bac17502ca11dc3d888e088ef1a0c23e41f983f2009c3418477061e165465b819702da32ea2cac68303f211dc23ec16f061d11de013813d0cb6198c34382fd11e6343c0cb8d39078705aca0f41f9804e196c33181f908ee0bf41e188f288ef198c32f827b04e207b432d86d70d06185c18383010c76185c013827b08ee1a0c187815300e209c409e846903b206cc23e8cbf199e33bc661822f0f6511f603880990dc2013486183f9006a0e0421f8d3688ef331c1e1c3fb218507e6454827b04e2009c34181f9061e054c1e18477045e05bc663447782de32fc6678ce719c2067c14b80f1089e2e7a1e1ccef1bea35fc72d8e491742025414b819f01e2113c0308d4e83f3196c32f85cd0cc60bf445d88f11b5608bc512406181fe422a013c0e900c21a0c18381f905c60b84164830f02a6009c13883c3027a22a4a1b872d239e46ec23b8cdf018a08b427881391abd11de3438d5b031a23f469841f988ee0184341830f02ce11f46b48299034203a41e181d3012a198c32d8307060201bc0a98027007a09744548d7f286e08ec396872f054a1e043b8844b10a607e40ec8d530b2a06d46b68d7b0e7a115c6b9447d81d20f0c3418061060e0c3c1648153033e22a4922943688ef1a0c0308307061e059c0b682c902a6009c13883c3007a357c69a818d01d2444c39988a900f1099604a826482bf007405a4061804e04f4343806111fa34e2030c06100e6046c0b8806d02be1b840308153004e09c41e180630dae378c0e980e91c2e15f40dc81d9089611ac2338e231c1e11dc1f5872d286d0186343813d004e451c47c83c30cf6057c2b986e10dae0ac470b857d036a11f4030855903b111f60ad80e90d0a1a1ca1b87370fc611f4211866123e9057e01383c3027a1a0c34380e902be451c47c815b09da0f8470b9437114e1cdc8e787e31162214470d48b1896a20bc6b248a7807a1f6439680e90d061a1c27683e100f221440ac8e1b096a35920afc3c302be08ec70f44778536025412e87810c46092c0cd81a30bee076470d84631c25057e0a980e90786009c1388de303a600f4158825d00ee1cbc39b87710fc607e4330842302be382c39e8e131c2e113423b83e107d622c470746619ad6382c0afc5951c3d009e1e1803d1152242c07688a700f21cb48e780271a1e23fc341830702be0b2467b8167031a33f20afc683060e0b2447f815f0cc233f2013c90b01da22a41e1803d114e01e4397873b027a09748998d0b084610a448988a711520974487890b01da0f0c01e80790e5e1cec685872d239e04f43418687060e0b240cb80270256057c02e8d6d0cc3067c09c4027914e22a412e890b01da44cc2148423078600f403c872f0e76342c09e86e10d0e198469f80271a85244e37086870cc2382c709802786f6009a487c687121d229e34188a6921f049c0cb88f892171a0c4858153061e385a485c8a9078604f4343825d121e04ac00f805d1226038489984230dc21a1c33080271215244e3428d131a4608ec2ca8a12921f351c0cb8d1a921b119420d48e98d0623a2485ce37085a393a47fc683061e343a474c30f1c15009e20d8e2d083e036c01381850a2922e6341923e8e7b0164342868711fd17d606c846c878703a4454873d027a1a14343825d078636f471b919904da017c4748d1b11724a0c89943c38e7a04f434385f512160f0c6898197207234fa1e1c68500be0814012868704da22e41e18423027a09744749039226633dc01d80790e6e1f8c486818f1a01243642884771a3e112c0da81d892171a1c6d88d05032e34bc484c05d025517d639e86850d0e09ec6d880590bea23fe1bd94548beb1cf413d8db100b223fc09e86871b7217d403c803b025634ba2fac44d0e5a1cdc8d787e310a211dc6e084230962) (q (ReplayFast.packedGroup 6 0xf3242ccf3b04763d4242acf511e8617a430f88551e7a056479b82e50442089c0f384b91de9215611a829f0336056479b80e90b360fb439ac4b91e911c7e164822103ce089c30f89211de914360cd82a108ba110c71380950987003479f83d10b5a447a204cf51017b39a407480bd1ea6143411d8f3b22da438c26182c90b5a3d241f684091e9e06d479c886b0eae444c949873300f2001c4168f4c8a1b02f47a98e6901d23d140cd80db00c633ec67b871f059245b479d803d044e0884a1080770b5a17042e18f3f244645447a4894b1aaa116c7a5850d1e9d1c7e73480e903361c7c79d803d12d201da38fc0bd1ea639a407484c31e920fb4204807f1e9e1cb40da91cf037b21ac79c40bd9cd203a40de8f39036a3d3c22f80bd0336035c069806319f633dc38f823b1e763d0c0ed916d0812438c16482e705ba3d242de8679022e251c7a3921b21fa4e34396471f9e9e117c38f82c922da3cec42a9421012a3cfa38fcf451e9e1bd422f861f01d2066c39a880310b216b46c090e3115e215479d44c38b86438a204c0e908b634f47a641bd817a066c7348093037a3d242d7845d07da1c7c204823b03b63cea0dec12f02e606f467d8cf7098602f473485e908130404049819b081102f673480bd05360a8414a8f3f1e8a3d040f181b703663cdc79c815912ee3cec01e823b12222616164822092ef45b41aa8e6692eb01c401080dc92e70a7c11a844b08ce11843168f4f1e9a3d2c1fa80ed068e151c23d48bb81da0a923b3c29b1ea60a3c7a0862911750996164807300d2113c07682650e5a488c8d791bb12e6059c79b82191e7a0b8488f8f450ece3cfa10cc3ed046a16cc10c426587d603b40a9943900fe50dc7a082351e763cf40ed916d05ca099479b4973889e39a42d6917c92e3508479f426581da0fa4010806f02a6113c16482e105ce0b741118f450b5a06ac6a08f4704ca3ceca1b872d235e473c4168011026909960d58cfb19ee251c02f81ff01fa09b41328f3e8ecf06ac4a546f19e6e259c07c82c9044616b437891b9010e054c1f0876712560fec7a38f4d1e920db422783cb127b1f2488981388de3259c7a8801f006e014402984e71e8605bc7a38f511e9a0fbc07c808b07f63d24227836d127a1f143e487c10f9a0e6c21180471c5a107c7a784ef0de125be48e823b1e763d0c4b6c2e522d9179e1568f4101f2179c0298259125646e22f3cf4706da179a414c8290c5923de1f083f307be0de47a3421d862605ea007c1ab00ca0b3400591ff23ae489c007821c8017002400588f692d708748cb885a92cf067c0d088ff9e6e0bbc7a24629812a170c7a480691ea2037c06880cf019618a4734894d1e9a3d04227828f04be08e490781a311fe3d3a314c5c31e923d4406f803d07da08ec03d872d1e9a18a422784531e92170c7a946299e9a00f42d6862916da3d22314c0df00c602542e18f53053621543118f37034618a24b2cf4d089e11443148f48917703e47348f4d01be22ec79e896712ca088a4b4d1932559259e06f80f91cd23d3445d8f3d12d23d244b3822292d303e47348f4d01be34f24b3c0df01f239a47a688bb12423cf24b2ccfb19ee113c2288f4909863d3a45dc09502b2067c14b822d19be21546f382c908a2114c7a288bb1e9d257e0a9815902a23cda4aeccfb19ee00bc08a895d0cf24dd4352822492bb00bc2dd89130449256e1f68f5092b30a8c1fd80fa92af114460849559e864a1479d49538b623d424a7c7dd0fb2477c9c7494d80d603e406e494b812a0a648ff49499e860b9479e4947927638ea4a1cf4305ca3cda49ec3cb0b5a16cc79e8223003a46e249bc0f307c624da47fc19f11fd24de3ee89009267137c7a1493187c63d1c02983e1125b20e40444929879624962d98f5092473d34227806903c6076c141802b01f2470c7a6801d010e0f8479f809500de3c6c14586dd066e44247088f4f06c221447a287e3053250ea490ccf719f6079c0f28594923b03b403d42d185a20f2a48dc0f308f5092612f824892330b947a1491788ba0f3a2f3c5af1e8e139c1f28e2b05a30b442f3491588c61432489c2e11e85243e04a92bc92173cfc7128f3891ff12d479b48f984663d42479c2ad1ea123c647887dc907305bc7a1425781de095a403c0211ea11f3e2278f4c84af068c12b45e988ba117c7a4837789623d3a12bc5b104660ddc04a809300163cfc79c8bb70652097412b43778522019c1bb820d241e073c0ea8f3b04ba3cfc1398e1d04a60c9456a459b8b6217a42cd4629898a3d3a2f4c001001633b21a3c097089a38fa156c29501e6113c03483e911e60d1c85b823304723d0c79e8f3b250a3d140d082ad1c560dac00683711d0610847a58575084638b47a742ad91e60d1c85b82391e763d0c1198f3d250a3d140d080f3052a0ab412e844f00d247ec8ff80950c863cfa1a3c347046608e47a18f3d1e764a141b38f44868f23cc2d783e9052a03cc227806919ea33e4155883907961f2c8fd87cf10061f742f385e91a4218b431491d108f614a46ff884f10c2201c6f791ff068e151c8a54839852a03cc47982ab0b5e0fa42278069001a0f3c3e591fb0f9e200c3ee91ff0bd218b431491d108f60d1c2a38529107123ce2d783e9089e1e4c478d1fb079d23960b38f4291c3067479c8167272922ee6c48f52916f) (ReplayFast.packedGroup 6 0x3d3c7a682971e7e0a747a280c7018a03f401786ed04b60c441948f3909ee43e43af88050c4924862288541001e3cac17192371e7203f425c8f4907d624847a584f7281a1f143e491b70f9a43e42a983110dda0d92490d23700620b8c7958ec1119210dc18648c988ca3fc245bc1af11c20b8c7a248b18346255a457c5b1053e08d410b877f0fc61ed44b9412f85323cfa004c1ab24460194078894b1e7e1cb48d7812f00120044311829d05263cf47a088af1cd2447c2d685c3105a3d22457c1e30de25082435c1ab02b2001c4b4885581e208361068078800f06ac03280f10002001c001803d026a3cec3ab91df21c64a4c2d6882d1e92170c7a9883988a60a848ff48078462502a3bdcf490ef616bc7a8477b9e920db422783e10b370f2c26fd1fb0fba214225ec09f08c6003c4a683fe879b11d421182a521ed0e0e2348351801e201c4a642d1852203bc0cf81d1042e1dec8c787cd09623d3c22892170aea025c7a58c59054b13bc2a6421380d6003c07c880727ca0d8a0cdc443079102f6007829500fb25347a0400f8336084c73480bd07c23d34067800f02a602140298f4707de3d42007c2131cd202f41f080cf001e22dc79b400f9e9a114405e83e101e20f347a4807d1e7a0a940d98f45053a0b3400785ad1bfa3d2c04b8e26854b084c73480bd07c201f479e82a5052224cc7a042a59e723d3422880f127e1084e05e8f4d041b0fd47a840bd9e9a02f4228819b9e9e0f3406bc4b11e9102f67a680f1033602f406b8e6904263d140db81b303763cdc7238f4f041a487c3ab820f8fc62142106c20f1e9a03c41e68f4900fa3cf40cd80cf02a6509c1fd8e6309be3cec1068f4084273d3407880bd041e01f479e806703360a740078f370372255c7a7400f80fa3cf47a680f1053a003a107cf4d01e201f479e809301823ce40d881b31e6e003c7a240d79e9a03c403e8f3d01ae024c00080091e7206c40d98f371e8a056483e8d1081af3d3407880bd00fa3cf40cd8f51046a035c71f4145846a3d4205ec5ad079a3d2405e8e6907f60f347a48f4d00fa3cf406d80cf07be37f400f837907063d2c2208085012e395c0a981451e6e3c2c7a281b303763ce428d8f4f09ee305a05ec5ad079a3d247a6807d1e7a019c0cd80db017a0a941ef8dfd06f23d2c04b8e57084102f603e8f3d053a084c1078f4505a20d4405e42a58b5a0f347a4807d1e7a066c06d83f71ea23d1c11a81bd007e3d4c15280931e7206cc0ba8636879b01f479e83cd1e6e06dc7a2829d033606c479c80931e9a03c40dc8f4f00ce12f473483eb12ad12f61e68f370b36059425e471f87c632b22cdcf4d079a3cdc0d88f390126066c03e8f3d00ce03c40db8f45053a06e47a783e112ad14361f083fd1ea22e0c7a344bd819e022a1e6cf4d01e2113c03e8f3d00ce066c0678d3d1cd212f47a281b31e72024c286859b27e247fc8fd83cf07c20f322cdc50d1e9a12f47a281bb1e9e15d422780f100fa3cf41488f410b360f8490683ce8b373d3422780f11a7a24cc734450d80fa249479e44bd9e9a113c078807d1e7a0a74492800e879b054c04540d7853a3d1416880d706a3464c03f42d1836e081e0ac8f36837b08d414f859a8287096c92d83111971035e0cd81b7036620e479b40bd836e06cc0de8f3680fb01f405e8e691232081a05ec07d19f633dc05e88551ea63d0c17282270b82511205ec0d700fa03a403181b91e9e06dc7a280bd033601dc911814328423cfc4a584511e99050e48c807c81af01f406b80d319f633dc01e803f1e763d1c0ed822304421a9c1768149128d01f61e6807d1ea602f40678f5106a23d242d782d102850d46103807d1242088c37886a70b7a3d047a18f53052a0b2405e819b19f633dc17082dd1e8a19e41b3884d0f1e1eac1a886f5097a3d3a0a1cf51040e0b2403e8f531e6e050c3788f4101de14342f3c9131e89050e03e8f53017a033c00e81db237205bc2f38f4c80fb3cdc05e80cf0286088c03e93050b5a3d24168840982b239a2168cf5102a646e4045805100a60f847a384e706da3d3422782d08287033c00e8143079b3cdc73480bd01d2056438f8f5300fa076c79d803d00ee1cb48e7840903360f3241cce47243d1c7e734815901d2066c2f4871f10720004001803d21163cec14a829b08123d044bb8f3e9073056405e871f01d2066c41c80770012295241cc85500c602f40cd80e90e3e24448e38f39054206cc7a242078442033c00e88c9237102f606782071e6e20e405e886b0442007445891b890d7081c4a14839840e3cdc0678153107239a48dc801d1232088241cc2071e6e3d0c4b68858840f20e41038e6902b202f241cc0cf044200740ed883902a646e442c8e68907308840f281e719f633dc2ca8221003a033c05e808707c2508479f8095044e16b40cd8f491e9a03c422783cf11461f2414c91131e8a0f3690f81b31c8d081e1e680cf043e04bc7a886f11e8208e47a18f3b00a2081a1e6c0cf044600740a1c839237102f67a88e6904763cec7a1916d05ca0b8405e407d84463d449828f4904420b242d6819b019e01f40a18e6907da0f347a7845b12323cdc49e83ce879b06e40dd80bd817a3cda0a1cf5123722fcc02885a709ce261a03ec22102863cdc7a882c9044616b40cd81390eae444c9498733107239a41f6807d000e))) (q (ReplayFast.packedGroup 6 0x83410e8f3d028639a40a280310052008c00d808d1e6e00141668f45018202fc2d681130592003c1ae8c6f1e9a03c44878f3f1c4a3a8210ec1bd0009050e05f83d9003624b209dc4b1026b3d342288f4e822702fc00282c9011a3cdc018801b004600a4017800f19f633dc2f48f531c9616fc2dc8f3d059a3d14984835c817f3d341bb80f1006202fc1ef808d1e6e06b4228811307f639a2089c031017e0f7c1f0808d1e6e030407e8113243e391488980012811044e0468206817f0014164808d1e6e030407e801b005e0344225846708c211a41128f4f1e963d347a98f3d035a025c0788e4502a602fc0428408817f0f841fd81131cd100160468f37018203f4002844b08ce11847a78f4b1e9a06b404b80f123ad00167a6837701e200c400283df0b5a123c0468f37018203f467d8cf7035a11448eb809300163ce479e81150b89001609d91130e660fec73480051e7a02fc7a083f702863d1a05fc02f043a04d2002c3fb1cd204ec88987330eaa463c1f080c1069a00147a080bf026900161f080c1028a001403d434d8462201c002c005042904ee0468f37027608360d683768277023479b80fd027504d60468f37018203f40118029001e03744a680df1e9a39a40ac819f026a422c88980010e66083210ec5e9260a3d4a0dec02f130904163aa81050699050e6a28f50825f03a47344113837a3d42046c1131ea61f140878f39033a0d9410e8f4b09f200a4011800f011a037406f812f1e7a019c04980c101fa00c4017815d0eba243c0a18f3e86cb044c7a9812f12a63cf210ec1131ea613e40148023001e023406e80df025e3cf4033810f1e72024c06080fd005e116410e8f490b6a06740ae84b5121e1d747a7871d1e7d087610e86ed02263d4c22c80290046003c04680dd01be04bc79e8067021e3ce404981110182449c7a781a90e9108760898f5308b200a4011800f011a037406f821d1e8a04bc79e8067021e3ce40498111018203f43af8f49029a449c1b28f4f062206a48d490f88ebf044c7a9812f1e7a16d43af4113801e08747a28113029a0d8a3afc4f90052008c007808d01ba037c10e8f45025e3cf40878f39018203f422a84c500ce024c0d4876f02ba0b243ae8365062243e2089c0290046003c04680dd01be08747a2812f1e7a019c0878f390126044c06080310dda1c147a781a912b63d2c22b874989ee05743e6855289f300a4046812f06673cf40c9c2cb1ea103361718f42811b08747a2812f1e7a043c08880d1126213e404688f91e823d0c66283330565023649884f91e7e043c79c8113011a3d24233846108d23d3c28d8f4b23963d4a046cf4d025e3cf449884f91e7e112c033810f1e72024c060808d1ea611ac2328f4f1e9606a43ad8192811b0754225810f1e72030400d80cd0b6a1dfc4879293035202347a7837108c63d2a27cc21d1e8a13e47a182e311c113e627c8463005e036412d408d889603441e5882d07c2023473444f9821e3ce404980c1089604bc79e806702ba1d7407e802f1e96096c18890f9098b12d47a7421d821e3ce408880fd005e0cec454893d0eba0874235846512d23d3a10ec93d0eba22a4498810f1e720cec0978f3d02260444014802f19f633dc10e85ad1a063d247a882cb1252069c06080fd00620c4c487817b08aa13bc167d25b1e950b2e0078233046a3d044a68e68843b24f43ae810f1e72069c19d811101fa00c4017896d05963d2c3af910b1e7e13bc10e42cb806222a44b68931021e3ce404980c1034e04bc79e80670222044c26292630f1224f494d875d067603f40178cfb19ea33dc3af86371e7e1bb438081d50626359c42986790e9205ec16782cb0afe182c27c496d821e3ce40188111022624f43ae833b01fa00bc7a7895b12d33d2c87c83131251256e92d841b0a6e1452262c4c51e9e115c4648f4a927b24c40878f39034e04bc79e8067012603044b2815c898b3d3422784c51e9122a6454893181e23d32494c75f1e7d22a67a9810f1e72069c0978f3d00ce024c06087c523fe47ec0a084b91e9222a480a8f4707c24f744ad8e688f8b0444087845f08ba3d3c8938f488ebf096c91a8254825f246409745c58b7a171433c471da1f20c4412d4625805e088a097c02f04410306060802f044203040978f530542179a17ac2f5027504be06080fd005e1894234846b08ca3d347a48f4f1e961c7411282c90eb604bc79b8f5d05eb4454a06412f805e030438e822519f633dc087811305ea0bbc7a29239025d1d6e1f589311cd11c7631284691e9211947a5837108d63d3c7a680c1018e03f4018801b004600a467d8cf70b5a3d441f483cb0f8a46dc38e831118de43e418f81171e711c7631286350b5a11947a5846b1e9e11a47a480c101fa00bc007825b1e7e0a647a283651b2e0b24314cd4d1e6d18960608023005200bc00780dd0c4a096c79f82991e8a088c31489548c4b00a401180c10062006c0178cfb19ee31bc2478223063f16ec9e440c3a46a190c19a40c1804600a4017800f1e7a0a4414b8f411e7e030493b825481833cf414e8f45001e18941b0829f1ea611947a584691e920dc42358f4f00463d3414b8f3f05223d0414e8f45018e030c06080fd0062006c014831118de0ca418f8f3921f21d6c8fd90171e76074438e803d1cd224c44944625853e3d4c2328f4b08d6) (q (ReplayFast.packedGroup 6 0x438c4b38f3f003a3cec08980dd010e0f84491807d1ea63d342358f4f01e2025405e8f4900d2255c14781d71e81044e04a80bd1e9201a47a880df01f23d047a6828f04be08e4227920e817b04ec05e81131e7902f67a8807d1ea60e0c7a080bd02c63cec11c82170fc21e544268f450fba489c09d80ef08d2003c67b829103a2092415582151e7e097416489590f5e4c2c1ae83df064a44020b1c13b1ea201f47a983831e823d34077805121c63cf403382910466085c3f0879502c63cdc0cf83fb1bfa02247a58153089a253a10bc13b1ea201f47a983831e823d34077846904b20fec1ef413b9ea201f47a983831e823d34077802100d600142d685c31e7a0a44119813b0f261e5c91387e3042e073c0e88f3b00a200d412cc37907023d1c7a583ef120104ee09d8f3f00fa3d4c1c18f411ea2170c79e8233052216b47a680ef02c60aac79b825d04b20b4479d425980a24a3209dc07d1ea60e0c7a08f510b863cf411982910b5a03bc90292270f26058c79b819f0276243a05ec07d1ea611a47a8802100d6003c06e407d9ea201f42d78f490b623cf42d6811280fb3d3403e8f491ea20ab47a0893300fa3d247a882ad1e820fa407883fd1e8e08743bd91fb1e9e1f7425e89011e9501f67a8807d01a211847a68f4b26d23d0405e83d70efa09647a384411cae169c27383ef183502f630f807d1e9a4da47a080bd08ce3d3c2ba84611e9633d467c835106ca185c3098615156632346318c9103e6160c023826a86cb187c31d86db0e2211145fc8c9518c61bd429884270f7102f62338f4f1e9a15d405e8a6506a34b9412bc71714d502f62308f4b1e9a03447a883d70efa096427384411cae169c526407d9ea20084035800500fa0d447a0823304723cf479d805103b600d41bc8385284901f67a88021001e01f479e93691e8203e48e1407d9ea2008405e84b11e9e068c03e8f4504ae3d0407783651099095e2588f4f00fa3d1437a845f1ea2008405e806b001e03e46848f3f240a1dfc3da862c80fb117c7a88021001e095c03e436580ce3d44010806b000a1e4c3c792271af2085c9198f4b039e3cec1c080510069058e002884d1e8a3d0c0b19236869b0a4422783e90b66246c3ee91fb244e30e2167c46512990b362ba84c4843b113c1f18b6a841b3d2479e829100d203c422588f31ea611942358f4b1e9e025c1b8875b0419084e7a984651e9611ac7a7875b06e2025c03480f10896078c79f828f041b068c8d541bd9e8203bc23484611ea63d2c11181db03c63cec79f82390f21050e0d681af11fd044e67d8cf7095a50d47a1410582b2250a060c2271e9a02fe7a182c905ca0b8479b886b1e8902360b38151095e12ec9b9400b80e604ba002c031000a3d2405f8f390016112c22d84551e9e3d2c287925a80173d340058f53028624c40828f3d000a3d240468f3700ca030407e801b033e34f472291ff1cd2054c8fd820c8017002c7a78931000a3d240468f37018203f400d8029001e044c7a08f4d033e34f4734894d01f2118c8dc8f4b02a6025c7224113800a3d240828f3d0b6a24c40468f37018223e40cf8112820b02fc79c8117022a023479b80c101fa00bc67d8cf7126204147a9831f0286089416491d7035625747a241059e9a00147a4808d1e6e03f401781051cd20fac31285ad079e1f2488982210592482c2f34105800a3d24046802f04423d4437882ad1e81002e017800b1e7a26140058f3d020a023479b81ad017e3ce406080fd1262475c04a8f3f06524b3a082cf45000a3d2407e808d1e6e04147ae87572526477c0058f3d035a0194060893123ae252c261410580163cf4164808d000a150405f8f39022e00bc7e182248017023479b800b059a06f47a2400b800a3d240828f530b6a023479b81ad018203f4498800b23ad06f60828541017e3ce40468f37018203f400782c91e8638941b18f3f086e025449881ad249a3912082c105028702fc79c8031005e025404b8f3f02863d2a082c1051e8224c40468f37035a030407e8e4523ae056416482cd1cd2084c7a24105811a3cdc0d680051e92019406080fd003603bc0de8e69020a39143a58153252608362868088820b00bc04a8f3f04b602fc79c808d1e6e03f418883291e8a0b340828f5c837b03bc0468f37035a00147a480c10462057649281128287119412d818324b5044e6be8bff07a102fe05f808d1e6e024c0028f49018200a40078931022625347348f4d02b2113c8cf411382863d4c0468f37034a024c0028f4900ca030422584650e963d2c7a69293022502fe0a18f53011a3cdc0d28093000a3d2403280c11e8203bc0ae874b252602fc2328f4b1e9a044e1b8875b079102fe7a080ef011a3cdc0d280c1012601940ae874b100a02fc79e8113059a3d1416481431ea6003c52f8f4f06c6023479b81a500621bb42a984ef09ee0b3a0aec08d1e6e02fc79e8113059a3d1416481431ea600147a4800f08b6297c7a74113800a3d243e78f4101de044a0a1c931011a3cdc05f8f3d02860b347a280051e9211740d280c101260194931880302ba16d40078bf4828700140a18f4882bb00147a4845d011a3cdc0d28093018203f4164893123ad050e22e8113811a3cdc04981a501fa03048eb40bf800a3d243e7808d12623cdc0d2809300ca03040ae9113037a216a002c08d1e6e) (ReplayFast.packedGroup 6 0x3ce47cb8f3e820b041400780c11e6e002c06f807d1cd2067c8ca82c902260254049890a8227030479b800b033e037c03e8e6900c64afa082c00b01a2032c0c9400f81823cdc00580df00fa39a47a281ab02b2003c79e81451bcd003e0078f45019b01f4734916d1e7600f400580c11e6e05647a681ab01be018ca108f3f1296488c42a400f801e3cf40668f4c81af076c4a340cd80fa02fc734400f8016030479b820b1e8a037c002800f0d52210c1808f39057a0612060c00b01be01f47348063000a003c7a68135235e2594060895f020a3d0c79e82e309723d147a481a1053a0fac84440c181ae3cf403e8e69028a035c79e80c1028e0b2409a91bb0f56002c7a680df00fa39a4031811310e2488c0978311019a3d140d0821b053a20e41a985ad1ea61bb4779412f81ae3cf409a91bb01820b242788f3f0ffa002c0978f4d01be01f47348e671e76337c7ff8965018a0a7c7a28f5322ce1c143768f4f028715d42a840c180fa39a40ae8f3d01821a940a1415d8e6a04d48d78f4d00fa39a41f5844f124a0f3a0a1c135235e3d3403e8e6919f633dc06085ad244213047a4896522f904d603e8e6919f633dc09a8f3d01821a9425791510442252409ac72d00fa39a40a2811380163d3406f807d1cd212e425a8f491e9e0fac22781a300fe044c0a9829d1e8624847a2412f8e6a3d0406b8f3d098a0a4403e8e690462116c0d181138016037c0ae40d7800a003c472891902a1002e0a18f490016035c23381131e9d035e0a18f49001e04d2005c1a91e7e02740a18f4900e2003c06e800b025e3cf414880ef00fa39a403180d702863d242308f4b012e08c4907825d03523cfc67d8cf7095a12dc87841a99e9a035c0a18f49001604bc79e829100fa39a411880ef00c6003c04a81d5121e43948ff85ad0f12200c91181631e8e0de40d48dfd24523d2c7a985f722f6093c315834113763d120d4c07d1cd2002c0978f3d04623d3491181631e8e050c1fb8f4882c700fc1f8891c826b25d47a840d7826a035c0a1cf4d001604bc79e829100fa39a411880ef07d6113c4928718825f04bc7a6411382263d0a097c06f00160a8c03e8e69001e3d44010823d07ea037409781bd1e920ab47a9821308d611941128f4f1e960b240a1894305ea503400192930e6e01ea097cf5100160a8c0978f490b8618fa097c5ad00fa39a41fa800b055a3d4c23584651e9e3d2c26f8dc280173d040058f50822722dc0d68f36817b50848b6828a80f70fac48e400b80fa39a400585ad0352002c010800f0b6216cc7a982871e91002e03e8e6900f601bc79e8235114a01f4734807b00de3cf411a800b017a01b479b807d1cd2056443740bd8d4e01c4037850300da0bf47a4807d1cd209947a6400b80f6002c038806f0b96003c6c4869f06c5002e03e8e6900de3cf411a806d00163cdc002800f1e8a4fec0d5895f1bcd01ee010807d1cd200140078cfb19ee02f403d82350476044c79e8f3b1e86470c8b681db05ce4a1422582dd0016251c7a383f3025e3d240828d40825f3d1c7a28f5308ce11841eb8f4f0e1a1104023877280f702f47a98021001e01ec79e816301b901ee03d80bd0042003c8e183dd1e920e3c7a6807d1cd20fb4010800519f633dc078812f1e7645b40ed86a7128e3d1c10e803f25261cdc48e407b80fa39a403d81a981823cf209dd151044504be03e8e6907da00f422582d880f702f47a9807d1cd2003c14f81631a123cfc097920523761cb403d8f4908ba04ea03dc07d1cd223dc03e8e6900f600fc7a3837907ee0f7a0b1c29f00fa39a4225893102763d2423384611e9a3d3c7a583f5068e22bc0d481af03aa3ce47a28f3f0652399c0e88f3a82770fb438c40bd804201f4734800f1e9a0374078844b08d211942358f491e963d3c6e180970f9647ec8c780bd0226355401e8f3b21c63cf47cc92051e8a3cfc733827306520c9480b411380fa39a411a823b1e7a438c79d40bd80423d3403e8e6908ca3d2c2348f491b864a4c39b87cb231e47ec04b846b1e9e112c1fa80f10c6a02f479e85c1022625bc1038078822701f4734800519f633dc001803f007a3d1c79d916d03b6251c16482ed0c5102f603e8e69001e3e6410c92b91e8901f6007806b1ea2008403e8f53022602f431880dc817b044c2d680bd1e9201f47a98f51004201ac0028cfb19ee03e47a08f4d089e0fa409d8f3d0b82058c11c8f3b1e8601448b681db05ba00d418f894706d60e1c7a383cb1e9647ec49b416382263d4407c8f411e9a02f47a483e9089e16b40b18f37059a08320b1cf5101f23d047a680bd1e920fa422781130b5a058c106c8f11235058e089807d1ea604ec79e85bb1e9a03e47a080df0b5a02f47a48f5119f633dc2b985751e9e058c14782931e7e3d14a10907b05d247aa0b1c19f07d2113c0348163235e188c00683ca82c7067c1f4844f0f1e0abc0e58443079d04ee05e8f491ea23d341f4844f01f23d0406f80d1022616b401082cb0522058c1a64113817a3d247a8802102263cf42d9813b01a2037c07c82cb1e823d341a68291089e0fa40b1c2cd111a4e7209dc0bd1e923d440898f3d0b6601f47a9802100d6003c09d8f41059e3d3406e8f4b089e0fa423583710b363d3a09dc0bd1ea20084035800f01ba08347a64113817a3d247a8802100d6003c113911f0446)))) (q (q (ReplayFast.packedGroup 6 0x19dc7bb412185a2146208fc11f024200d224cc5210931109e34884268e970e2446444e387d2138a3a4c68710751cd620b942a84d3182c13440eb812a03aa118c2311fb11cce22a92a484770fd411d471f889e1c7a109c6a5042500260b580088e3314f493e470d81c250ba378c039287919ee35294188cd301bc68446618a6a36ca327c6a128a118d603593ee8c5b185c9dd462b8d8a47aa314c6a9265118962c489448c071c4470845fb8a422ad2219c2bf086517a62ef86028bcf016c8a445bf80b20dec21c83be847700f411d891c8b6f143c88545b58cd2420a2d7d299214d166e1d5843e8b2f0d046df8bc68af3070c0e489c68a5314a41cb8dec8ad31a6c2b2906d264a3cac8f0447395f211cc96945538446438c2c585a48aa315a4672400584f600122a1c3750c3e4dac302863a8a1b447c19641ed843e07b227cc53b080d131635187c3057a0d5c98e44c38a4a05e485f415d8d02057225ec61d19e5127e342904688e711cc26184c5163614b42688b0b072213544d4849f097a1a7c5a6868d228620fc3f3941a898b127c43244bd897a130e2698b52897b127c2628b550d1647b42118531097a11cc27c853109a22c2c1c884c289f32be45aa84f915ce0d0428687170fce4bea286c4d11616184c30a8617168e2c6c54783930bbe150c286883f101e285a2a1c613168e185458d84d11616127c34f8b4d0b0247744098845229914365aa868b0bbe1ab227cc6c70c2e0cdc27c8b29047b1a1c11e44f9866e185c3638b550d1619f438b84e7004e0924375914316361474299883f25162cd43f387f3026645bc0c7842b1b05139e30b8f7c898b219458d44c3893a047426a89a8893f127c38b863b09a62d4c2a0861f0ab60dd45aa44bd8caa4daa25dc3b30fad12de0578412893f156c5aa8613168e185458d84d11616134c5a984c9204a2ca2239c4c9165111663fa8b9a88871b7437392f8848f091c77c44359fde056478342ff85fe0542213c5850c4216da204c67f0d0230a21e8c6830d3627ea1e7c58f04b50f2e1468283066e096a1c3c3ab234d0e1604a922e848b01741224383894e049a1bbc13b05f90d967ef81591da10d4e34786ae86a31b0415b8834869b14dc8f14347893e0c1a199c44f1a790c4e33a82c1057e0e848d342f58c0e4c4a173c6851f824e9216dc3ab1ec90b668a588610f4a1fcc93983188353118c0d442d1830a062c0da8512859b3d5c7fa42cb85960b3452642cf805e00cc6388dd307810b3652582cb0722290a165ca3d14950abe593811d134d0ab69b391428557112429b925b08810a1e1ae870a84e70cf41a48bdc84d705cc2a084f70a362682132c7990c9e165a12fcfcd226d06fe02a80b48147028c29c84cd099e326c0e189f8814714e40518c99099e070c4fb40a38a6a14f429c80a3190a06fc20285351671028e546853d0a72028c63481bf899e070c4f040a38a6a1f540df80a30386133c4f241bf8c1214e433e851d277229a2051c5350faa128c28e86e508e2097c2f280a30bbe15fc2d18a6e814711c412f85e50bb2182433e88d10c12024405187bb1bba06fc0c8881b0af217ec2a1829b0c5a1ed4456874a84bf182433e825f086a099432586ae84cb18240c88c6084bf182433e88fa84b30144044424f8d824daa124c6150e2e43a211ec7171c0908e611c906b208208b479a423991023b8411d9026845f08e4117823d0aea3b1211ed023046a3b1a117c23b045e3b742ba8eda847308e481f8575207908e611c823d045a15d4834423d8aea3cca11cd25320cd08761da886c8437193c87642198db6112210bd2770c81084e2c683db0b8d083616e821f250a50fc9ba8946840f425c8388313202106f625c82fc8357112422281a986f6496a0c9c64719610576297811d1b8d05160188f1281af01bc06b4135890a1a2c254838d0ded04be30d85a88227090c18b41058676443a063c1890c89030694a8c8e817f14bc2958c7680fb1b6c36c843e80ef19d433382f8806f054c0938e86801f04240c3400b8cc219ec1a18349136d00260278cda800f03c466b40058882187462c85370891000e00282c9020a3cf40608f370006002c8b68f3b0ece25c2002c0c11e6e01f473481590006002c06f8005000e3d041478293001e3cfc7a28f491ea20fb4a1c8f970e5a296c79c4007820a3cf400180c11e6e002c0038f4500123cfc3b389548013001c7a281051e7a02fc0608f3700fa39a40ac800b01be00140f18f971e72244401b803d1e7609b40ff400780163d340828f3d017e030479b807d1cd2056400180c7018a037c15080071ea601dc396800908e504167a180c11e6e01f473481590016037c0828f3b16e61cdc3f18003052e3cfc14e8f45053e3d4c7a682911e82031c67d8cf705623d443d783f510a211ec7a785731b1241ec16d91ea820b000c1488f41052e3cfc066c26d225102fe00580d101960ccc00180c700fa39a40898f451e9a02fc066400f80060a4c7a2828f1e7e0a547a982911e7a244c3c3400380063d343e78f4908a20dda001c00f020a3cf40018113922601f4734916d10b1000e0828f3d001e000c0a98f4305c20c12001c0c11e6e067c00781051e7a044c0608f370016037c03e8e6900c6471c001803d21163cec164916c8227001404a8093022504160608f3700fa39a40ac81048227) (q (ReplayFast.packedGroup 6 0x8c173867d07961aec2cb87bf10c215dc10bc61f042d165e2958337050e1dbc6c8886287970cdc1438afd066e0a1c9ae42e78f964c3205fc0bf09b21f12140d065164502fe37483371a524784140848b098e0a1c3ab848b066e34a426386e90a264d0414393f505021b8c36a91e108660e0403884010f96002c9ed86e70cea04549b682e7016237642248dcd076a014ca09861f0b860f2c39882a30f2e165c88780bf0f720ebc6074797968608bc29583af14ed165e3cb87bf21de0ebc41f8597181d1f3e267887e85431b8c36a82a088c343242ba90c48503122c3748513066e34a42639341066e0a1c24586e90a2634a426384610dba1b9c14083d925f10e2626789ec85031b9c24586e927b6144c19b8d29098e01c41c0828102fe47841c4828727ea11cc37483371a5247842458513080205cc14387cb25ba1f3c30f91e71042209c93287a9100647cc5ab48039b7e2b5c5748b6728591f3e19b828706be34a40b987cb0016122c37186d5060e488498886750f9e200c6df87e1107e2b3c5708af30f4a201619e942c90072b5c5868a190bc6512a3f0c52b21dd1f3e5ab8b43249246ca1c4cdd30b0e1444a0985a28503122c3748513066e34a4263846100e24f6c37186d50716061433c87cf05020e223e7c46100e2122c37493db23fa085a140c3d9050244e21c4d1e11a06085e36e86e7042d0a1e37486dd0aca41b4350870b07120a1a3e5c4db09a61f163da87c3a6ee2bca3dac1c30f5707244cc47978d260d045d9479589b64b323c8c67506ed1dee1c5913b03091a4e2978be8888717b412542818dd21b8c36a86dd0dce0eac16d82810891002e34985670ac60cdc005838909161ba49ed86dd0dce1dec3498563066e002c1c484428ef719141b093fb24ed1d5e42087568ee7181c616469380161aa424586e927b60cdc36a86e71b5e144c6948de100e20e043b9869309ae1e448f046938ee61a4c005848b0dd2144c19b8daf1a5237841c0807127b61b54373877b0f2331947b481fd26d91dee24586e90a260cdc6d78d291bc211841c086a90dce0f7c8f1877b061e4f2a3b9c00b09160cdc3748daf1a52144c6f0934110ca079496e47578dc61b542e283008e632cec1178a128d33224c63e469380160cdc3748daf10820e26354848b0dd21b8c36e856516ca41b4385877306b6144c2328d29071247f40c28de1005e39442dc946b0b21002e19b86e90dba002c2b2879520d9091e2aa857c80171d5c19b800b048e0d7c3498ad906821a640e48ace8d332b3426984d5024e0c2434c89948d271d5c19b82470e621a4c0e081c9135a13545a147318eae1cc426d84d526a51cc63ab83370016091c19e835f024e1e4426989ab0e622caa3c8c75726ee07243abc75715f6136c26987899332070c5794757958e2bf419b82470d271a4c1a486e910ba450c2a0883f1b5e1e94a01473186121a6608e8fb6886b4bc45fd424795b6091c141c1c915c1091e26a81df8382265a005c4cd0eae482437483370996122c37186dd0016077c2b28aa70ee634a47288de083bf002c19b8791265a1b5437186e90eae1cd43c4848b27b6077c10e875f006a4db40ec88410231077e3cb87910dd20cdc265800b099e077c419824705050a862e282fc848f47a42d684ef0ebe12c43988daf1fd604b40d982f7048e170c21a86f51096117c150882885071d5c00583370f224cb4374920909164f6c264875f1bc2159c93b87ab050602bc34c47ab86c24b3c17b479780160cdc3c8932d0daa1b8c374875709961cd490487890d52122c9ed86e70ebe47841bb856726da02c43fa927707951e46267830e8e6307944d2400b860e0cdc36e879706be077c26586e900161cc4123c1530ebe091c8f487928e631d6c0f2c60708e5002e3ab876703be133c37386e9066e1b743cb87ab06be122c0058791106640d40f28fe71a52041c666851483cb132c8f48ef90daa097407481e50e5a1cbc8e7873b10621cc407e8f7f0162048a0f2cb732096089c11081e503ce1d223c8c48b10da10e43c847ab86be132c24592d10a26146426784b11a521eac743800b21263f9c8488ef908aa03a469e90948f5748b42e747978aca2a9c3cac6a10e160a1e0d982868f273edc0aa8fe68f230d7c0058fb7032e3dfa3c4c6a909160afc8a8875f05f91d5e3b384c9099e2bb458a81cb1339077e26781de853b0a7414c904283bf1d9c3c483b30dd20cdc26684cb0eae0e9c24586e30daa1d7c25381df0ace12cc3c88679071638b489b47918a820ecc1dc858701121e444ee89e113be276c31083748f230c3c74341df8dd20cdc3af84cb25761ba46d78661066e1d7c3c483b3074e0ee4265848b0dc61b543738791098e19e408a81de8f231ba433084c90f12129c19b875f09960ecc1dc84cd0ece1aa41848bef01a2021474389c1039227623c4c6e909960cdc266848b09521324267875f0f111e3e18783768f13122c37186d50dce16ac2d182790f16199c2c3830f23d20ddc8468787912a21fa3c0c57913d62fea3bfc34110b91dee26383f70b451dce245856520da1a843858c0303660e2a3b8c75f23c11dbe5708af325522d0a3b3c60908e51d7e25a8d291b5d1d6e3b887808eaf122c2b28aa70d4219846949341098d0b46335866305a1077e33a8071077e4e4c0ef85a48eab15b472942d18ce2) (ReplayFast.packedGroup 6 0x8142c39424859b3d5c1668f59086240023a0c1db20320812229c45308f51cce7c381971f7d1cc681c89090b511ca621e8d6a8df7015c10246e782da0e0a125c1d5052e092a094c1291df11a260c383348cc3060c24981188caf027488345f383660c9c1c545f18d0e32d22f7d0db21c244f22cbc0d90cc1152e50d81f31525152685a940f20ad150e1af8c6f1ca905460db815089fb025414791fe89371ccc68c940c888f1c5c29d8645088a03dc21542d98c360b6428883a0885f19ac33a85c88857111473f843e867f480c55d860b19410c6636e86e71b9609e432243098d46155c83042838a8243ca114c2c10451045e0c591832636045c01880db07be131a0d5c67f167d057637486e70355008e005815d15f6008c9a9427f8f4a1fcc18c8657102109060da918283332c140e48aea82bb008c0ae937115e5057601181c909b64dda099c1c91421042635083790eaa0f7a050c723175d002e011833700162b84045c1c915b5002e011800b01160904597827f164602843f292ae81431ba419b800b0046022c099824115e609fc0848b2f164612040bc8a8b0cfa1fc46c184fd080215040ae883f0ec2448c0cc80a1085e349458a415d89b22c148a68dbf167a1a7c5a14109965e2c8c240817911b62a2c1c6849b0fca1fbc3f687f10eca211c6c184fd0332115c05081090612062c0bc8fa3038a054c0b390db02ba0a0c8904309803600c426c91431b7e0f043468b4327ce2cf2084c1c502f2054c4848107021205b486d815d1fae0a0e19f8e268483002c12081c915e10906099808b0dba05e40e4824104fe2bbc957913f1b4d09fe2678132848307242a0854515fa1a84385833b02ba133c5774133804604cc0efc7ab134504ce01181c303822bca08dc8dd0392230a045c0230236002c05f808b23dd02fe1208af08117008c2a4800b15160a0c36086e90dce05e40458b051422179465886b3107e1f9c3f981331b060e34215839508022c5459d844704fe16aa045c28302f2008c2a4800b15161b0436e808b017e077c34585450a85077e58785e5143502fe359883f0fe617ec05f408b8a92008c0ef86a900162a2c14186c10dba0c2465886b3107e1e943f98d831b4e1504385833b01150c26373830927ce0f2e1e58b090bca28522a4c54b0046046c26c854915de072c4cf454b8046046c26c8549023a1eaa2a4cb23023a268a1c4c22310bd0c268de82bb0ba6176c50942bb85762d120efc0230612152208dc6d50dd20cdc005802302360c2414183890996120c254838d151619f4373854b08e62bac5828b03160e2cfc0ef85d3161e46f4584454b89061ba4254838d151611cc2a592dc8af30724582454b8cfa177c59f43898996231424184a9260221a41dc85490e820e222a4cacf0a030724563438989064db48698c651b760e248c180db036a0f7c99d44ff8d1a176c35641df8a8a1dfa073c0e703bd13968de8c2a85070cdc1414309866e0c24141cadb00460a0a1a8c58515550c26011800b0a920c245f88af102f2120415b86c10d1e19f49b59143107e1e941a8831d0be211ca184c023001615245f886c10d1e19f419b86e90dba4dac8a1883f0fe613941a8830917ce05e428085ef17d90c2637480230a921b7419b800b09060c22272c47f06130c245f684cf0af22fea184c11b17e21aac16486c10d1e4dac8a1883f0fe61e9415b84e5031e0cec1a48bf1063a17cc1848afd17ce1a84385854109fd0c2625484cf061227bc350870b1d9206a48c1900e8a930cf4272d0db107e1e940c7942c8797176c9a642d985b2168a0fac1f516590e2633a92f686370c6c2f085e517a90c6e4a08a3285b336ec0fe85aa857314447dc402389aa008a10bd12f1211077e214844d0de5008e0ef802309a61324005833704ba07044d0899f132e26ac290834102f20b642a585490d160d0443b86ed042e450c88781c5107e1e949d8831b05720a6c2f6838485cf1f9c95741df80461324269800b066e1ba436e81df050f07044cf41df83be36a40fa41df83be0b9c350855b0e160cec14381c113550b9e0e089ac850f05740e089a082bb4abc0bc87e50fda48644238db70631008e26484d300160cdc01186dd09922bc457e8aef15b6266435f852109021a842ad870b02f212640ae833b0fca1fc490c850101170c6c2f9847280472bc45778afb1332047492f400b866e002c3e58023011613241438afd05ce14bc57742e7a1de2bea045c08b0046135419b8287001613240e08217935a267c29790ee81171f2c37483370046132426a84d11d3634a42aa828709162d5c10b86a91bc24784187808a854326ac08e8b2a8117049c69482a10716033c0458e871355085e093835f06122d9c4d58d290f25008e01183cb00161f2c10b87e105cd008e1e583370f96008c354821705ce1a9459e8ae1159e1ca450842e789ca2ff40e08388842f008c35486a50f960cdc00582e7050e085c0e487e115f50b9e19b800b0f960a1c01186890d4a1aa410b86bb04ee09745a08af316462cf457088d711b62b3c445852f0e521bec8ac87b908be0a540d181c5241d085e5a18b57179214ac6c94023866e008c1438526817f072457e402385ce008c345800b0d7646ca011c6e90916008c28a854111b2159c2b193db042e0dd2011c3370016122c37493db017e15042b18567030a))) (q (ReplayFast.packedGroup 6 0x21945bb40ef856e436c70c85ef124e20fc424845f0f4a1ef418b93b124f60a3c07742738692437c90c881d0a8250b40b98ffc81df03bc42b40a181422da4050827317310286050833d0e462dfa061c2bd037206d406183008abf4c6c18044378a561aba0a8c55f086d01ae0a884cf00d505460a8899a906b176c620415182a207040e18bd29063155c2cb48298d423672413c2432311205e08c821d00691dce298852b1831130e2b284c28a5b14b43b98429084a3e023b9d09d08623e0a296cf85215a10b484f44e58f3e0bf2204c1b7098d0546264806b82a22f3c29684d302a22f3c296806b02a230a46178817107e10243cb84e5104e309429287730f7d209e2ab886489cb1e5c60a84e528c9205e86d934516f24bf4615415195d605442bc48138a6e204624594528943192c3224017802e128232bc0170cad1d5e00b87568923005c2484765802e1d923b0c0170ec1179e00b85e6823f005c08f42d9802e0b622a1c0170a850ae600b82b88627005c18942cf802e0b3a106c0170419201e00b8f8a900b005c94e4803802e504a0ecc01703b11fc600b94628fdf005c62447eb802e51823f4c0171b751f9600b93088fc3005c6a847cb802e4f923dcc01727251eae00b93a48f3f005c9b64793802e31ba3bdc01719111dc600b8dd28e97005c7e543a1802e0e8234ac0171a11192e00b92768913005c65743d1802e442206ec01701b900d600b8034875f005c2444283802e43720a8c4d302a22f545ed828305d7156c4324283850613544df4283979a0e5c272852f023a12743f5881325b22f5c2e98e2882a313540e0899a80d70a0c03586970aa21a0c38886c3075e14dc245856516ca4c9434f864b0a361d2c9a0841b07a2131c01884db05d605421d7c3af050519660f7915c8c9706cc0c284930ef514862ab8aad263e145a035c28300d614dc1d7c5650a4101ae56e8283081201ac6148c150c1a30bc5e78531224620fc1d7852d8392309a1d7c557075d01ae141852f0a5a2c1c2b2869f00d516069a0851a80d71e5c20484e50f32499403584090f26312c2ea8b3e80d74d1460e8c3d148a1784035452d8506155c29985218d3e130a272c60d0c0e307a261c6a10ee112066838516880f072c4e842ada24a192c9b5406b8a5a0e5c03586490c9636b44b1428396020ab420382830e2212045e981c30c7226fa240c7110392070431c89ce85070a0c30a840715ba46f424084b797a20724619448195d612042048797160e05e42618b090b0212da261c1c916f512de15b86950cb22012203c2ad0d2e1a0c14186150a76101c9f1833910ca10de00b91730c2a1c442b092770c8212dc9f242ad855a2c021d7d3450d3e30aa156cadd160e2c0c20481e509021e5c5869065098620fc2a093450d3e2c22126c24d1fe50a0e1418afe849b093440b4283855a1a5c34184090d8613946128c29185a0a0c23f83af185618bc34f93d70f410ebe5e784050c1a148c38884370c7227341d7855b0396309a21bcba7179e1e5c5bc87990f3e4ff451f42838506101429183af875e10da272c2ad081213943dc8b0289cb30d424084e50d3e15048798c4289cb30d4240852d1882310c2c284e5050610da272c4050c121e5c8fc42ad88120ab460a8c170902306c5d2879709ca1a7c2a08c1f0c0e130a272cc210a42306c60e85d30d1a307c30387aa862b17842e98a44855b10243cb8315186a309461b92a70c1a14b43cc92650fd20ab218ac7cb0812148c18a860d0f7230b461784050b0637741218aa10fc2185c27243af8c3e0eba3f0c79726f50c5629187cb08121e5c6148c450902310c304840510fa43cc2a0869f18821a342c283151bb51f2e5d68ba9174e1ee61cb860d0f391eae3cb86ae82830b140a086608f2f1af42394793985e4ad4622478d8aae38d23bcc3292305152610f92e886db0db41cc45298a660f12038c5351bd50096266830e802f00940e0801680df113c1e4406d8d7e4faa035c60d0a51009643c84d91189005e036892f00d6005c0128779040901ae3c6806f00d6227444c406d8b5a1e4c35593350f1a01b4038806f0a9101b6036878d00de1eac19d82f711ea1e5c3c947ab8c3e1e34038806f00da1eac47a82f70b6a1ee43e587051bc11f2e3c9882312711ee62d693330f251eae3c9878d00de1e5e88b88988f2724d438a878d280e1ada3c6c47d123d175e33c832b286517562ea85d7193a178c62345d78bba175c62245d5948e29b42ea8a7289c7138c798888f21a11dfe33a866b0ce219dc91085cc89c7407c2718f268ec31a143638ac32611128634393390942179a3aac58b03b616923a0c35b02e91976388863a89e713cc32e45a18322063c00144f3832e063c7af426989e63e3a126c78d04d1066e1e083bd0c323da209fc06b00a2076c1268761010e088412c80cb01a2438c353819b0b7a1d541bc936d006a04fc1068765236a07620cdc06b00a2076c12687610442021c06590e3033616ec3be923b040a1d543bf86a70b4207fc861879319d20af43a0479380d601440ed824d0ec2088404380cb21c6066c2dd877d247608143aa83a520651dfe1d38ba28e830c64609419b80a2438c0ed874104410036451800d03351dbe19b832c8d0319fc3408c7a8ecb4304819476187fa076c3aa90e28eaf1b1433c84918926124401a475580a2) (q (ReplayFast.packedGroup 6 0x433408c4855a70e1d548a74853841a085c0108125000a0e941db879f0d56051c35486130d0a169416786730cda4e1c26093470a82217419d875fa86a0c02260cdbf10921ef40928685270a0a8ca1a93890676443c0f0836917b107862f285d90ebe087a002c1250c26168c01084c10fd2162433a86731eca078410681470d564e1c10b81ff02da046400293470a8236841ba8441087e187c13d8722800b00149c244c1824a184c2d186750ce63d940f0820d028e1aa402b821704464e2419d885d0a8237846fe8440843f17942ec8a64842f4e9c50f420d8d5604943eb8dcb00be161c35386130d0a008422e84c1041a13b49e7848303ee1eac20c87ef0d9e50fc8b38645010a0d843ba863b03764cec10f9304841b133c0a386ab024a1304353858708ba1f5c6e5805f0d0a00841de867b027e083410b817089831f5c1d9885309d9035e2c386a70d0a0084632935501ae1304983485380421f5c6e5805f074a1e7c34285870d4e1174429885510af184c36386cf0da649c41b08dfb088a09ec88e48558b0e1a9c342802126aa165406b924e90a7051c3538dd7041a0c022b0c6a306b61584385484d8c1210149b1484b908618548f88446908f491c31d483b8922146a286c2bd0a1920d629986ea90570084415450d8a1a217a2f4c5e10ba614ac877860714e1049609285e909a20c52415c617094117a609285e90e5720ac39585030396201a415c5d30bc246fc4c481cb1469201e60085db14651d7e0e48a348bd3049426c83148b87170c2f445038a06298a395c9870bb627c228fc51f14b91bee24184c68dbf3ff4231825e8bd329bc2ed8c9e8b87174c2f08a748a07176c64643158bd20c542f48835148512de25a830084bf121429a825e88bb18c41ee85c6883f122c2b3933a880f34a479043af8a5e14c4629438f819e03442b842738d0e1b142428678824b0494265827285db1dd491e42e98d0e0ebc3f7412584e613640924195a7660eea092c41f05da117413983d9024a0ba41c787a10329049613983d905da117435381250b8e18bc0cac61f0a820dd44f7412585da107c2dd863f054612d42a0845d0d4e1aac18782fb067621744f78711237a2d941ab81250c0a065409e872b080d107e17686a704e61aac1ec8503096a4c1a17cc35501b90bb622e82730d4e00841ec92ff096e0bb4068865f0c620f5c236863f0b1a16f440381d71e3618ec36d875f083e0eb499542ed84e60f6435382f90b8619dc17684c68b870be4139845d096e170c30f86ab061e0f6434f83e10dbe12bc37d8dde8ec7008c14546df843e096c34f802126760d8406e80df0dbe253420e831f1c0e386c7078e171bc606bc03480950532255a36fd23b063e17d636f86d70c89170e17c821f04e611741ec92ff0d3e00841098ef5006a19cc99d80dd010218fc1ff864b075a142c62b90ef13dd0be613983d925fe1a7c28182f8896f0f6425b86310be912de15e83d925fe1a7c355830f05f212dc30f85c30df70cec88789ee8b870af436386a71bbe12bc18f86df0dae1b8c32280270ec512de1ec86a700423bd433985bd26760bbc6e6863f0c961d8a17cc6ab061e1a9c01085cb27860be417e861f100e0cec669910f01020ffc02f889b14351176268827288b328ec2f08c06880f281c2f08af487770a1437d828884e709cc26782730992101a139c31b04e60eea217c64b0c7d101e18d887f0bc217942038c3a8777072425b42cba6fa11ca139c2730c3e4b64165854106ea1162165c4d50d560c3c139861f0d4e11742e182cb098e4f54082842e859709cc26a86ab061e117425782ed10ca1aac18783bb10560b2c4748e0d063d117630f86a7085e443c19d82f705f212e4281442fa5b21162139c8430776135496c86ab00420c3c41582cb11d2429413985590aba12c425a80dd21363fa431f909f01be11744a68d3d1df509ce1dd882b0596383421786a710760bbc17482730b7b19cc2de84c690871c5c047483b877620ac16588b3143510be35385cb085e06f2415c5e1103b1794583480b829a048a28fc68b0a3e151440547238dca1b6c31e44c18ce613049e145df8bce12a21ebc63107ae172a25bcb050bbe2cea22ccb0f0bbe2d2a1c2c4850709110e10f93c2870b1a1c3628458869307245ea42d78d761af465142d5820e0bf2169d13d24d24b6a15bc48d100909fe2978531182909ce2ca8ef484c71e4c3a4424f86924f7c2a2817904fe2182077c0ef16190716297852b184d05ce2fd818f255d03be03580a101de05cc0e284c91b7e20ec41f883d0f4a09cca168179096d07160358bdd05aa138440e417396d207040e489b309c22dea077c06b01421c8c3478173228620fc41e87a50f36098c0a98385221e20ec15b882b062e456c16b82d3034a075414b81c501de1a3c8a1883f0f2e1a4c1278dff088649ac5ad483b9732117e0e48baa870b2f7416ac1c9187d098e27681738e4601ac26a8172838b36fc42487bd10ba443c22f883f0f2e30a45ea906506d217b413181c5070905ce34780a1103a36fc42e910f107e20f4424845f0f4a1e6c3de883b056e20ac18b82d505a6024c080829702e649ec0e08d3282e705cc0bc8e9b17a120ee5cc81c1137120e65ea81c113a120765ee81c113ad1c8e03580a116fe2df45ac8b6916f21a2c42e852f0a82093c0e4860d16f6) (ReplayFast.packedGroup 6 0x7149f382f3026617940cc42f38a22372c3eb805f04fa088417941338266281a0e2c12127ce372c0e287d700be161c00281ff03b64c4430f8a0d0bca2f3c61885ef16f108363288496838b0714363820c849f122c40241c5838a1b3c106c1211b961f5c02f86130b0e1a1488881ff03b6165444341c5824200149f3837501421aac19c835f27ea372c3eb805f071a161c342867d22be07fc183820d03b638241249311078a071430f853708e6093c191437582424f9c00285e51b961f5c02f858703fe076c50d93110c3e287488742f38cf60ef2127c2f30c162a4c5448a87049e29f2179c67d06ea0bcc3ce8a8686eb1e7456f432394f6182c5628a7b05e7090c89286531b3d087e10f8284824b1c5c7b94121a61e2074509410586ae1a2206bc97d0bb62712002c0d70996049400286c301ae1a8c08284c9099e0482082c4830d0a00842c3843326aa0412174c52f0a562c8a0f0c87f0bb6130206bc5df05d2001435181250d560084309831301ae0ec442b847703c1035e092800505d2184c2ef871100421d04322864f01ba03e435186c30d56035a174c0050d86049434283890f1e0c8c174859f095e0bca174c323029a051c3c78021024a0014726838906ae177c171864f0e22184c35186ab0b4619cc2c487e907be0ba402b93ab06ea156c6868117112d0dd638885a7268d0c8e3c7800507120d5c2ef8021024a295c35186c30d0a1aac25f838d0b3e017c23992110fee19e43158ce90eca11fc314851106464494305837515011fde15f87f6897f193c30985a30ce619d42c4858b07be12fa3c7c389000a177c09286ab087631442c582230f1e051c17193dd113a4d423c7c6130e2231442c586750ce610ec08484bf9bc2156c3c74389800a177c38886a30d860494342870b071221ac3fb82bf03b6443425f830090d7001438886a30e16049430985a3096a21aa1c4c5df024a1aac62886750b1621d41c4830e90af1a14010814d0fd212bc60140d7a34e0ffc33984d90972035a42ac613070e0eac2c4885490870c3c44b47f7800a193c3a0871100be20ac0ff478f89da1c44111885f0b4f1c1431d42e98c8a4664155410585d20e9c08242e98b0e169c2d192d505d118a6342861909f2002c19c45df800a4f9c09245d98aca34aa24ec4910a25117635d86bd19490ae630d82b8888f167c3b24319829a0e82174c6850042168c36886e50bbd04162c383b905d1001600284d1020909fe13f85db190e32045df89f484ff29644c58bbf14c1041600284c90209085e35e87bf28ce182c4fe4105824a001438b8613088e144413e83190c8a18ec158810503fa1fdc13c845d071a44bc3dc9153093e4be429980db030e085c345827f0d5613541878f610939117622381250c26001438b810503fa18ec13e83190042168c31b93370fd104160028717024a184c31d84470c8a0ac413e8319042e14442d585a5225e35ac8fe92f901b6187c0058d0d0c5a061c0828e5c86330494309837d0e2e161c1068dfb024a1f5c1bc90190c620084314864a84fb1c5c309868510863dcc18c91f1220a454c13e82488633210c34287d71b9618c418c83a50492215c9c5427f84fe17640984447800a1c5c09286130c76111c9cb8644888f372c8af8dcb0c261c5c32291990fae017c354858708ba1a14010820d0f56358c2234579992a176c53440d780420c4c342878e800b21e406b86ab024a0014445857900420c4c30986a907aa0c3c0f0814d095e0b640eb915f0c8a1b3c4404579824a008418986130d0a1aac2d2887d0ce619b433385789117035c43c86ab024a001401083130c261aa418781e1029a12e425782d910fa457c30988810d9e4be2440c6850042443431a83a107fd21f630980210b564f041d048758b16088c03b486d81ee21d224ed143107e1f9c24e886d08e61824588486da1de2cb206bc879024a001430991db0d4e372c436802106261aac187841d01ad21e626c800490db0fe409f924e90ab110415581d711dd147e059919910e913060e081c913d1083630991a719561692002c20d000a04864368121038221e2090c5e510fd001626786ab10aa0c3c42a820d000a048410b445f9c5a03621bac5e50bb22852090c1250c260df435586a910fa048433686750b12162c26093470a82217419d8388843f1fdc14441218d560494309837d234e37dc638912f00be0ef40ff837900164d1c2a0885d06ea0cec30f850d0c7e15041ba861f0d16450c42487bd054618ec36d8121043e21e493d845e843f087c28f487d8d561aa4092861306fa1a142d2866d0cea162426093470a82217419d943510bd2156355885509d921e67ca8a2e90ab04941068613028e215443182c1057a169439888712692459c358817090e304fc0b844718f3e434a10fc5e50bb2087c2388a4e8a3f17942ec851f043d21ae33a886a90c719d4431478b8cea1e2a42cc02110b121be12c93dd0b5521b643685db0bca274a436c97f0bb22622435d0e30601218e33381e090b300d43f48853874a469a3c5d1110b490016002820d0d5604943098685004213b41d9848310d21aa47b285a300b61e2c33687e90af305343c741e18aa60bf2002c4cf0042049400283a5076e1e7c10681470d52184c342821710a6167c42a816d10b21d549c4833b221e07842bc8bd890b31e7c01a8765091e))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc39a42b38e261582141c58910a509fe33e868084f7121c38c426b8daa1b442fc828a84cb19fc13242678d8e1f92131c40104d5086e364821a849f007416740078346001a0a1c1a30285085e3ff87ea802b025c00a41e1990650420c0cc830fc105fe3c0860713ce270c21a415f8e2e16620a5c525162504ce30b823c81af02c402e84488183097c20d80db025a1b7a05ec6c5228a093a05bc0c918b206a426340a18db21b74142408184f602da01bc525189d005e29785088017002c265801680170014050801700160ac406880cf10561c4431f86370566028400582b10c7e187c06880cf10561c4427380370692443c0604037806e002c06880a1002e033c4158711056218fc31b800506c62ee42fa84e700421a941ec877f065a5084128867b05061fc4a0893b6806f002c0508017056202ac04080fa8017001400580bd044e028430b80170c06347401b80db06c60f84099946b05b60eac1c3827d0cea052c3b7815f092e46640c0841501ae09fa0afc8ef0c8a1b6c2cd414ba4c209d447784408267002c05086170c0602f40028132817b0014005801707ae08842c7865e806f005c26880050142005c005817f054600840af82d9003602d40188511017a089c30b86031a3a036c1b183e1228621243de814b030246e41ea83ff071a07848dc86ab000a0c1c01083890fe250449308037113a26044bd8dc91305052e00280a10c2e005c3018d1d228621243de8c57044e036c1b183e1066e4fd406b8d93042e0cf40a54181800a028430b80170c063474355914310921ef418382a300420b64018801b044e036c1b183e1030209b43f081e181ae085c19e8afc81af1aac002830701ae443c42e8f7f20964254078809100ce0a7c458418180420b64018801b0a2210ec31687f10ef65044007892a82ff005c050802102be0b6400d8005001602f411386ab09ce0c1c26c91b90f0d057e0508617002e002c3018005026602f630b863107ae3734110815f017905f60c0817d0a2e19dc77b417d830214620a5caed0c1228dc2ed8c088243192c13683c281af001418d85db1439002e0508617002e002c06b91bd09a20484249872b0e22008416c896104ce00c420d817f0a7d048638886170042192c3e5863c81af028430b8017000a1aac010812105b2144400d82b3044a098c2498127061646e406b814b0c961e1a0a5c2c5091e052c0be811881af0014355830b00420b6400d82b32372049c06b80371a5212e443380b5112d035e0f080d686371cf43d942b38a220abe11082ac8243028400b8005092604cc002800b07b2048426882af05660aee331877e85671a9477b83c304a20a0c26381b7272a0cba157c0050d560c2c093834906be3edc43f85e123e904ce68e81330b85098e38b92f882670dd40029143107a437c15d85db0ba604cc511412180420372050c0170996005c26880a082270fdc26340a1802e098c0508711000a1aac249831b0c26180c1338c57056637ec07b830d2742044c2ed887e8227049c0028121055e044c0018fbb085a2c62159c711056637ea249c4d9002d05fe249856b02fe146a257c7d10b660ebe7ad8f9e84cf184c16d83ab070e3dcc8cc8589055505d61ac8174842f00145c985db1451048609089fd0c1631b2050c31b0142085c38b8dfb0c264e5c13342178636170c050801709ba0c6c050884b0d560ebc35d82168143005c26580a086eb201c2e985e1146904ce89e862108e5028618d80170266170c2bc852b09c20282099c0050636347425f831b002e00142708133095e17a41ba880689f3060c56a445d83064672050caaf000a34746c980a126be117227ac2c50cc112fe62b90ef097e176c0508a510c222802270c85505b6015c28f44bf8242028463644afa37e140a24bc2db0756466422042178a16085a22cc52f0a62316a099c69308b214bc099437588b20dd48774459a1b621243de85ef26d24b6a19ed2db06d20cf427a437586ea2a543038a9686eb182c3078b8e869300143ad83750bc211641a4833d14510f2e02d80348763182c6514375800a28742f0875a818311640e480c0869328b42f08bc28637005c9208262855b1a948e4426384c6005c15685e10a5e14ac59284dd16750ab600b852f0a56283426e8a1084c70b2c131868f0f2e4daa10bc00521de4dac3478a29000a085a131c0051406085e2f08ad0826700145108b84824318443048abe8227044c41f91430c8e0ab45c341138fce19f43df81330d7a31fa00bc0170795028633e9143042e20fa00bc11306360484010861b279e02849f380168143161c7de8262802f044c18d86ab000a0c1c1ba80a106be382409085871f7a1444010861b279e00d482485a30d4a1d2400b8111099e3f9c12c81291335098e363826282270dd4090831b09761f5c1dc8613279e00849f383b109920d243b9811287630014564434986922a7c3048aa28693182c3088c1e8227161c3cb867d109e48642398a81161e044c35284830ec22b7218dc3750636048498784e110710c6e1ba831b069217840e48a4086930d2461d438b8c3a17c21bac12109920dd21c4c33706c61f821bac1210bca1f3a191c27b0c7d029605288831e2e0fbc79142f3a7063c041f690a684e7120c29a85130a3209cc2b3838a841b1a2c37c41c58d0a186427c4133841a0ab2090c0050242) (q (ReplayFast.packedGroup 6 0x1acc41f87e703920e4232fc685025e01643b241418046186c111811d028e1aa400581410c5a197c33a83010676096c5f087268cbf008c342812f0c560d562498d6a82830474011861b00161a1415e8373277e1434315833b06aa1624393845f02da0a8c0a0828d050a1fa405583290d2a158c79046538ece2bb22aac5550016194a2aac6130d0a15540058655002f19f435980170c79155628d85551a1a036419c46538caa315c328c797196118f64048cb0806f1f5401b868b16a1064e0c991ed0d5d18a6339866d0f210c261dc83a70611184699c87308183030403841ed857e07b21c8cb23162a2c141c893bc8bf303e414640c1828a03022fbd467107d146662f85190f7d17be3528266885f18dc217455f8abe48d228dc7170a35052635181488bd3079c11145e583922a920a4c35b02920c022f0c7b103120a22278c6a322d60c02125c4f10eee092a2efc6c3228117568868cfe8103015c04045c38d863dda2dec48b180516be00e80b28b37032c04243d7891e0f5a2c0cac103562aea098d183036606d4385407b806e1a3409840378cfa1abc3568017802e14bc01b883e807b00f403d4579813e032c215451590824f1428a45098c921422261c5350996130a2bbcef3069112666258c21080a30da1b1d3951caa06dc197432d865a0d8c19681b32235125e24b84991d2515ae3be86448ac3123487a4557803e00cc04f87570f6d15268c282848a5312c42c04521838607045fe451f93da07244e4451b8d8a20d228cc5250a563172284c67f2661140e0c38e548a0313044e244fb9e0a05647f644e7813e0264296893e825304a47f344e387b60aea116c22d2545125e0ad81591f350ade24b8ea8809b428415b8034808f011c0268fc489c30f7423644bf80620f0224cc1551d510ebe309858b0b5108b6279822d075d125e80183f11ff51206768904f07d6414a238c0e90399029605284e2885b3cbc77885f71e690bce179842c86a716bc1a988851e0110b678290b107d642a21a9d28107c63bea17ac67f05e90c5e85590590b6642d2186c22305f90c263f48470806f519c01b414b8a62052a13ec2b30d4614cc13e85570f1a1204232841b0a4200c40c242878a5e1494590427d86ae0c22132c2bd059e1e7a109c06b161d071635191cc823b10b408e8acf023a14020a8c6ad107e49944078264823b11cc347821300161ab441e90df107e1e9435e811d062e133c143815109aa0714558827d03922adc54c830d20c909f634786ad107a1e6c9f381c915322acc9fe89fe838b1a3c356883f0f4a1af4305888917660d4a0a8c11d04fa084c347800b0d5a20fc18b8287092e071441e90df0f4a1af40e4906502a22b841868b42838b008c0e293e70d1e1ab441e879b03922b8459e93fd1421125e26781c909aa2c8a143c213023a125c26a800b050e182c87d449784fa0c5c36386850d1e084c00586ad107a437c0118249092e126446e8b43227a188459e86a50fae372c2c383a5076e07ec13344998d0a1b1c01182490c2a1a3c356884510324f9c388864f02ea284459e88dd0b0a192c9338aaa892f0724109428b813a02641454351a1863b42186c30d21b10c5e08e84d500160474143860725b90a1e26782e9050d0c362f6913c842704740058213099e135434986bd14fe182c6584213823a1354186811d099e1af4347800b0d26084c18b8afd0d5a1abc41f87e70fe62bbc24b83510fae0e349d744978bd62bcc27d8af0862f133c347800b27ce0c5c3568351908a206457b8351140d0c5e38886a10d26187c383854115de1af434786ad0d5e20fc2f587f319c62bc2109c30d004609f429b89610016047434784cf0d261af435686af107e20f43d290df15fa084c18b883715b50c5e2f6831715b5084e29b91450916084c24b85768427187c3108af70d4a1f5c2c38213076e1d8224bc541014e144a186c11d09aa0c3400586930d7a1a3c90e86ae84fb047426a827c890f185c8c3442d89aa047213ec68f04fa1af4005830d18ae1abc304933c861b133c08e427d918e1af4347800b0d5e1824576415184fa054443242d38d7a19f496142878d1e1af4357411d88e604744ca81c1023a2b1a11ec1c315390476143800b0d1e1ab442487bd107e1af4355830d0cfa1f1408e82d3085a07044c6860b054e519c83292db133a267c4d68613047a0ce4418913502ee0e2688580d885a704743e2868f0d5a20fc35e8a7f0c1613248328aee823b1f1438b86130d0a1a3c35688490f7a20f43cd90df107e1aac186867d023a10b40e09467133a14ec1698cf3135a265c9f393fd071110b60e08978823b1c5c34786ad107e1f9c4cc842d024e2bbc08e8499004634ec2948af0885b184c011823d8a7208f4243842c8927185c15882d1050911063258284850f11041438e58890f2fcc20e42878882002c34786ad107e1af4303848720ca0a1a243c4c926f1114e2958cb08883002c355830d0882049c4cc8aef023a3efa220c4c90f1110d650381f314fd10b611e866f083a12a426e91e887af44e460143d5880217621e1c7110b310e2657b81c1134d0e1e4f389c317ed030e1aa80c286eb199c2de41518aae05421a4c7170c810c5618a85d481e703cc229421b8c8e086a127c02b049d050e2288142866703a4199433d85061dc218dc58f0a910c2e0d98778859f) (ReplayFast.packedGroup 6 0xa541479059208624342118c590086065c29b901d1f6a04340ee83ca818b08c482880c520a611441f480df04761cb439b87fd0fc60f3211dc07307d208ea118d05308a20fa43b387dd0fb6488c68a873b0462411407b80f91eea3b4411dc75f0e1908c61f490531b9e37441498295051e412c82c904304763dd42148043203a0774185904d00be08c476885b90da90c2e75b84ef09ee0c2c80445b981a2032c1bc83f9006a0f7c88c85b9267108c611886f08477410c82980f51da2415c11d928f20391d9e1f4905301be11d42148f7501ee246c8224001a0a6415422883ef1eea03d43b28ed120a60fa406f875f00c61f743ec9223000e000403c476587d2414c06f847a87df414c82a845107d2037c04884b91fbe01940d68623038e1f642778475084610a43b343e987c2414c0688dcf1ba20fa482b83f507de3b4482680f901ea0de425890451eea0f7c25c84ad20aa15d40d18fdf00ca1db41498295051e412c82c90431a060c943b2476da0a6114404880df24ea071c211842909de1d9e87b90508ecb0a3c168904287d3414c82783e920ad0fce82683f320ad1d8625a83648ebf12e41b2475d8322402236ac1971f691866768836502b62d747da45018c321a7434186c523b6161c2bb8e4089831304280454f8cda186c14190490b460eac2a791991bf5153e36a875d08de153c144475d8d8a4b1c3adc0c905da4a1420e4759981607044f981c909aa324a39ec6850b521b4433c441988ca47f420c91a708b11cd628794168e6319cc33a81188ad314dc2b4472b812a32f2392ca1916922a421d8c3b115791c762e79105071d138e01684e300991c6615e876e8e27002c94b459b8032166a383c1fd03f600d2107c20f0e6d194e0b882f30ca51be633386750ebe4f2a19ac79306691b7e30987170c7647f48d3837b12191b6619c889106691b2633c910d022a200a349c0e900fd1a3e6238c4d0c42312a1ffd34107fd1a06309871525f119fea1a831f05ba0aea10cc6d9043110d621a8af48983054c26081c317f1199602f8059277518c631885d08a4748a431d449d8a4612721d3c483074e0ee43b04661819e0d7232fc44d084a1c9200ac0150eba1c722d0c0952349116e8e791af08b6227c3ac44bf803612fa1f5d2a30b420fac3e8465397b607044ea465180c601a477e42d580360b046544145828a048c3cf82d48c9314e42be4647a09e116c82a463d800a208a314c92b0b45175e2eb83a08c0b02c491845a18b423db47d545fb8f3e00d43b290cd0b8517de34286730cda162403b45e58a2200d40fe833c80ef1aa43cf80770069175e11185558d5215522e1c2c125bd16d624286c50d0e1fd43fc45978b46169402f876489cb01440b284e48aef0e941db879e8ac345a44c6455585824f622a4d35905ee16d428a45318a7a10fa1e7c3cf259e4f0a28cc61d0e82193c38884a08a2f036c31b45098cca4b8222cc03325cd0e2e0bc85fa86a7008c1c5427d91ce1aba00bc037002e2c5c0f2c017006e139c23986bd0016492a0a8c0230671005e0a88017023a06de00288e70ca1054600b81510c0e2f8a00bc4c902a20474002801708e62c5435e860708a5005e08e8005036e0794365845904fa005a0f2c11d02a206dc0028b1f08e609f4303863c836f04740028c7903ca4b5a0a8c53106a600dc306811d000a05441c9806b099631e4284811d06a60d5c306800502a211cc35e86af0d1a1e840db43538a620474002803706a6183496b8afd02a20e4c10984dd26b90d4e08e800506a51426908850902390d4e3068c7925ae0d4c0a84509800a14c43068cb082a319f40a886490c8e2412273c767162d1316307860d1505130e341856082930b040a441ed8b1e07b224ec6bd1099110613d88168723161c431435ba4b2175a09ac53502690d5607888b086a70e5c59643198436142435741b796320e5c59341938eda21420a0c09b013e145a097c35309cd00de6e5803681571ee424e4077829a0dda01bc0ab006e01dc264800b099e04bc0a0867d0d66146441f41418cfa1acc2fb8780825f130c2b28596815700dc26784c9025e050403b811d006e132430286ab0bca10ec1dc8685004602ac2a48c7503ee0b420a0cbdf03862702097c6090f0101de01b84c9099e27bc08e8037099e31442c5800b04461324355830f00ee0cec411934f0f02188426040ab804619b435486130d0a0ee42a4809d0612133c0a6830f0c5100de2aa8023023a1aa430d8685006e02ac38887410c9e258429f85650916455c9a585c3088102ae0a080372782155411186ab061e0474354812f057a0dcc17e814d05b213b201bc6ab02821554011830f2782186c08e86850a3600dc3a08785098a096c3168549013202aa01bc6850aaa008c30d851b2782050411186ab061e0474354800b006e194c09782bd06e6064c17e8319087504be01186850c5a026469b841d036e04bc1aa865e836f088c354862900ee06dc1b041938d0a008c30d851b0e2e0474354800b057a0dcc0af855f06761c9c151828d0aee190469b872905f2187c234822b06a6208c52441418aaa008c08e861b27821354330814106b60d5c388896104b618b429f854901322d94055c0ab0f95050626a8c570016064c26c800b0aaa135432993c102820e42330c0230446217c2868675092618b46b5812e8723))) (q (ReplayFast.packedGroup 6 0x314201ed3f31b1a197a007c00707c20fe4768905701da00443ee922300fe00f49904009801213540074011884610e402184748013004426c8008807b466444e40098012049a008c01100124c52008c011209a0024276816b1da200f400484ed02d63b4400883f2807b00fc074800700f21cdc3f19053007a214482a4011802200244844011820e3f7c00484bf0022413c02784ed02d63b441999052809f001c0008dcf1ba2136c34d93e926723b442cf9057113a0fb44bf401180ba00246e78dd112a20de41de842300224024484802f01fa042c0838fdf009e161c850404f834a0de40038dfd07be2f2c5c49051089641545ad84f70e9e46dc68a817b081e0c4412d91d28023002402e92c88013132c8298009099e013a004c4cf20a6129c8268009092a001c00089cf27d23b4401f93f30e5a1cbc8e787c106da0e641ce904f0022164c03584b113ae12e482a8547243e3f7a004c00107c60fc482780091da1013e253904d000e10c47ba922d1da20fc44cd400f8992049a006c107069d001e0a98001000e3b440068fdf02aa241c7da400da0ae054c0038ed120a612e45f984b5209e413482a83e509be1c7a003c07306ca12e4039815b1f6a0d940838153000e4024091805501d5001e03987610c8e001c82a81a302b63ed41b2810701d2018c0a98001013606c49ca82ff001a3dd404881c3263606147cb84ef05f2410c0e3854d05361f3482c87df08ca414c2409051085211d2006c09b025a003c17c9209037d001e0398365000e3dd400682bd032234a4804400d800e3dd4039836502a64e543ae400780e6056c7da805506ca041c0a981228003032c06780010cd6001c7ba80f51da200340a9815b0c323ed402a8144801b001c7ba80f51da203dc822800d20aa414c1f480c52086013c13a822b041e1a4a062c063012a0a3c1aa404f800e3dd407a8ed100c603dc822800d20aa068c829857508a2000433a866b0cee037c6e781e904a60d6c19290092096024c1b391a0800f065c7da804f019e0644003404f809e402406280eb83223dd2062c00d0002013c7fe9009031e3ed408588fc809f414c006905508a2000406781150be60614825832b057a06bc821804f1eea03d407b8ed1208a03ac2ba83670ed611c40a98618809f00042f9904b022a033c0c2832b053a410c0069055035e414c22880df009e411407c8ed10aea018c1f7894b018a413a027c001022a033c0c2832b208602542f9904b053a003482a81af20a6037c1518261021a3b442ba80ef06ce065c0e68fb502a6013c5d8410da0a6003482a8451000219d4335867707d2037c6e78dd100e6018c01c88bb01ce1bcc115905108621b2482640ef801a415482983e903250036829800d209a04340778ed127e61cb48d7871f01e504363b080ef81e6003482680f501de3dd2006d053001a113c079c4b1209d0036000905301e612c425a904f1fbe058c0068ed12256444c086400d82c6413c00083e901be033c07c9045033e003414a828f20b2410c382832506c1058e0a98bf302a6000476881571f6a042c1a7410d96b617cc80440f3a0960fa406f81a101e63b4407c9045052612c425a904f1fbe00340a98bf281e7414c01ec4b1007a413a021c44d20a1001e007900880030004003904f01e63dd40868043209a03be07c863f00d2414c227843102c6412c1f480df01de41ec2b98143828611d20b1c0f9208a02441f4905301be0a4c0d0842081df414c21883e909de0644804850f09364142021c10d01e63dd4829800100a60ff40218423085241441bd8735077a4024253818f1f69010e08680f9208a03cc7ba9053000e413c22783e901be03bc80e88d5008503be086800107d2034406780cb1b9e37441fe8053096612d4255938112760bf431a86790b3e01ac65483bf048a132422084cd0ae2060c077410d800e413c086800082871f748fd871e821b3b4401e905281e7414c0008007209e03d4768803d896a0ccc7ef40078962000682990550aea4154000904f000e3dd4048806920a60fa41aa803d20a611441f480f31da203e48228293051e412c82187650fba1f6c8fd873b021a5034828410da0a60434021901d03ba096c194875c821b108c218890d06f64132079c1a320a611441f480df01a203143ee880108ea108c214843120a241341529224818b01cc1f4905323f6488c386815306ca056c7da81070e3e0d3c826403da0b201a41f49053007a21443ee87d9018a1ff43138142818b0fa48fd8916807b024482983e906a9001e000904f20aa001c82a905106e2068c07b904500d2414c22883e901be00f48218e3309f900f682880f701ea414c062928f1da208ac01e901c818b0dc4829845107d249fa003c0f7208a414c22883e901be001c3968737235e1f8c062847501e60dac211890d20b1001e829845107d2037c003847a818b0fa482984510791001e034905308a20fa43ee87d923f603148438006818b03dc82280f51da2414c0688dcf05260a548259059018a106c8fe836b0aae20b438191d4818b03dc822828f208603d4768810d20a50006829905508a200041189051070203147ba80f501ee3b448228295051e1d9482c90430fba2434911810d815e10e4894904d0456058a062d05520a61144062873f0fc61d92062d055000208c482883810196031476880f9208a) (q (ReplayFast.packedGroup 6 0x13ca0a2cf71032e3ec2047c1550a6e03e407580d9082e16dc05081452462023c6c4833500ba13ca0aac0a10c2a03ac0aa80d9028a056c07b83d082b7185407c80eb0a6e1b1406c84170b6e03fc5dc86ea82ab03ac2b380d8828b185429b8578828715844d2413ba8b6072421a412d860e0c5408e8725206d043630a84450856041e07b939a8207303c6028321035503fe3718663223503e607580f901f7143c06c40f9814203ac12a81eb03d2036448a80f90c2a1b1431d87050e020cbc371867881f302840758615082e036412a81eb0c86105432292f91baa07ac0f4801d0a6e1b142b3869501ee1d240cd923081d718542e780a10a6e18548f2842a8143185429b86c5066e204c050817d01d61bac01380f9051a0a1405786570c8103e605086150a6e0cdc36280eb0dd60f1440980f904ea173a07cc0270cc60cdc243861505121dbc05784890c8103ce178813a81d7028429b87110e2e01d4077833702fa02bc69680dc8143204c19b86150a6e1b14287841501e603ac05086ea81d70cdc33180271dee446c34a80af01d5028620a8813013e028407ac5670c95028607984171026143c04f8537066e1854050912d006a200c30240a1866e0a3405080b104a200d2079c813122a105c20a850f013e1b1429b8337231a1854017801b058a085c77b911b0d2a192c057828d246203cc36b87110a861eac354814d0b8603ec2cf85d502d204fc9ac40f38a6e1b141e290b881df18542e740eb866e1854144828d2462094440140df81b6034406a8f1b07a1031624e847281730d5c15e8688814f0844000409385d6077a028c4730fa625e200ac11d001611cc3558999061e01446e59037134a158430385830c2e46f44d69131107e20f4424881f21be1ef4048861f063600544cb927b0546096c0ca4015823a266423980511b96269400586ab061e40dc2b086070b06185c8de89ad226220fc40f883d21be024430f831b0d161bdc4bc81f10d7a19f443b809306764adc2a080a7215e4084003901104c6005423f81030e41024e15e8617237a26b4353909705f61bd425a90b28123083403985fd0676265c11f871880a311cc0f78051134a080430385830c2e1c4c8de89ac80a31aac005830f1c3e388408e86a7133221ec2c387d727ce017c4d69131107a437c028861f041a01cc19d899711960af40ed804c80a31f5c02f85870d4e0c6c2e385c903fe0de4028848f0e0d01fe339859f095101e61a3800080e70d0431e406f8c9637ea01cc1c914cd004e26b8013000a2864009806f0002135c15680050eb216cc03980110d5208d477e83130379004e01c806f00020b2400883e11e0a01fc0098f8700f241c201cc011083a01bc03580730aaa1aa434280570fd20ae48af879f26de0bf2009c07f00223c1403782ad00d601cc00082c90b260f840ee928f0bae3e1c85180390de203341b7872d0e5e420485791bb0f820a4410a80130736108c1ff407f80fe051c0378011112a01ac2aa84cb1c9a4664399407f80de01cc354831305f901e65ca86f080e7027c01090af01323e1c05c90b108522332037c06b00220f840ed806f0b5a0f6415782c90ca201cc04d809d0132027c0108f871e0a41c485790a920220384a1884550f9247ec889885b1fda0bbc84b81a7129501ce342806f0b0e01ac0ed82af002210749aa83a10fad01be871806b802231446e5806b08fa17a444e406b89ae0b6c01b8a1880a31fbc910401180220ff421d4011802204fc156805101f237ec3888ef280a3014403540118022014403787e905724d9431f406f80a2032c035c4d9237101a63ac865b0079013ea07831680230ff4008403d981a425a008c4d9027e11f42aa8031055a014426b87b1237203446ba861b0556106c3d8811d0eb200042968a5304222e02007c0d3036a1cc401a400988d61c1431b40078652096a000c001009e3dd4003904d0012108c6b5400980123f7c00884b9001e013c7ba904f007a12040b2922c807b010c828837123f601bc829401180d2414c2ba80f1008641443ee9102801300247da806920a615d4078804320a2115c23c80ff0fb9001e007804f1eea01a4829857500864144003803d06a1003e03490530aea010c82880070022413c007904d007a0fec768400f8022413c0278f7500d2414c2ba8001001e35aa008c3e1009e3dd403490530aea03c4021905100020dc4035904d00de47ec008406b808641441b8806920a615d40788457084a11d43ee91fb00dd00463ee80111ad501a682a84b100d601a4027848121863dd2034d0550962413c0219051001201a47da406b8962413c021905100123ed41f08069896a503403f8fde808701ac03c905300d241542ba845101e2108c021820880d303cc03c9053084601cc82680df2012024c0ce8069018a024404f800101ba06ec825829d0526411413885af04a901a61f1844f00d249b206fc0c50122027c00081b501b9031603c905300e641341f1844f01e2108c82a85750285024603c905300e641341f1844f01e2108c0048fb5000e118c20a90550aea11d40c787d92012116c98d8fde80ff44544174079a0a601cc82680071a6e3b449f9872d008701cc82691af239e1c7c021904e80e701cc0354043896241540048fb5000e12e4021407380025172035cf75009f002436a40438f4e3f7a01fcdfb0efa) (ReplayFast.packedGroup 6 0x1643164049861e0c32020c041009239d2048c03907110206387869726960d5c15e84b6802b02040ef801509a626aa040c9a50056077a00ac6ab0029014629d84bc802b26ac0288015134d014623985830c0e26ac08e8999268a20fc41e881f21be02044d680510c420242040c4730b06181c005868d21da07bc049801680a326344d5868b00a1010e242837c805700ac38b804280f71b2c03d40639896308424c8c6b189900ae26980e109a202cc309871700c6020424c802b0fae168c05285890a4500ae05980630e2e00ac04084d50afa14e4150851d071a11cc58e8c67080a18246f98c72810302cc38b86130c76025426a802b00c615f429c82a1024e134407080811619025630993910ed21062040cfd11f9e0fd4747406389aa038401580b3006e002c04a825d061e3c1403180970dbe425c85790b3034602cc30987170afa19148588539019a020409390711f0e399414c80e6812f1354309800b061e025c0158717067615f431d85390c3e049c41181f51f7d025e04a851101c202cc26a802b0c261c5c2b992d901f2088c3fd86ed0016184c08e830f0d464d2c78290b3000242bc09890bd00c6068c0748457012e404483884f7052e100a04ac0cb0056184c38b92d9016600dc26a80e109a21914040915f061e148c179809481f31c5c70840cb816600dc26880f901961f5a07cc0e10016103401592e50dd2184c38b86850dd619149cb825681df4e642d240e189a200ac05986130e2e15ac2d2843b0b12014c32483bc812b00dc00580cd031242c478290711f0e42cc078885100c6025422881a30fba1f6431192230b420a643868001212e13ec177916c818b0af42af402b8ab2156c01580c50c261c5c97c87d71b9602cc26880cb89923daa062c5590aba184c38b84a0805702cc87386130d0a1c5c04e80190132032c26880870056008c3b1875b0af61baa015c0b309a6006401581ff006e23b205ec4730c422d5a059c53b27da219429d86130d0a1c5c05e8dcb0166146c37585090cde19b4338854f0e7a06a408640b390ca02f46e587170a76008c0868613018a041c23180b3003e010c92d40c58e2e21943098043082502f6432853b0c261c5c07080c5082600e409280bd0671031630987170189038643286130d0a1c5c28d8413018b466432240bd84f2153c24f40a180720ce203ecb1d16ae031459b40438a66091a01cc0a101f21b7403e8043003a0af456a80fb0a6e00e430a843e80e31aa49d44043814200e429b861500fa02f421580f90e2e1c4401c807d003e007438a811d194e028436e807104ee0ba406c85410b6e2b5433a8043067e1efc430815b0752362c57d40bd815a48c2021c6150fae010c2d4407d807203e4070807c811f289c51c834314f101c629b803900e2023c02a9230811f00e430a80e10a6100e629b80f90e2e1c4403a8039076a0e8c05086dd090a058c3c986d701c202f40b0403981f21c5c174838d01421c4438a86dd011e0f1c081827f025a007400f83ad00b203bc06c82550b6e2b5419882bd05760cec08e8315007104b609681650ce6163c0708161814203e429b87110c2a10ac2898ef302c10596081812d00660f0404783c7014203e438886150a6e059422180e10b9e21b4215416581c20b0c05080f90e221b7430a85370b9e10ac07b80d10c7e0cb431b81e31ba904b605080f90dba058c081808f078e14dc38b871100ea1c5401a8203073e0dfc0b282bd057604b20b2c0f90dba028438886d704aa18ac1964163805e1172081c0a101f21c5c29b871100ea1b741d583a5076e1e4c081824f09f20cf2081c0f9076e0e9405086dd0b3e4a340c080e10142185429b81030855038607c87170e221b7436b80a101c1040e07c87170a6e1c4403a86d70f564c2a047c0f90e2e028429b87110dba1b5c30a808f2486014c22280e181b214dc03a8102811f028407c87110e2a204c2a08163003a007c1db805f075a01640b4817b04462f2c18a816520c63c9c81d8f8d060e0c3c3928435011e03841648153256e0d1466f417b8916028407c86dd0dae185435290eb0a1e173a0b4c2bd060e059425882ba82cb2f2c18a90a882c7185405080f90e2a1c4438b853700ea1b5c36281630cea0af4161879311220c1c2718225113a05120b1c53701f21c5c38880750c2a028436e881309161b5c0818d6f030602f4904863702c202cc22241618c2a366c38e41038916159c20b85b70f2649748754039867e16046538103114200e207cc5371022003405086c50a6e08041e280f91ae2017c0ff82010d0a122c362937e81f314dc362800d0142185410083c522be10542db891501f1010e08e908d028a0c1c3ac815b0422010a07cc201112244a436c85a725f203ce34292e2801b003407980f882b704745ba81c91719051608e80ff807228e2027c04f000103e629b800d20da48246e5861525f103ce0c1809b067903ae0e48a9a801b1b1430a80f901d6105c06c85b7122a03fc0068145057a2094079831f0c75051607f80d9122a185411392210b8218ea006c0a1001a051408e872502ab1a6c3ca41458c2a03e407580d9082e16dc05084350a82209419d8357011e191431d82a30c3e0da493786fc811f152c5a5400d8c2a14dc07c80eb01b2105c2db841502aa023c412835724624be40ad8549028a0584006415b8dce)))) (q (q (ReplayFast.packedGroup 6 0x592049c2bf22e1017e15f82bd0046017c04940858046120c30e80b1043a016c9dd4045a45a17e4042403b9d0e0052001c0450076000a05ec4cb099a006c26780890582120c3438049061e155420e831f0c7d021e00b8116805f04142e185590ada119c23580d10a820504866848f0582006c014802f0212133c26d912f097e03e40798087058200bc111885f0676058c11b82a30179058e07f8005256e286a05ec23902c602f43ac4163800a4adc3938afc821304142e18141219a1aa40848683099a2d3c16a4109820a006c0a08085029a0c3c329800502110506354848f029a044c0a0856d09ae134426c854105820c3c6ef811b8676046a0a0c14d005204142e186a9091e044c0da80dd09a213640a084cb0d72135c354814d020a170c247811302c618540b591bd009105ae6d0871c82c7132c26881410d720fdc354814d020a170c2478113036a4334160843d01ee17d431f8f730dfe15c40c18515060219fc6ef414180d600c60828031003600a401786850b3e17ea024c14d058200bc3548048823727bc42e81178a42147a084d0b11e0a3fb419990a8820b0e0c37382c1005e00a4018848f00361364122816b0d0a1074079807681f31a142bb84468103020432787110d4603e40848b33020a1594a00934b080d041608d87410c9e1c44037811b0e8202840408109022e4f9c62886750b161ebc08284cd0772133c0b141058e221b0c897853f078a041419c41178e82193c361868500be167c0b093550c960c2472f41098876046c9f3810901f2020430987410c9e02843518117028205843258891275105063888dfb0d861c441ab8151078a028408d808101f24f9c0848117087605043a0864f0d461a1432580f722be4e846ba818522aa14fc24184cf0bce210a08bd3e70c261a8c3618685169e133408b91a706fa1be400484c6822f1c4470182e305be13c2084c22321c60eba07cd3e70c9e1c44050810907be16248d3408182361d040a093e70c26193c38880a10d460a0c0b0863b07be0a8c4a680f70aa60aac1db83b30aee03e4040863910be0cec1ab8009022e4bfc095817907d62c343938aea82f30014257875881f3122c2b280f9268d02069f380a110fe02040bc937915d505e62ee84c08103046c3a0864f02c24f9c0508283129a184c0a080f705560ecc0938577076e154c35186c30d0a13b404080f9022e170c3f4936f092e077a0b4c1c900190596010809f013a026c10384eb215d058e18785f682c31c446fd415b82b6263c0e4899282b7070411e40eb81d62c8a0abc47300163fca0a4c28308b10506327874101b904d600286b282631b148e091d8825b181c45f4091805621fa033c09108bd010603385a0807700ec020411f821640e208bc241022d02ae0a080aa821b12b429441038d8e161c342861b0a2203bc2f7804d057a138a07dc02b160d039e367854e819709b43224079a65e2e32006c473001a2c5430480cb16821af403c8b3d01ce2cec9f380fb1685039e00680cb1682002c0738472801b032c5a0811d0016040c23986bd001a185c03c8b3d15e62374086868709762cec3038cb1151646f43628039059e12145a18433026a047c9bc410d8d4e2d04582800d11ba0ba459182f50d662cec41f86850b0e1f5c6e587e71f820e342bb81fb0eae4ef2081c47302062cec303800d00f22cf49da8b430d7a135c5a0800b226220fc2658280820701e459e800d0a220abc050c4d708ee004a03cc07902062d0450885dd0141040e2ed8a1080f301e45a0811d0b5a01e40818b412646211440c8b4315e6003408684730c42109c30480731046082c58a8ae1067600e435480c4821b00342d6807902062d04991883f103e2d0c57984730b0a18842fe8073104608fc570833b0e3101e603c8715021901e62d68acf1422089c1088078820704b43d68102825b040c388810d95e618e49bc41078e220b640a4806e82072d0433e868d02060ba4356883f020e2c5423986bd0c121efa083c8dd1682003428c811c82072d0433e8a1109fe20fc0818b1528ce11ca081c00d0e221b0c1a9400d801a2d04065c4db0f85028626b8b04801b2a240818b3d020e028459d860f08e6032c35e87110ba61a3492b86af03de239c0068a8a8143041c0818b3d0d1a2a24239800b0d7a182c08686af0a3a2a2c0508960821b2a24239860b0d7a002c0818b3d0d1a09f2083cb430d762a2423981070c16043445f4103823a00140818b3b15122844a2d812d0f422bcc1ab82a715c20934239412d820628445448b3b16861a2c3e9847282074f9c08187d68197041c005867d151211cc57082430c161af459d811d0d4604b496086cd0f761abc20087a910361934065831d0db605e42ec8b2e825b0ba45458107167611cc2c18a8915c2090c3058535025a20841ea8600825b002c092d2650d65041e0058a8908e62b841218b43020e1a2c1748a8b024a2cec09a86ad04be361c41f41259512041c1748a8b11ce2d0c00584730c16040c434825f080244c441f881f26b61f5c59e410d91ce00e4545410395122d0c239800b0c16040c1d982e925ad041e239860b21de2d0a081ca8908e6182c5a186bb01f7239c45f40f98f46136c2b440e7962a239c32c81e481c3017421d40cb904e3fdc9cf40b3856e055c7e983f11f91025e7ea81971f21025614185e48127) (q (ReplayFast.packedGroup 6 0x5d63e3818082d70ac47798323051102ae90080aa810b060c41d406f82de1392031c063010a047430d8711066e00ac0ba864f02d6197483d8c8300dd05ae04283470f46193c0ba851104421a7c3ac802f02c105960da83d080c71a141e1871100c6059434283c30e2219d4333816b246a141c385416b8cce0cdc33a908f0aa20d640b0c64b02c1059641485bd064e45520b1d08d02b70c1c03cc079000104fe17480f70a4e04d441f87a508e604fc9a786210bda4d0c572415595ae084450c414f8d62035a03cc07901fd001e19d83370452001c15482a302821c9c57e934f0c7905063ac83a90d222bec56581c9192d01e63ac8079042207245ba413f800a3e24006854515e201cc56f41338d7e330206fc71501be1a02098c71502a904be2b784091d91043e0428711023a1a841a386b71432021408e86a10e220d1c35b810f27ce1d64000821115ad049600585dd0eb1048e30180dc8237184c3d1816f02c22fcca20410f8c261d549f382228213447432241018056020408e84cf099a045a07cc77d08de16aa05bc039016d03de09a883f000a19f43df92d70d7e2ce2076c6850c2103868978c71058d015e02b8e2681af3a1c0b880148167003c276408982b601541c3406180ae0fd41f880ed0112417486580b31f9206b414f8060810716b41e382c90d8e1e0c098938b01061d1c17187510e860a444f186ef12d6073c0ea825b0e99034624580f281831a5c85d40bd8c2642f205bc201002d02d60d8810f0119029e352924e814714dc1e9405b8c2e02bc8fb405780ae016c00584731bde04944104087823a0216015808080c7141406c405f82ee019a02dd31909a623aa02bc8c10392237c015800c80ab0474307805503e600140f7804b002e32c435f86c1141e00e45024055823a00143078319009714ac0064045804604ca01dc4cd001e047426784c9022d00ce08e8116805f22ac0538902801f132c007402580c61d62007c4cf0d0e120c354805f004a003c01784cd00660c5412c840c806711642ea402f899e003c0f78025099a017c01790d3006613242bf830f27fe12d434f8117070e05fc38989ee8067120c3548025001e133c017805f0d0e434c01988330dca0c7c025910d040a015c8de84cf099a0c3c29a800f027e1aa4051803b0df60bbc98d8f61119d00ee25a803a806700bc34386a9001e120c88680250bfe0812017c4cf001e009435484830cda1b4c01780450c6200cc6b084a8808b003c26784830da6009412c841d008a3584170943f09510116017866d0d5232cc2e840338d8a19b435480d11cc6107431882e105ca02da017c6c5099e003c1ed83dd18b24e2c12c841d05c20bb2007c4cf0996185c26680330992003c1f38086801f128c011828b008a017c26686a909061a1c007828d245a016401786cf017a1d2a017d3610dd5003e011828b004a1a1c02a922d0b7e003c375841d0eea0b84064400f808a09c40f680250b7e016407b922d00be00cc26484cd0d52120c34386cf21a638bc3a5814d00b600bc042800f0962470c2e5408580be1b3c8698375010900be01784e080b716ec02d4055890600cc011804500be009426686a90d0e1d8c02a90d31c5e1bac7bb806727ee02142e2830f17e60ac400a80b51bbe053c25a846d0cd102d61778e86810b172c25c808480ab1d8c36386c504d60f3c5de8c590889014e354814d0b86001c18040458066132401284cd00be008c24180550c3a087413d804500a6434c2c881e700b70c3c44e887e80a700cc01284cd00a5015626484cd010d014e18a802309061b44369840d0952014c02240338c2e00ca025ccf122a217142c840338066015402e84c9099a129422480868067016c011828b009600cc05a86a90906017c34390d3004a45442c883750a82132426691bd061e046c0ec40b580be012c869805b099a0c3c9ff40939de23b7c216824a8113431c86a83f11e6500ce02f804b21a6016c0118687094a1bac01980858d6a4ffa019c04b00be434c2c680330445012e02d8023008a129c26482c90e8a1d4c3a1804b00ca02141b5925511c61bbc42d81010e9e1c6c0e881d30e8e4a243a64085883a1b143678483010a022488580c905c200243ba86408113107436286a90906131c4538c590192485417087750ea102163a1841d0d8a1aa416485ad010a131c62c80c905c2466c3a387750dde07443a8829112d50216362866d0d5212c488580c905c241ec2e8407f883a48dc064405b8992133440580870a7a035a012c4cf004a004c02f808521a616242c5848301e6133435480230d0e0ddc9c3814d00b614e429e807f0e0e021a03fc61b0032166c14586250b3e04ba02dc6870d52017c241808501e60ddc0a690d30c36008c02d84a900fe0a2c184405b810a1a1c354805f090603cc1bb814d21a6162c9c3812300b60382042c4cf099619b47de84cd01124d8202fc67500be508c266809300be0b0415f82bd0109024e267805f05820af4060818b01260afc10280571066210a049c4cf0992021a042c085099e048c1f3405f80be0afc1608093013200d4338830908b20e8c15e8023092602d2049c2bf00be0af401184a70c5a024c434827b22c21e7a049c6870ce2008c251805f099e133415f82c10f720af433a86a904e618b404986eb0e22081416082bd0ce20c24069830f06c2) (ReplayFast.packedGroup 6 0xc000867d001e0022008c02b2619002617493f5026a20fc3df800d08e618249814001823a001c00185110c360c1c0048759044a00bc000835f0cc21c443508123002204bc339848f091a1c1c2d240118c361444001800700120004183811d044a1d64017835f0d42198409181b30c9e334c01d86c300221a1467883df05b2123c08c84d9024d00061838225000204743ac802f1b4a196c0349097005216c484c84690c9641fc1198a1880230c1c288861b0cee19ac33a9469058e1694a11810b0222044c96293850562053a004c307023a001c00185110c361a142c387d71b961a7c35293d301de0d7c32d943f212e4cfc0108707009a0454085900d031e3eda003c0030a22186c34280070022002406980db037206ec2b3880d0192004c012811d0cb60c1c1108001212e00a42c380ef009900a628b87590b624262012c6850b2e009403840138e2a1a6c8d684ab068e03cc43940098022001c01580090b0e4f4c2b886c501a1002600880070006144400c80092092162400880030a22004c08e835f00d6088c1838bcb00d1004e00185110022001c11180128013004400180070a22002400cc7150d361adc11184b5068e0d8418040098a22088c0048011000e000c009c36100e1002601580088023008c00185110056186c05e80810ade193c08e834704420d743d187a10eb200bc32580090509001e0118006801304740b140078c3619d42d28003000e0b44008801300121782009c003000e1c4400880190c36180c33a94230056004c040803b0ade03843258f728033186c30181b902c1002628886750c364f9c11186030e22046c01f8107060e0022009c5110c364f9c11186030e22041c06082d9060e042c06b4011800e000c288802b0052020416340078c3619d407794230cee000c288802b000e026c014802d013e034c06a82c70ae2003c6b780a10779002633a861b05b2042c0888628800f186c33a85a501de508c15a80030056001c26d8009060e0c4c007857705ba09dc5e091b1014e05ac10f80130c96107c008401384ee158c008c13f00fa1d62004c00709b6186c33a80ef2846169433880030a22002416383090256051c43893c505ed0026160811d06be12c415d822500d1001e0018007061e002416c80130022042c088811d06be196c0948014801300ac0598032800f186c33a80ef0cd619c438a8ad30d6e0c143cf82dd0cf6037c97740038a2200ac342833700c6002400380030cd619d415e82c528460c1416c83a71c0213b2001c511066e1a1403180030012040c77b842f08d62d3c001846b08ce144419b868500c600240818223000e0c3c0278759023a1aa405d400780c6001c3428511066e002400c40258b0e088a00cc5110206088a004c09d003200b41a58174800f000c031800709b612c40b780a7277e04743ac804f0816145c779846b01b9001e26d800300c61444015861b006e12cc25884b50956136426780a7007a05b41838373057a030c42f8009004a16ac11b82390562192c2b18041000e02540c38d6b0459001e15e885f000e44ba020c00b024a1a3a012c6850a22186c15e86c706e6165c2c480670006002419d80630a8200ac2cf87070b8613d41c78165014a18fc36d82a323321114012800b10ba1c9c5ee403d866e227444a817103fa047c9649016806f136c00186c70056186c25984b5099e00dc076816d0722051201bc003096a05c400184b1014e018c26d80030a820cdc01583070a1a0cec07f885d14d2072451d40038d8e1444015861b0d0a097406c803d05920dcc15e86a90b2e19cc2c48587044600dc0fe859f0e0e01dc07e92ff029a01640a984db09b205b403793850a4648a41ef80532332112c10c80031412010400580fe8083024c1348061056d000e006805d0082015c0018fe50aea3f8a001c003033e04e43a7873b00ca065c02388b480cb3dec87e8e7080af03c40718f788083000c020805701e2038c0748e7a80af067c09c91df00ca015c3958297012e43f477040419eaa0b340718be50152002c39c8fe1200a068c020405d88c2017414d80791c623f1a03cc0f10aea015c7fc405da0ea15d483b405980921ad426b8522806f144419b86850c3600f415e86c706e6165c2c382230b1219cc01580d900d616ac03c80f9010a006c02c83b700ba00dc0478de5012208bc006408f80d600ac29183df0db61c5406d8513030e08b407f40858c3600f4035833706e61a1428882bd0d8e165c03c82a30b56161c11185890ce61aa400780d900c600ac3f48077279a4bfc0428523018a041438a86b50676001c005814080f3186c2d585870b120a349c2805925fe1fa201ec5110442047406c8063066e144430d80791b9601ac82485ab0ce619d43338589016a03e4055801b0196131c760836309b6059c3ac889d011e00f2065c52307be1b6c06d8d2d0a0502ae2c486670ce600ac05584c70a461c540ad40b5866e0a349c28059098e02ae76081e080f3018c08e80790822040c30d80ab01961c5408e8759060e055400040ab882207f403183370a22186c342832d02ea19dc3358675058a4f3c0a4942305b22f0497784c701563b0498d833080f307f419b86c70a2200ac342826d065a19dc3358675284605dc0ba8379098e3b0419880b5272a136c03c4175865a19d4335817504cd05de19b867b0206))) (q (ReplayFast.packedGroup 6 0x15a000c0010ca9000e009800b000a006400180170caa000c01c8033001a11cc008803c802f00140058017006247ba00bc00500061954009c11d001606dc00c811d026a20fc33e801301ee1efc01c93f48027002c025400f89960092005c02b000b002c009800f0032001408e400b8026003c00582cb25ad004e295801309920032002c13524ca001416b867d07621e62009c00b0032005c00e852f25ae004a00ec0051649005e165800f8032003c009c0051695003e239811d0c2e003c0098017000a2b8a00bc717000a008457a4013801e1c5c30b800b226249940028337005e009c01a8032801f003408e800b226220f486f80130676452c2a08019002e003c01983611082107c7ed810c8027006400b800f0066002c295800525ae004c90482cf003a0e1c0218023090e122c35486c50c2e051c42f92cf008216441dd80f506e9007630b8023090e0afc00592d700461b14009853704ca007c33280b10431003e0058d59002200140078698802f002c898883d21be49943458019000a0b5c19b811d057a005c019944304de17ac21b4017805a047415e8039002e007419d876f019a18fa00ec11d005a1ed401c8017057a0dcc363800b226220f486f914b0a821aa42458043007e379406c801d07ba144c0908722805b047415e8337001644c441e90df0c3e208ca21833b0066010c3da82bd0a1a16ec42f4019810e047435180190d8600b401d85390566011c00b80450401011e9f193e1009e45cc0ae8339015e037201dc00d003200ec08e813524ca1a8c00c867d008e00cc09981010032142c29e8052808f006429a85b5002e040405b8050802336fc41f87f30fce05ca002c11d026a20fc00881ef000a203c7f984728023004400b4021826a21243de927b24d201ca008c011001a04742398607000a1af42294011808e047423986070022187429d8027009a0082023c0230021008609a883f0cfa003c0104011802215cc02a80568023164c00682cb00b6016419c811d026a20fc023867d0021011e362804680230044019405b823a04d441f880f000a005c0f7821b00b618342ce839700ba31e46ff8a8480b70474002801703de086c09a883f101e164c2628e1515062c646ff86a702960e1463c405980b6164c02c808880b7132402d80330a4a1afc08e8135107e01646ff811d026a20fc0c682e715de07044c8405d87261374014405989aa0164267805501d5016e2c980b680b3125433e811d000a04d441f8059002e07bc10d84c518f21efa02cc059023a04d441f87e7007200cc8b184d10051016602a800d00af072453f4053805a014619c804e807f00fc1024027804e146a027c0270bbd0136013815e808f009c1244043804e18aa020c02722a100fe013910c803f009c375401d803a007c2c8403d8c162a4a01ac67d162e139c0364033817e00cc01a84e9166d00de1ca8028806b02fc01b8035050e2bc400c8b39017e047409a80f7107a183c30690df150e2c4c38b853b005e2b7c96592a8806700cc00a403780562cc201ac4c9017d00ce0e08af08063000c02f9134805f009c028402d804e0064388811d06ae071415e86a30f42030c0168017005e0f5c0fb803b0f5e02e2017c0270a6a16641c2402d804e1a8c1ab81c5018604dc38487cb0c661e8415e87110d8e185401c85f102ba484c0568d710746009c09b82bd07ae07dc05c81eb0069009e2fa81f9004e4eb40eb894d005a1354017868504024a1c0188d0502da065c697403189aa1a1409d402f8d0a080409d8daa805b1a1410086e10d060c3c45e88b9086a050c0ac81cb1aca516c25a92e4805300a4269819880532c340cc80290f2e11cc07d8593025a084a014cb0d03321e5c365811d026a20fc26490651601009626780b2803311cc00c8025023a04d441f82e905a5009604392dd00330bac00c4021850e008200cc11d27c20a1c00c8135107e4bcc32a867d004304f43df4019823a00ac00c8487026e054200cc617023a1a849f182b327c2192c06e834900b63344317802b026a20fc00293e10cfa0d5c09e807b0f7e004e00b81ef026a20fc407815709cd004635f94148013004400487150c26004c06980cf0049004e009801102620024309878b021e00ac3428021007214dc03a85010c56162c00c401382621c5426b80090c261e2c0878109002600840eb86c50086319434040258c8a44741e8402180221c540158613108d004609887150c26002434e84d70022043c00981d70c72380c3c5886f275a008497c86850b0e1734041859480431a1417285530eaa0b841ba938b0b2d004e30992ea8023007c8af93cf05064f32004c0030e2a37ec15880110cda186c05e80090b56008c3b187290789002626b80110e2a001c6fd82790c362d3c2c380130816002409840138e2a186c00885890b0e148c00386670d6e19cc9928cc5098d004601187150d0a133400986c50146008470183030021008638a80130d8a1a1405184cd0006186ca1184d70d8a03bc1de80e10985004e0988e030606133430d85a5024e508c00180ef0a2200c400888590316025404c88d31f59004630d85a528461c5406380ef0d0a135c34d837d1bee44bc5e091ad060a001c263933b00fe0232004c0090b0e162438a84d70a464bfa004c5890a22186c38380350cca16aa000c02b023a1aac04080110056) (q (ReplayFast.packedGroup 2 0x2e2698002800f135c001c003000e072426a800c800f070400a4001899a132400040058bc600a2000c4cf0002045a001cafb0003002c00c8003001a149c04586ab000a002c08e8013000204d40068011001e039c2888007107e1fcc0e48aef11860e2c04a803300360b042488c65069a0122008c4730c16) (ReplayFast.packedGroup 1 0x581690012000457a8473140e001c0028aef006e039440a87ed00022bbca0e801509b6000a004c0090005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41946 : (runProg 6 (evenMask 217) (s41946,get4 s41946 0) p41946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h87 h90 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3753,(R Z7278 u104 104),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R Z5638 u96 96),Z1871,Z1871⟩,⟨Z2744,Z6524,Z2744,Z2744⟩⟩,⟨⟨Z180,Z4004,(R (R Z7695 u28 28) u116 116),Z180⟩,⟨Z1121,(R (R Z5196 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5782,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6732,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4356 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R (R Z5353 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2320,Z6038,Z2320,Z2320⟩,⟨Z3254,(R (R Z6843 u28 28) u104 104),Z3254,Z3254⟩⟩,⟨⟨Z641,(R Z4758 u84 84),Z641,Z641⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z6228 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3805,(R Z7496 u104 104),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5092 u84 84),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1923 u117 117),Z5661,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2836,(R (R Z6564 u28 28) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z247,(R Z4162 u84 84),(R Z7745 u28 28),Z247⟩,⟨(R u7 Z1149 7),Z5248,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z5858 u117 117),Z2171,Z2171⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6757,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z481,(R Z4424 u96 96),Z481,Z481⟩,⟨Z1476,(R (R Z5374 u26 26) u90 90),Z1476,Z1476⟩,⟨(R u62 Z2354 62),Z6092,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,Z6863,Z3323,Z3323⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z4791 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1741,(R (R Z5517 u96 96) u117 117),Z1741,Z1741⟩,⟨Z2605,Z6292,Z2605,Z2605⟩,⟨Z3579,Z7056,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7566 u116 116),(R u1 Z40 1)⟩,⟨Z1030,(R Z5131 u84 84),Z1030,Z1030⟩,⟨(R Z1972 u104 104),Z5693,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6632,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z7801 u116 116),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),(R Z5308 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2230 107),Z5964,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6799,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4474,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1557,(R (R Z5401 u26 26) u90 90),Z1557,Z1557⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3382,Z6890,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4827 u96 96),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨Z2657,Z6390,Z2657,Z2657⟩,⟨Z3633,(R Z7136 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3882,(R Z7613 u104 104),Z88⟩,⟨Z1079,(R Z5171 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5731,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z6702 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4292 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R (R Z5333 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u108 Z2281 108),Z6002,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3205 126),Z6817,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4646,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1603 u87 87) u96 96),Z5425,(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2437,Z6188,Z2437,Z2437⟩,⟨Z3452,Z6919,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z847 65),Z4858,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1818,(R Z5602 u96 96),Z1818,Z1818⟩,⟨Z2681,Z6452,Z2681,Z2681⟩,⟨Z3694,(R Z7225 u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5076 u26 26) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5643 u96 96) u117 117),Z1888,Z1888⟩,⟨(R u62 Z2780 62),(R Z6536 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z191 u84 84),Z4026,(R Z7713 u104 104),(R Z191 u84 84)⟩,⟨Z1126,(R (R Z5201 u26 26) u90 90),Z1126,Z1126⟩,⟨(R u121 Z2119 121),(R Z5833 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4372 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5358 u26 26) u90 90),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2326,Z6052,Z2326,Z2326⟩,⟨Z3259,Z6848,Z3259,Z3259⟩⟩,⟨⟨(R Z649 u78 78),(R Z4763 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1704 65),Z5481,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3524,(R Z7011 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3822,Z7501,(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R Z5101 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1928,Z5666,Z1928,Z1928⟩,⟨(R Z2848 u56 56),Z6580,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z270,(R (R Z4176 u84 84) u117 117),(R (R Z7752 u28 28) u116 116),Z270⟩,⟨Z1203,Z5263,Z1203,Z1203⟩,⟨Z2187,Z5878,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6762 u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4442 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1487,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1487,Z1487⟩,⟨(R u62 Z2362 62),Z6100,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,Z6868,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4795 u26 26) u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1749,Z5524,Z1749,Z1749⟩,⟨Z2611,Z6360,Z2611,Z2611⟩,⟨Z3596,Z7062,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R Z7586 u116 116),(R u1 Z44 1)⟩,⟨Z1044,(R Z5137 u84 84),Z1044,Z1044⟩,⟨(R Z1976 u104 104),Z5701,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2939 57),(R Z6646 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4268 u26 26) u90 90),Z7816,(R u7 Z317 7)⟩,⟨Z1341,(R (R Z5315 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5976,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 Z3181 62),(R Z6804 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z531,(R Z4500 u117 117),Z531,Z531⟩,⟨Z1566,(R (R Z5406 u26 26) u90 90),Z1566,Z1566⟩,⟨Z2415,(R Z6152 u104 104),Z2415,Z2415⟩,⟨Z3388,Z6894,Z3388,Z3388⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4836 u96 96),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R Z1787 u43 43),(R Z5583 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2661 u116 116),Z6400,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3647,(R Z7150 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3895,(R Z7630 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R Z5177 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z5737,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6713,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1378,(R (R Z5338 u26 26) u90 90),Z1378,Z1378⟩,⟨(R u108 Z2287 108),(R Z6012 u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3209 126),Z6822,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z586,Z4688,Z586,Z586⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5431 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2441,Z6198,Z2441,Z2441⟩,⟨Z3471,Z6925,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),Z4884,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R Z5610 u96 96),Z1824,Z1824⟩,⟨(R Z2691 u56 56),Z6464,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3710,(R Z7249 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R (R Z7360 u28 28) u116 116),(R u1 Z16 1)⟩,⟨Z926,(R (R (R Z5081 u26 26) u84 84) u90 90),Z926,Z926⟩,⟨Z1897,(R (R Z5649 u96 96) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2792 62),(R Z6544 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4124 u84 84),(R Z7734 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5206 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z5843 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z6743 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4393,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5363 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2339,Z6068,Z2339,Z2339⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6853,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4774,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1723,Z5498,Z1723,Z1723⟩,⟨(R Z2556 u117 117),(R Z6256 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3546,(R Z7036 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,Z7516,(R u65 Z32 65)⟩,⟨Z976,(R (R Z5120 u84 84) u96 96),Z976,Z976⟩,⟨Z1937,Z5671,Z1937,Z1937⟩,⟨(R u120 Z2857 120),Z6600,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z292,(R Z4188 u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),Z292⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5926,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6772,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z496,(R Z4452 u96 96),Z496,Z496⟩,⟨Z1497,(R (R Z5391 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6118,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3353,(R (R Z6876 u104 104) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z742 71),(R Z4800 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z5541,Z1754,Z1754⟩,⟨Z2620,Z6370,Z2620,Z2620⟩,⟨Z3610,(R Z7085 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R Z7591 u28 28),(R u65 Z64 65)⟩,⟨Z1054,(R (R Z5144 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1986 7),Z5710,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2943 57),(R Z6656 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4275 u26 26) u90 90),(R (R Z7825 u104 104) u116 116),(R u71 Z322 71)⟩,⟨(R Z1362 u28 28),(R (R Z5321 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5984,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3197 126),(R Z6808 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z540,Z4528,Z540,Z540⟩,⟨Z1578,(R (R Z5411 u26 26) u90 90),Z1578,Z1578⟩,⟨(R Z2426 u43 43),Z6168,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3425,(R Z6899 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),Z4843,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R Z5590 u96 96),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z6412 u28 28),Z2665,Z2665⟩,⟨Z3665,(R Z7161 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3979 u84 84),(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R Z5183 u84 84) u117 117),Z1105,Z1105⟩,⟨Z2041,Z5761,Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6719,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4312 u26 26) u90 90),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1385,(R (R (R Z5344 u26 26) u90 90) u96 96),Z1385,Z1385⟩,⟨Z2299,(R Z6024 u116 116),Z2299,Z2299⟩,⟨Z3229,(R Z6827 u116 116),Z3229,Z3229⟩⟩,⟨⟨(R Z593 u80 80),Z4708,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1672 1),(R Z5438 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2451,Z6208,Z2451,Z2451⟩,⟨Z3489,(R Z6949 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z868,Z4889,Z868,Z868⟩,⟨Z1831,(R Z5625 u96 96),Z1831,Z1831⟩,⟨Z2726,Z6482,Z2726,Z2726⟩,⟨Z3733,Z7262,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7381 u116 116),(R u65 Z20 65)⟩,⟨Z941,(R (R (R Z5086 u26 26) u84 84) u90 90),Z941,Z941⟩,⟨Z1919,Z5656,Z1919,Z1919⟩,⟨(R u126 Z2815 126),(R (R Z6552 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4138 u84 84) u96 96),(R Z7740 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5228,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u44 44),(R Z5849 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3046 121),Z6752,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,(R Z4408 u117 117),Z436,Z436⟩,⟨(R Z1470 u30 30),(R (R Z5368 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,Z6080,Z2346,Z2346⟩,⟨Z3318,Z6857,Z3318,Z3318⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z4786 u26 26) u90 90) u96 96),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1734,(R Z5509 u96 96),Z1734,Z1734⟩,⟨Z2582,Z6272,Z2582,Z2582⟩,⟨Z3559,Z7050,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z7547 u104 104),(R u1 Z36 1)⟩,⟨Z983,(R (R Z5125 u84 84) u96 96),Z983,Z983⟩,⟨Z1957,Z5686,Z1957,Z1957⟩,⟨(R u120 Z2913 120),(R Z6612 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4240 u117 117),Z7776,(R Z297 u78 78)⟩,⟨(R u57 Z1253 57),(R Z5299 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5956,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3124,Z6793,Z3124,Z3124⟩⟩,⟨⟨(R Z518 u43 43),(R Z4466 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R Z5396 u26 26) u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u126 Z2386 126),(R Z6130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,Z6885,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z749 71),Z4814,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,Z5561,Z1758,Z1758⟩,⟨Z2651,Z6378,Z2651,Z2651⟩,⟨Z3615,(R Z7130 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5156 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2948 57),(R Z6680 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4286 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1366 u28 28),(R (R Z5326 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5994,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3201 126),Z6812,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u16 Z551 16),Z4564,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1595,Z5419,Z1595,Z1595⟩,⟨(R u107 Z2432 107),Z6180,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3443,Z6911,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z830 1),Z4852,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u107 Z1799 107),(R (R Z5594 u96 96) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2674,(R Z6432 u104 104),Z2674,Z2674⟩,⟨Z3689,Z7179,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3986 u26 26) u90 90),Z7667,Z163⟩,⟨Z1113,(R Z5192 u84 84),Z1113,Z1113⟩,⟨(R Z2054 u56 56),Z5773,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2964 121),Z6725,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4320 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1389,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z1389,Z1389⟩,⟨Z2313,Z6031,Z2313,Z2313⟩,⟨(R Z3233 u64 64),(R Z6839 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u65 Z1689 65),Z5444,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6216 u104 104),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3501,(R Z6977 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z887,Z4903,Z887,Z887⟩,⟨Z1848,(R Z5633 u96 96),Z1848,Z1848⟩,⟨Z2738,Z6492,Z2738,Z2738⟩,⟨Z3739,Z7269,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R (R Z7285 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1876,(R (R Z5639 u96 96) u117 117),Z1876,Z1876⟩,⟨Z2745,(R Z6528 u116 116),Z2745,Z2745⟩⟩,⟨⟨(R Z188 u84 84),Z4006,Z7698,(R Z188 u84 84)⟩,⟨Z1123,(R (R Z5197 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5819 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6735,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4364,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1430,(R (R Z5355 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2322,Z6040,Z2322,Z2322⟩,⟨Z3255,(R Z6845 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z644,(R Z4760 u84 84),Z644,Z644⟩,⟨(R u65 Z1700 65),Z5463,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,(R Z6995 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3806,Z7498,(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5096 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1924,Z5662,Z1924,Z1924⟩,⟨Z2837,(R Z6566 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u14 Z262 14),(R Z4164 u84 84),(R (R Z7746 u28 28) u116 116),(R u14 Z262 14)⟩,⟨Z1182,(R Z5254 u117 117),Z1182,Z1182⟩,⟨(R u108 Z2173 108),(R Z5859 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3057 121),Z6758,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4428 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1479,(R (R Z5375 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u62 Z2356 62),(R Z6094 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,(R Z6864 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4792 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1743,(R Z5519 u96 96),Z1743,Z1743⟩,⟨(R Z2607 u116 116),Z6350,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3589,(R Z7058 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R Z7568 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R Z5132 u84 84),Z1032,Z1032⟩,⟨(R Z1973 u104 104),(R Z5694 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z6634 u104 104),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4264 u26 26) u90 90) u96 96),(R (R Z7810 u104 104) u116 116),(R u7 Z312 7)⟩,⟨(R u121 Z1279 121),(R Z5309 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2232 107),Z5966,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6800,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z525,Z4484,Z525,Z525⟩,⟨Z1560,(R (R Z5402 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2403,Z6146,Z2403,Z2403⟩,⟨Z3384,(R Z6891 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4832 u96 96),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1763,Z5576,Z1763,Z1763⟩,⟨Z2658,Z6392,Z2658,Z2658⟩,⟨Z3642,Z7145,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R Z7616 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1080,(R Z5172 u84 84),Z1080,Z1080⟩,⟨(R u71 Z2018 71),Z5733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6704 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4295 u26 26) u90 90),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1373,(R (R Z5334 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u108 Z2282 108),Z6004,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨(R u126 Z3206 126),(R Z6819 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z580,Z4666,Z580,Z580⟩,⟨(R (R Z1604 u87 87) u96 96),Z5426,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u107 Z2438 107),Z6192,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3456,Z6920,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z849 65),(R Z4879 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1819,(R (R Z5604 u96 96) u117 117),Z1819,Z1819⟩,⟨Z2682,(R Z6454 u28 28),Z2682,Z2682⟩,⟨Z3696,(R Z7233 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,Z7334,(R u1 Z13 1)⟩,⟨Z917,(R (R (R Z5077 u26 26) u84 84) u90 90),Z917,Z917⟩,⟨Z1893,(R Z5645 u96 96),Z1893,Z1893⟩,⟨(R u62 Z2781 62),(R Z6538 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4032,(R Z7716 u116 116),(R Z192 u84 84)⟩,⟨Z1127,(R (R Z5202 u26 26) u90 90),Z1127,Z1127⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5834 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3019 57),Z6740,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4376,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2330,Z6056,Z2330,Z2330⟩,⟨Z3260,Z6849,Z3260,Z3260⟩⟩,⟨⟨(R Z650 u78 78),(R Z4767 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1706,Z5487,Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,(R Z7017 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7512 u28 28),(R u65 Z29 65)⟩,⟨Z971,(R (R Z5102 u84 84) u96 96),Z971,Z971⟩,⟨Z1930,Z5667,Z1930,Z1930⟩,⟨(R Z2849 u56 56),(R Z6584 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z285,(R Z4184 u84 84),(R Z7753 u28 28),Z285⟩,⟨(R Z1205 u56 56),(R Z5264 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5886,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3071,Z6766,Z3071,Z3071⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4446 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1490,(R (R Z5380 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6104,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3341,(R Z6869 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4797 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z5525,Z1750,Z1750⟩,⟨(R Z2612 u116 116),(R Z6362 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3606,(R Z7063 u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R Z7588 u28 28),(R u1 Z45 1)⟩,⟨Z1046,(R Z5138 u84 84),Z1046,Z1046⟩,⟨Z1977,(R Z5703 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z6648 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4271 u26 26) u90 90),(R Z7817 u116 116),(R u71 Z318 71)⟩,⟨Z1352,(R (R Z5316 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5978,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 Z3191 62),Z6805,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u107 Z532 107),Z4508,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1568,(R (R Z5407 u26 26) u90 90),Z1568,Z1568⟩,⟨Z2417,Z6158,Z2417,Z2417⟩,⟨Z3390,Z6895,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z777 16),(R Z4837 u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨(R Z2662 u116 116),Z6404,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3649,(R Z7153 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R Z7632 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5178 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2023 71),(R Z5739 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6714,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4307 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R (R (R Z5340 u26 26) u90 90) u96 96),Z1379,Z1379⟩,⟨(R u108 Z2288 108),Z6018,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3210 126),Z6823,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4692,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1659,(R Z5432 u96 96),Z1659,Z1659⟩,⟨Z2443,Z6200,Z2443,Z2443⟩,⟨Z3472,Z6926,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R Z4885 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5611 u96 96),Z1825,Z1825⟩,⟨Z2722,Z6468,Z2722,Z2722⟩,⟨Z3712,(R Z7254 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7364,(R u1 Z17 1)⟩,⟨Z935,(R (R (R Z5082 u26 26) u84 84) u90 90),Z935,Z935⟩,⟨Z1898,(R Z5652 u96 96),Z1898,Z1898⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6546 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4128 u26 26) u84 84) u90 90),(R Z7735 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5207 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3031 57),(R Z6746 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4396,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5365 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2342,Z6070,Z2342,Z2342⟩,⟨(R u126 Z3293 126),(R Z6854 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4777,(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1724,Z5502,Z1724,Z1724⟩,⟨Z2560,Z6260,Z2560,Z2560⟩,⟨Z3547,Z7037,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R Z7520 u116 116),(R u65 Z33 65)⟩,⟨Z977,(R (R Z5121 u84 84) u96 96),Z977,Z977⟩,⟨Z1945,Z5680,Z1945,Z1945⟩,⟨(R u120 Z2859 120),Z6602,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4208,(R (R Z7766 u28 28) u116 116),(R Z294 u78 78)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5293,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5930,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6773,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4454 u96 96) u117 117),Z499,Z499⟩,⟨Z1498,(R (R Z5392 u26 26) u90 90),Z1498,Z1498⟩,⟨(R u126 Z2377 126),Z6120,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z6881 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z745 71),Z4801,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z5544,Z1755,Z1755⟩,⟨Z2623,Z6372,Z2623,Z2623⟩,⟨Z3611,Z7096,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R (R Z7592 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R Z1070 u87 87),(R Z5146 u84 84),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u7 Z1987 7),Z5711,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6664,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4276 u26 26) u90 90),(R Z7830 u116 116),(R u71 Z324 71)⟩,⟨(R Z1363 u28 28),(R (R Z5322 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5988,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3198 126),Z6809,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨Z1579,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1579,Z1579⟩,⟨(R Z2427 u43 43),Z6170,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3427,Z6900,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),Z4844,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1792,(R Z5591 u96 96),Z1792,Z1792⟩,⟨Z2668,Z6416,Z2668,Z2668⟩,⟨Z3674,(R (R Z7165 u104 104) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z141,(R Z3980 u84 84),Z7654,Z141⟩,⟨Z1107,(R Z5185 u84 84),Z1107,Z1107⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z6722,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4316,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1386,Z1386⟩,⟨Z2304,Z6028,Z2304,Z2304⟩,⟨Z3230,(R Z6829 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z599,(R Z4716 u117 117),Z599,Z599⟩,⟨(R u1 Z1674 1),(R (R Z5439 u96 96) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2454,Z6210,Z2454,Z2454⟩,⟨Z3491,Z6952,Z3491,Z3491⟩⟩,⟨⟨Z877,Z4896,Z877,Z877⟩,⟨Z1834,(R Z5627 u96 96),Z1834,Z1834⟩,⟨Z2729,Z6484,Z2729,Z2729⟩,⟨Z3735,Z7265,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7490,(R u65 Z21 65)⟩,⟨Z942,(R (R (R Z5087 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨(R Z1920 u117 117),Z5657,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2816 126),(R Z6558 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4140 u84 84) u96 96),(R Z7741 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5237 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2161,Z5852,Z2161,Z2161⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6754 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z440,Z4416,Z440,Z440⟩,⟨(R Z1471 u30 30),(R (R (R Z5369 u26 26) u90 90) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,(R Z6082 u104 104),Z2347,Z2347⟩,⟨Z3319,(R Z6858 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z4787 u26 26) u90 90),Z705,Z705⟩,⟨Z1735,(R Z5513 u96 96),Z1735,Z1735⟩,⟨Z2585,(R Z6276 u104 104),Z2585,Z2585⟩,⟨Z3572,(R Z7051 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7550 u116 116),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5126 u84 84) u96 96),Z986,Z986⟩,⟨Z1959,Z5687,Z1959,Z1959⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),Z6620,(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4248,(R Z7777 u104 104),(R Z298 u78 78)⟩,⟨(R Z1256 u26 26),Z5301,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5958,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6795,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4467 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R (R Z5397 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z6132 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6887,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z751 71),(R Z4822 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,(R Z5562 u117 117),Z1759,Z1759⟩,⟨Z2652,Z6380,Z2652,Z2652⟩,⟨Z3616,(R Z7131 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,Z7605,(R u65 Z69 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5165 u84 84),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u7 Z1995 7),Z5716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2949 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4287 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5996,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6813 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4584,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1598,Z5420,Z1598,Z1598⟩,⟨(R u107 Z2433 107),Z6182,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3445,(R Z6912 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z840 65),Z4854,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1805 107),(R Z5596 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2675,Z6440,Z2675,Z2675⟩,⟨Z3690,Z7185,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z164,(R (R Z3988 u26 26) u90 90),(R Z7668 u104 104),Z164⟩,⟨Z1114,(R (R Z5193 u26 26) u90 90),Z1114,Z1114⟩,⟨(R Z2055 u56 56),Z5777,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2965,(R Z6726 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4328,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1390,(R (R (R Z5350 u26 26) u90 90) u96 96),Z1390,Z1390⟩,⟨Z2316,Z6032,Z2316,Z2316⟩,⟨(R Z3234 u64 64),(R Z6840 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z625,(R Z4753 u84 84),Z625,Z625⟩,⟨(R u65 Z1692 65),Z5447,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),Z6222,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3503,(R Z6980 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z897,(R (R (R Z5057 u26 26) u84 84) u90 90),Z897,Z897⟩,⟨(R u108 Z1853 108),(R (R Z5634 u96 96) u117 117),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2740,Z6500,Z2740,Z2740⟩,⟨Z3741,(R Z7270 u116 116),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z7290 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5641 u96 96),Z1879,Z1879⟩,⟨Z2772,Z6532,Z2772,Z2772⟩⟩,⟨⟨Z189,Z4010,Z7705,Z189⟩,⟨Z1124,(R (R Z5198 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u121 Z2115 121),Z5822,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6736,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4368,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5356 u26 26) u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2323,Z6046,Z2323,Z2323⟩,⟨Z3257,(R (R Z6846 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z646 u78 78),(R Z4761 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1701 65),Z5467,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6238,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,(R (R Z6996 u28 28) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R Z7499 u116 116),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5097 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1925,Z5664,Z1925,Z1925⟩,⟨Z2839,Z6572,Z2839,Z2839⟩⟩,⟨⟨(R u14 Z265 14),(R Z4170 u84 84),(R Z7747 u28 28),(R u14 Z265 14)⟩,⟨Z1187,Z5261,Z1187,Z1187⟩,⟨(R u108 Z2175 108),(R Z5865 u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6759 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4432 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1484,(R (R Z5376 u26 26) u90 90),Z1484,Z1484⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6096 u116 116),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3328,Z6866,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4793 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z5521,Z1744,Z1744⟩,⟨(R Z2608 u116 116),Z6352,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3591,Z7059,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R Z5133 u84 84),Z1038,Z1038⟩,⟨(R Z1974 u104 104),Z5696,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z6636 u104 104),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4266 u26 26) u90 90),(R Z7811 u104 104),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),(R (R Z5313 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2233 107),Z5968,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6801 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4486,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1562,(R (R Z5403 u26 26) u90 90),Z1562,Z1562⟩,⟨Z2404,Z6148,Z2404,Z2404⟩,⟨Z3385,Z6892,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),(R Z4833 u96 96),(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1764,Z5580,Z1764,Z1764⟩,⟨Z2659,(R Z6394 u116 116),Z2659,Z2659⟩,⟨Z3644,Z7146,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,Z7622,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5173 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5734 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2954 121),Z6708,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4296 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5335 u26 26) u90 90),Z1375,Z1375⟩,⟨(R u108 Z2283 108),Z6008,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u126 Z3207 126),Z6820,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u108 Z581 108),Z4668,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1605 u87 87),(R Z5427 u117 117),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u107 Z2439 107),(R Z6194 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z851 65),Z4882,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1821,(R Z5606 u96 96),Z1821,Z1821⟩,⟨Z2686,(R Z6456 u28 28),Z2686,Z2686⟩,⟨Z3707,Z7235,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7353 u28 28),(R u1 Z14 1)⟩,⟨Z919,(R (R (R Z5078 u26 26) u84 84) u90 90),Z919,Z919⟩,⟨Z1894,(R Z5646 u96 96),Z1894,Z1894⟩,⟨(R u62 Z2789 62),(R Z6540 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z193 u84 84),Z4042,(R (R Z7725 u104 104) u116 116),(R Z193 u84 84)⟩,⟨Z1128,(R (R Z5203 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5838,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4380,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5361 u26 26) u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2332,Z6060,Z2332,Z2332⟩,⟨Z3263,Z6850,Z3263,Z3263⟩⟩,⟨⟨Z651,(R (R Z4768 u26 26) u90 90),Z651,Z651⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7020 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,Z7513,(R u65 Z30 65)⟩,⟨Z973,(R Z5114 u84 84),Z973,Z973⟩,⟨Z1931,(R Z5668 u117 117),Z1931,Z1931⟩,⟨(R Z2850 u56 56),Z6592,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z286,(R Z4185 u84 84),(R (R Z7754 u28 28) u104 104),Z286⟩,⟨(R Z1206 u56 56),Z5266,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5898,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6767,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4448 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1495,(R (R Z5381 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u62 Z2365 62),Z6108,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3351,Z6871,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4798 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1751,Z5526,Z1751,Z1751⟩,⟨Z2613,(R Z6364 u28 28),Z2613,Z2613⟩,⟨Z3608,(R Z7066 u116 116),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨Z1047,(R Z5142 u84 84),Z1047,Z1047⟩,⟨(R u7 Z1981 7),Z5707,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6652,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4272 u26 26) u90 90),(R Z7821 u116 116),(R u71 Z319 71)⟩,⟨Z1358,(R (R Z5317 u26 26) u90 90),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5980,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6806,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4516,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1574,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1574,Z1574⟩,⟨(R Z2423 u43 43),Z6160,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3422,(R Z6896 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z783 16),Z4839,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1789 u43 43),(R Z5587 u96 96),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2663 u116 116),Z6408,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3651,(R Z7156 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,Z7636,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5181 u84 84),Z1103,Z1103⟩,⟨(R Z2024 u104 104),(R Z5743 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2958 121),Z6715,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4308 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R (R (R Z5341 u26 26) u90 90) u96 96),Z1381,Z1381⟩,⟨(R u108 Z2294 108),Z6020,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3211,(R Z6824 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z588 108),(R Z4696 u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1663 1),(R Z5435 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z6202,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3475,(R Z6927 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z859,Z4887,Z859,Z859⟩,⟨Z1828,(R (R Z5613 u96 96) u117 117),Z1828,Z1828⟩,⟨Z2723,Z6472,Z2723,Z2723⟩,⟨Z3713,(R (R Z7255 u28 28) u116 116),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7367,(R u1 Z18 1)⟩,⟨Z938,(R (R (R Z5083 u26 26) u84 84) u90 90),Z938,Z938⟩,⟨Z1899,Z5653,Z1899,Z1899⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6548 u28 28),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4132 u84 84),(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5846,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z6748,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4400,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1464,(R (R Z5366 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2344,Z6076,Z2344,Z2344⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6855,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4784 u26 26) u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1726,(R Z5505 u117 117),Z1726,Z1726⟩,⟨Z2576,Z6264,Z2576,Z2576⟩,⟨Z3550,(R Z7043 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R Z7522 u28 28),(R u65 Z34 65)⟩,⟨Z980,(R (R Z5122 u84 84) u96 96),Z980,Z980⟩,⟨Z1948,Z5681,Z1948,Z1948⟩,⟨Z2868,Z6604,Z2868,Z2868⟩⟩,⟨⟨(R Z295 u78 78),Z4232,(R (R Z7768 u28 28) u116 116),(R Z295 u78 78)⟩,⟨Z1235,(R Z5294 u117 117),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5934 u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u108 Z3116 108),(R Z6774 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z514,(R Z4462 u96 96),Z514,Z514⟩,⟨Z1499,(R (R (R Z5393 u26 26) u90 90) u117 117),Z1499,Z1499⟩,⟨(R u126 Z2380 126),Z6122,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R Z6883 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z746 71),Z4812,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5545,Z1756,Z1756⟩,⟨Z2632,Z6374,Z2632,Z2632⟩,⟨Z3613,(R Z7097 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R Z7594 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5151 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R Z6668 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4284 u26 26) u90 90),(R (R Z7846 u104 104) u116 116),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5990 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3199 126),Z6810,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4540 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1591,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1591,Z1591⟩,⟨(R u107 Z2428 107),Z6172,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3428,Z6904,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),Z4847,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1796 107),(R Z5592 u96 96),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2669,Z6424,Z2669,Z2669⟩,⟨Z3675,(R Z7172 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z161,Z3984,(R Z7662 u104 104),Z161⟩,⟨Z1108,(R Z5186 u84 84),Z1108,Z1108⟩,⟨Z2052,(R Z5770 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4318 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R (R (R Z5346 u26 26) u90 90) u96 96),Z1387,Z1387⟩,⟨Z2308,Z6029,Z2308,Z2308⟩,⟨Z3231,Z6832,Z3231,Z3231⟩⟩,⟨⟨(R u14 Z603 14),(R Z4720 u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1677 1),(R Z5441 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u16 Z2463 16),Z6212,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3498,(R Z6961 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z883,Z4897,Z883,Z883⟩,⟨Z1837,(R Z5631 u96 96),Z1837,Z1837⟩,⟨Z2732,(R Z6486 u116 116),Z2732,Z2732⟩,⟨Z3737,Z7266,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R Z7491 u28 28),(R u65 Z22 65)⟩,⟨Z943,(R Z5088 u84 84),Z943,Z943⟩,⟨(R Z1921 u117 117),Z5658,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2818 126),(R Z6560 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4144 u84 84),(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5240 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2162 u44 44),Z5855,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3048 121),Z6755,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4420,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1472 u30 30),(R (R Z5371 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,(R Z6084 u104 104),Z2348,Z2348⟩,⟨Z3321,(R Z6861 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4788 u26 26) u90 90),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1738,(R Z5515 u96 96),Z1738,Z1738⟩,⟨Z2586,Z6284,Z2586,Z2586⟩,⟨Z3574,Z7054,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R (R Z7559 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z989,(R Z5127 u84 84),Z989,Z989⟩,⟨Z1968,Z5688,Z1968,Z1968⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z6622 u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4260 u26 26) u90 90),(R Z7798 u104 104),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5302,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),Z5960,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z520,(R Z4468 u96 96),Z520,Z520⟩,⟨Z1554,(R (R Z5398 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u126 Z2391 126),Z6136,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z6888,Z3375,Z3375⟩⟩,⟨⟨(R Z754 u80 80),Z4825,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1760,Z5565,Z1760,Z1760⟩,⟨Z2655,(R Z6382 u104 104),Z2655,Z2655⟩,⟨Z3619,(R Z7134 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R Z7610 u116 116),(R u65 Z70 65)⟩,⟨Z1076,(R Z5167 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z5725,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2950 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4288 u26 26) u90 90),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1369,(R (R Z5328 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z5998,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3203 126),Z6815,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z574,Z4624,Z574,Z574⟩,⟨(R (R Z1600 u87 87) u96 96),Z5423,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R u107 Z2434 107),Z6184,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3446,(R Z6915 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z843 65),(R Z4855 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1808 107),(R Z5597 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2676,(R Z6444 u116 116),Z2676,Z2676⟩,⟨Z3691,Z7204,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z165,Z3996,(R Z7671 u116 116),Z165⟩,⟨Z1116,(R (R Z5194 u26 26) u90 90),Z1116,Z1116⟩,⟨(R Z2056 u56 56),Z5778,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6728,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z387,Z4340,Z387,Z387⟩,⟨Z1391,(R (R (R Z5351 u26 26) u90 90) u96 96),Z1391,Z1391⟩,⟨Z2318,Z6034,Z2318,Z2318⟩,⟨(R Z3235 u64 64),(R Z6841 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z637,(R (R Z4755 u84 84) u96 96),Z637,Z637⟩,⟨(R u65 Z1694 65),Z5448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6224,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3505,Z6985,Z3505,Z3505⟩⟩,⟨⟨Z909,(R Z5062 u84 84),Z909,Z909⟩,⟨(R u108 Z1859 108),(R Z5636 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2741,Z6508,Z2741,Z2741⟩,⟨Z3750,(R Z7273 u104 104),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,Z7309,(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z5642 u96 96),Z1885,Z1885⟩,⟨(R u62 Z2777 62),(R Z6534 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4022,Z7712,(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5200 u26 26) u90 90),Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z5831,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6738 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4371 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R Z5357 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2325,Z6048,Z2325,Z2325⟩,⟨Z3258,(R Z6847 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R Z647 u78 78),(R Z4762 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1703 65),Z5468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,(R (R Z6999 u28 28) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3809,Z7500,(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5100 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1927,Z5665,Z1927,Z1927⟩,⟨Z2843,Z6576,Z2843,Z2843⟩⟩,⟨⟨(R u14 Z267 14),(R Z4172 u84 84),(R (R Z7749 u28 28) u104 104),(R u14 Z267 14)⟩,⟨Z1193,Z5262,Z1193,Z1193⟩,⟨(R u108 Z2177 108),(R Z5871 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3059 121),Z6761,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4440 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1485,(R (R Z5377 u26 26) u90 90),Z1485,Z1485⟩,⟨(R u62 Z2360 62),Z6098,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,(R Z6867 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4794 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,Z5522,Z1746,Z1746⟩,⟨(R Z2610 u116 116),Z6356,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3593,Z7061,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7581,(R u1 Z43 1)⟩,⟨Z1041,(R Z5136 u84 84),Z1041,Z1041⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨(R u57 Z2938 57),Z6644,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4267 u26 26) u90 90),(R Z7815 u116 116),(R u7 Z316 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5314 u26 26) u90 90) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u107 Z2241 107),Z5974,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6803,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4496,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1563,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1563,Z1563⟩,⟨Z2411,(R Z6150 u104 104),Z2411,Z2411⟩,⟨Z3386,Z6893,Z3386,Z3386⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z4834 u96 96) u117 117),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1765,(R Z5582 u117 117),Z1765,Z1765⟩,⟨(R Z2660 u116 116),(R Z6396 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3645,(R Z7147 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R (R Z7625 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z5176 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),(R Z6712 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨(R u108 Z2285 108),(R Z6010 u104 104),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u126 Z3208 126),Z6821,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4676,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u16 Z1614 16),Z5429,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2440 107),(R Z6196 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z853 65),Z4883,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5609 u96 96),Z1822,Z1822⟩,⟨(R Z2689 u56 56),Z6460,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3708,(R Z7248 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7356 u28 28),(R u1 Z15 1)⟩,⟨Z924,(R (R (R Z5080 u26 26) u84 84) u90 90),Z924,Z924⟩,⟨Z1895,(R (R Z5648 u96 96) u117 117),Z1895,Z1895⟩,⟨(R u62 Z2790 62),(R Z6542 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z194,Z4046,(R Z7733 u28 28),Z194⟩,⟨(R u7 Z1132 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5842,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3022 57),Z6742,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4392,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5362 u26 26) u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨(R u126 Z3291 126),(R Z6851 u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z4771 u96 96),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1720,(R Z5495 u117 117),Z1720,Z1720⟩,⟨(R u121 Z2548 121),(R Z6254 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,(R (R Z7029 u104 104) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,Z7515,(R u65 Z31 65)⟩,⟨Z974,(R (R Z5115 u84 84) u96 96),Z974,Z974⟩,⟨Z1934,Z5670,Z1934,Z1934⟩,⟨(R u120 Z2856 120),(R Z6596 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z289,(R Z4187 u84 84),(R (R Z7757 u28 28) u116 116),Z289⟩,⟨(R Z1207 u56 56),Z5267,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5918,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6770,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z493,(R Z4450 u96 96),Z493,Z493⟩,⟨Z1496,(R (R Z5390 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6114,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3352,(R Z6872 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z725 7),Z4799,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,Z5531,Z1752,Z1752⟩,⟨Z2619,Z6368,Z2619,Z2619⟩,⟨Z3609,Z7084,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨Z1049,(R Z5143 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1984 7),Z5709,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2942 57),(R Z6654 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4274 u26 26) u90 90),Z7822,(R u71 Z320 71)⟩,⟨Z1359,(R (R Z5320 u26 26) u90 90),Z1359,Z1359⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5982,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3195 126),Z6807,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4524,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1577,(R (R Z5410 u26 26) u90 90),Z1577,Z1577⟩,⟨Z2425,(R Z6162 u116 116),Z2425,Z2425⟩,⟨Z3424,Z6898,Z3424,Z3424⟩⟩,⟨⟨Z811,Z4842,Z811,Z811⟩,⟨(R Z1790 u43 43),(R Z5588 u96 96),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2664 u116 116),(R Z6410 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3663,(R Z7158 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3978 u84 84),Z7637,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R Z5182 u84 84),Z1104,Z1104⟩,⟨Z2035,(R Z5749 u117 117),Z2035,Z2035⟩,⟨(R u121 Z2959 121),Z6718,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R Z4309 u26 26) u90 90),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1384,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1384,Z1384⟩,⟨Z2295,(R Z6022 u116 116),Z2295,Z2295⟩,⟨Z3228,Z6826,Z3228,Z3228⟩⟩,⟨⟨(R u108 Z592 108),Z4704,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1666 1),(R Z5437 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),Z6204,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3488,Z6948,Z3488,Z3488⟩⟩,⟨⟨Z864,Z4888,Z864,Z864⟩,⟨Z1830,(R Z5616 u96 96),Z1830,Z1830⟩,⟨Z2725,(R Z6476 u104 104),Z2725,Z2725⟩,⟨Z3715,(R Z7256 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R Z7378 u104 104),(R u65 Z19 65)⟩,⟨Z940,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z940,Z940⟩,⟨Z1902,Z5655,Z1902,Z1902⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4136 u84 84),(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5218 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u44 44),(R Z5848 u117 117),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3045 121),Z6751,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4404,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1469 u30 30),(R (R Z5367 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,Z6078,Z2345,Z2345⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6856,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z4785 u26 26) u90 90),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1729,Z5508,Z1729,Z1729⟩,⟨Z2581,Z6268,Z2581,Z2581⟩,⟨Z3551,Z7046,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3837,(R (R Z7529 u28 28) u116 116),Z35⟩,⟨Z982,(R (R (R Z5123 u84 84) u96 96) u117 117),Z982,Z982⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6610 u104 104),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z296,Z4236,Z7769,Z296⟩,⟨(R u57 Z1248 57),Z5297,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5954,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3119 u116 116),(R Z6777 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4464 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1535 126),(R (R Z5395 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),Z6124,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z6884,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z748 71),(R Z4813 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z5559,Z1757,Z1757⟩,⟨Z2635,Z6376,Z2635,Z2635⟩,⟨Z3614,(R Z7128 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R (R Z7595 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5152 u84 84),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5713 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4285 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R (R Z5325 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5992 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3200 126),Z6811,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z548,Z4548,Z548,Z548⟩,⟨Z1592,(R (R Z5417 u26 26) u90 90),Z1592,Z1592⟩,⟨Z2430,Z6178,Z2430,Z2430⟩,⟨Z3430,Z6909,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z828 1),Z4848,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1797,(R Z5593 u96 96),Z1797,Z1797⟩,⟨Z2670,Z6428,Z2670,Z2670⟩,⟨Z3677,(R Z7178 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3985 u26 26) u90 90),Z7664,Z162⟩,⟨Z1110,(R (R Z5189 u84 84) u117 117),Z1110,Z1110⟩,⟨(R Z2053 u56 56),Z5772,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6724,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4319 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1388,Z1388⟩,⟨Z2310,Z6030,Z2310,Z2310⟩,⟨(R Z3232 u64 64),(R Z6837 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z606 14),Z4732,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u1 Z1678 1),Z5443,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u16 Z2469 16),(R Z6214 u104 104),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3500,Z6964,Z3500,Z3500⟩⟩,⟨⟨(R Z885 u26 26),(R Z4900 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 Z1846 108),(R Z5632 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2735,(R Z6488 u116 116),Z2735,Z2735⟩,⟨Z3738,(R Z7267 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3803,Z7494,(R u65 Z23 65)⟩,⟨Z958,(R (R Z5089 u84 84) u96 96),Z958,Z958⟩,⟨(R Z1922 u117 117),(R Z5659 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,(R (R Z6562 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4148 u84 84),(R (R Z7743 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5247,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2164 108),Z5856,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z3055 121),Z6756,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z470,(R Z4422 u96 96),Z470,Z470⟩,⟨Z1475,(R (R Z5372 u26 26) u90 90),Z1475,Z1475⟩,⟨(R u62 Z2351 62),Z6090,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3322,Z6862,Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4789 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1739,(R Z5516 u96 96),Z1739,Z1739⟩,⟨Z2596,(R Z6288 u116 116),Z2596,Z2596⟩,⟨Z3575,Z7055,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7564 u116 116),(R u1 Z39 1)⟩,⟨Z1023,(R Z5128 u84 84),Z1023,Z1023⟩,⟨(R Z1971 u104 104),Z5692,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),Z6628,(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4262 u26 26) u90 90) u96 96),Z7800,(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z5303 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2228 107),Z5962,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6797,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z522,Z4472,Z522,Z522⟩,⟨Z1555,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1555,Z1555⟩,⟨(R Z2396 u78 78),Z6138,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3380,Z6889,Z3380,Z3380⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R Z4826 u96 96),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1761,(R Z5568 u117 117),Z1761,Z1761⟩,⟨Z2656,(R Z6384 u104 104),Z2656,Z2656⟩,⟨Z3620,(R (R Z7135 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,Z7612,(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5168 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5728 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2951 121),(R Z6688 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R (R Z4291 u26 26) u90 90),Z334,Z334⟩,⟨Z1370,(R (R Z5332 u26 26) u90 90),Z1370,Z1370⟩,⟨(R u108 Z2280 108),Z6000,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3204 126),(R Z6816 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z575,Z4644,Z575,Z575⟩,⟨(R (R Z1601 u87 87) u96 96),Z5424,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2435,Z6186,Z2435,Z2435⟩,⟨Z3449,Z6918,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z845 65),Z4857,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5601 u96 96),Z1814,Z1814⟩,⟨Z2680,Z6448,Z2680,Z2680⟩,⟨Z3692,(R Z7217 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z166,(R Z3998 u96 96),(R Z7688 u28 28),Z166⟩,⟨Z1119,(R (R (R Z5195 u26 26) u90 90) u96 96),Z1119,Z1119⟩,⟨Z2083,(R Z5779 u117 117),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6729 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4352,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1392,(R (R Z5352 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2319,Z6036,Z2319,Z2319⟩,⟨Z3245,(R Z6842 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z638,(R Z4756 u84 84),Z638,Z638⟩,⟨(R u65 Z1695 65),Z5453,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,(R Z6226 u116 116),Z2507,Z2507⟩,⟨Z3506,(R Z6992 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5066 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5637 u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2743,Z6512,Z2743,Z2743⟩,⟨Z3752,(R Z7276 u116 116),Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41946 ok41946)
