import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s31439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 11543863340) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 109963645616186) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 116555749605460) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194609) (lf 7453250294686092181516) (lf 7584194609) (lf 7584194609))) (node (node (lf 900799099506311300) (lf 117654858416139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 140754267504860) (lf 936831191234428950) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1712273) (lf 112157300195352) (lf 1712273) (lf 1712273)) (node (lf 11584834534455804051482) (lf 963870382929657910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305037) (lf 1130517866685792292) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 936849888971980842) (lf 3227941) (lf 3227941))) (node (node (lf 15944730714125) (lf 900805694495195164) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 954873079279550536) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 8559982879317617229832) (lf 57731273252903) (lf 57731273252903)) (lf 3440987))) (node (node (node (lf 1597573) (lf 1106032) (lf 1597573) (lf 1597573)) (node (lf 90068884532267570048622602) (lf 13422641224) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 1035945569153761366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023651) (lf 1044912086343794700) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 7517061131) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 918828889500385324) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 1130500272888872972) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 999900282681540634) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 125351842578456) (lf 1220629) (lf 1220629)) (node (lf 11732412989545260630046) (lf 1035927977370370102) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269340878) (lf 1130514568553513002) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309873) (lf 7231979457584931782704) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 8265105201110486532124) (lf 4228112407) (lf 4228112407)) (node (lf 56630151012419) (lf 8486529204579442917448) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129454243913) (lf 8560081958509419560968) (lf 62129454243913) (lf 62129454243913)) (lf 3359083))) (node (node (node (lf 1409392645) (lf 900819990360948790) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350181) (lf 14227996756) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972619) (lf 136347495776346) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 8560172037099036901396) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 15301640216) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 8412724198492798189612) (lf 1499191) (lf 1499191)) (node (lf 16711868617) (lf 1130488178931875862) (lf 16711868617) (lf 16711868617)) (node (lf 3260685) (lf 882795691616272420) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 10469851164) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1597507) (lf 918836586081779770) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 138003608961118) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 1044942878038360132) (lf 3178821) (lf 3178821))) (node (node (lf 1843357) (lf 1026906484464451612) (lf 1843357) (lf 1843357)) (node (lf 12101532530700077023300) (lf 8412679180088710447180) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742763) (lf 8560172030501967134728) (lf 7315742763) (lf 7315742763)) (lf 3375481))) (node (node (node (lf 73735) (lf 1026930675532202056) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 15033253984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 1117019159479058534) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583272) (lf 8191120063133374562326) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 900822184887795736) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925158) (lf 9150422830154240180278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1130496975293464602) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293463) (lf 7231979452087373643814) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 819740900128636956) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505183301) (lf 1008908578629353530) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 5460866824533992112136) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457357) (lf 8191264200311683235902) (lf 3457357) (lf 3457357))) (node (node (lf 12013854883) (lf 126455380754476) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 112157703094348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 7453151215494289850380) (lf 7315693613) (lf 7315693613)) (lf 3359103)))) (node (node (node (node (lf 155655) (lf 14227767307) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 12482986042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130306155323595) (lf 1035945568885227606) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722695761) (lf 7674638245168773726220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 106507) (lf 9329000538) (lf 106507) (lf 106507)) (node (lf 1369121227842879504) (lf 8412553061706957799468) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 137997836664840) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 8560226081394077073430) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1812111379) (lf 1117009263874179096) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 1035927976699183158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008927826794610844) (lf 138001058676774) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3260711) (lf 882798990151155754) (lf 3260711) (lf 3260711))) (node (node (lf 14832345243) (lf 7896125283639350624284) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182341) (lf 8265105225299742343240) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288167) (lf 828753600028393480) (lf 135805324288167) (lf 135805324288167)) (lf 3375457))) (node (node (node (lf 1204363) (lf 819749693805658123) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 13690945612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1117010363385987158) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 7453160227091591118868) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 10469212184) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 954857686519414828) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248573974) (lf 1130514566540247052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3514795) (lf 7674755346455666966554) (lf 3514795) (lf 3514795))) (node (node (lf 10537312403) (lf 7517061144) (lf 10537312403) (lf 10537312403)) (node (lf 12819292319) (lf 1116992771199991862) (lf 12819292319) (lf 12819292319)) (node (lf 1008928926440472734) (lf 1130507971886301232) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 8560172052492199690288) (lf 3522871) (lf 3522871))) (node (node (lf 1302679) (lf 1008892084881145884) (lf 1302679) (lf 1302679)) (node (lf 98531217821735768159698950) (lf 1035937872572366920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 909828288926007304) (lf 66527500738633) (lf 66527500738633)) (lf 3162479))) (node (node (node (lf 4630683653) (lf 1008906381418037302) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 125358687682646) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1035951066711900256) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986798679) (lf 6272586621870053474326) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 819749693805658136) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 1026915280557473836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950537) (lf 1130500273559961622) (lf 16711950537) (lf 16711950537)) (node (lf 3244303) (lf 828755801064947750) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546408279781031942) (lf 7379472334386467536924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570617411) (lf 9150539925943575281722) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 936859785516154954) (lf 3211591) (lf 3211591))) (node (node (lf 2617548835) (lf 85769424027676) (lf 2617548835) (lf 2617548835)) (node (lf 15638012101) (lf 112157300310092) (lf 15638012101) (lf 15638012101)) (node (lf 7181459499) (lf 8560226073697495678984) (lf 7181459499) (lf 7181459499)) (lf 3473785))) (node (node (node (lf 1122439) (lf 963882479772155980) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 15301689444) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322191048) (lf 137999850315814) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315186360) (lf 855785094336987158) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5435957261) (lf 102262098051096) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 8412616117599299239990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130511268944838682) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 8560172046994641551398) (lf 3522841) (lf 3522841))) (node (node (lf 85231410240267290920763402) (lf 7379535384781250838556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 9150611983537613340730) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 7231754255613330292744) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342673) (lf 8560226106682844512324) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1008922871206723668) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301)) (lf 3506559)))) (node (node (node (node (lf 548875) (lf 15033491552) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 12483117114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 8412724221582542372950) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 936849886958714892) (lf 958547) (lf 958547))) (node (node (lf 1155211) (lf 136348770959450) (lf 1155211) (lf 1155211)) (node (lf 1369155862660481040) (lf 9150422824656682041388) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12544308438262509764628) (lf 1130531058946473992) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3187075) (lf 7453232287984164061210) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 117655261069336) (lf 12013707411) (lf 12013707411)) (node (lf 4094124077) (lf 8412724203990356328502) (lf 4094124077) (lf 4094124077)) (node (lf 6510338139) (lf 1130514568285077542) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 909820588183830570) (lf 3195179) (lf 3195179))) (node (node (lf 14832345237) (lf 918820093407363100) (lf 14832345237) (lf 14832345237)) (node (lf 8412670170696942895236) (lf 1008916274136957000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108013067185963174) (lf 7674593206973476683784) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3490145))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 13691125836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 123152819290202) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7453232284685629177876) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 918820090991050776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416606357) (lf 8412679162496524402732) (lf 12416606357) (lf 12416606357)) (node (lf 14967038103) (lf 1130494775867523092) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 109961632350236) (lf 117108525670533) (lf 117108525670533)) (node (lf 17248542905) (lf 900822186095870010) (lf 17248542905) (lf 17248542905)) (node (lf 193520556818524) (lf 1130525564072607792) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522875) (lf 8560226095687728234544) (lf 3522875) (lf 3522875))) (node (node (lf 12819095707) (lf 85769423896604) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1117002666804592712) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 7231979435594699227144) (lf 136904835915977) (lf 136904835915977)) (lf 3342703))) (node (node (node (lf 11074084997) (lf 1035930177937129530) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 15033172058) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418185) (lf 1035953265735155812) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 8191048005539336503318) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433739) (lf 94565113888792) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 94565517049900) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983048) (lf 137998776188950) (lf 136354475983048) (lf 136354475983048)) (node (lf 3178773) (lf 7453277330577507614758) (lf 3178773) (lf 3178773))) (node (node (lf 963870385950048390) (lf 774704903854850076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624713411) (lf 963872581952913466) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1130517868833275972) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 1044949475108126800) (lf 3342663) (lf 3342663))) (node (node (lf 6644097059) (lf 102266124582956) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035209) (lf 1008918473831350348) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194667) (lf 6051198665889813790732) (lf 7584194667) (lf 7584194667)) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 116557561413716) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243499) (lf 15435956326) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 138003608412254) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 761917) (lf 936849887629803542) (lf 761917) (lf 761917))) (node (node (lf 9731940489) (lf 109957203165208) (lf 9731940489) (lf 9731940489)) (node (lf 2039993) (lf 918834385582129206) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 1130525562596212762) (lf 6241869853) (lf 6241869853)) (node (lf 3277083) (lf 8191264187117543702566) (lf 3277083) (lf 3277083))) (node (node (lf 102815008792731) (lf 8486340029205837201436) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747289283) (lf 1116994970223247418) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040516) (lf 8559919828922833928200) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3473749) (lf 1044957166320730182) (lf 3473749) (lf 3473749))) (node (node (lf 1315106069726666756) (lf 117659958689846) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 113263389532298) (lf 1117009263874228308) (lf 113263389532298) (lf 113263389532298)) (node (lf 925799) (lf 7453178237092054122508) (lf 925799) (lf 925799)) (lf 9328869400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15435874315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 9150593984532266614870) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7674728317161321299980) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 125353386131556) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 7896125292435443646508) (lf 1466419) (lf 1466419)) (node (lf 14832803989) (lf 1130488178260787212) (lf 14832803989) (lf 14832803989)) (node (lf 3252619) (lf 828759098794573850) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 136347495645208) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1026920777712959542) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 138001058709546) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 8560199070791429079082) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 954848890023739420) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 1117002666804461640) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454243941) (lf 8560054936911655288840) (lf 62129454243941) (lf 62129454243941)) (lf 3391845))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 123159530176596) (lf 26941055131661) (lf 26941055131661)) (node (lf 647239) (lf 1117018059967332442) (lf 647239) (lf 647239)) (node (lf 958549) (lf 855785094202769428) (lf 958549) (lf 958549))) (node (node (lf 7527046286980775231620) (lf 12482723864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12349489300) (lf 1008900880974168108) (lf 12349489300) (lf 12349489300)) (node (lf 14430150857) (lf 137998641971220) (lf 14430150857) (lf 14430150857)) (node (lf 3326217) (lf 7674638258362913259556) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 10469720092) (lf 1237015) (lf 1237015)) (node (lf 17248493745) (lf 9150485882748046737466) (lf 17248493745) (lf 17248493745)) (node (lf 15101321425) (lf 138002266783818) (lf 15101321425) (lf 15101321425)) (node (lf 3277119) (lf 107764488126532) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 1008892085552283676) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874309) (lf 8412670172889455689804) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 8560145008904202862600) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 1116994971498381370) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 917594) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1117018059967381604) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 7453232285785140805654) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 963870381587218456) (lf 1695879) (lf 1695879)) (node (lf 105015642742935) (lf 837769592289312822) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1130525562327777302) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 909828290939273254) (lf 3162391) (lf 3162391))) (node (node (lf 153933305790484) (lf 774704905331245084) (lf 153933305790484) (lf 153933305790484)) (node (lf 15235375299) (lf 102261695660090) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 138003608223814) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244363) (lf 8191237178713918963774) (lf 3244363) (lf 3244363))) (node (node (lf 11476967587) (lf 117659287601196) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1026932872743518284) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194661) (lf 828743704692031500) (lf 7584194661) (lf 7584194661)) (lf 3441021))) (node (node (node (lf 9740205143286557491204) (lf 116557561593940) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 516143) (lf 16643981424) (lf 516143) (lf 516143)) (node (lf 6107603027) (lf 1130488177992351752) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 8191210135125922136086) (lf 2056413) (lf 2056413))) (node (node (lf 1187977) (lf 109958679560216) (lf 1187977) (lf 1187977)) (node (lf 34638576115739) (lf 954863184077553718) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820749) (lf 1130507971080994852) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 8560081977201117233194) (lf 3490077) (lf 3490077))) (node (node (lf 837756402579759242) (lf 7527172387765978988572) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840344261) (lf 8412634141893413404744) (lf 125907840344261) (lf 125907840344261)) (node (lf 1062977070777794724) (lf 675614715594063880) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424599)) (node (node (lf 11611185285) (lf 126456051843126) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921925) (lf 1026937270790029396) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181492271) (lf 828753600296828940) (lf 7181492271) (lf 7181492271)) (lf 85771235835932))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 112162668904506) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114947140) (lf 1117009263874359380) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161873) (lf 8560054939110678544396) (lf 7584161873) (lf 7584161873))) (node (node (lf 109960357789828) (lf 117655261069323) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819226795) (lf 7527109346167288709164) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 138001058430984) (lf 14295916691) (lf 14295916691)) (node (lf 974943) (lf 1044917583901933590) (lf 974943) (lf 974943))) (node (node (lf 14027202705) (lf 112157702848536) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 963870383332311094) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832804045) (lf 1130525563267301412) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 999900283755282474) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038606868) (lf 900805694897848348) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377247941) (lf 954873079682203720) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798663) (lf 6272631650169745866760) (lf 7986798663) (lf 7986798663)) (lf 3473755))) (node (node (node (lf 1204359) (lf 1138800) (lf 1204359) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 13422690376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 1035945569556414550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7674755338759085572108) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 9329049706) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 138001058463756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 7453340374375221149722) (lf 3350935) (lf 3350935))) (node (node (lf 15944596496403) (lf 1117018059967332376) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819325111) (lf 9150620988537844842550) (lf 12819325111) (lf 12819325111)) (node (lf 1008928926440472734) (lf 1130517867088445482) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3326257) (lf 7453340386469849055280) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 8486466129995403804700) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1026930673317609544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 855785093397463048) (lf 66527500755017) (lf 66527500755017)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 918834388870463542) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 136353669906516) (lf 26941055082509) (lf 26941055082509)) (node (lf 122059751022794) (lf 1026943867457142880) (lf 122059751022794) (lf 122059751022794)) (node (lf 8121147447) (lf 909808493555925012) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 868376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307680279) (lf 1008900881645305900) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101239497) (lf 1130493676490096662) (lf 15101239497) (lf 15101239497)) (node (lf 3293453) (lf 8560172045895129923620) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 10469900316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 8486457139288823463994) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 138004280049768) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 114361557975110) (lf 3195205) (lf 3195205))) (node (node (lf 1843345) (lf 9150611967044938924060) (lf 1843345) (lf 1843345)) (node (lf 14027399365) (lf 963882477557563468) (lf 14027399365) (lf 14027399365)) (node (lf 59930565173323) (lf 936823494653034504) (lf 59930565173323) (lf 59930565173323)) (lf 3408249))) (node (node (node (lf 188423) (lf 109960491778120) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 15033303136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556937) (lf 136347495825514) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 828759098526138390) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 102260621656088) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130500273828397082) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3326231) (lf 7453340380972290916390) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 8412535038512355262492) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 9150593969139103825978) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 6051162634893771505672) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178833) (lf 8560226103384309628990) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 11543593004) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 7674512144379207122956) (lf 7315497005) (lf 7315497005)) (lf 3383707)))) (node (node (node (node (lf 548871) (lf 14228217940) (lf 548871) (lf 548871)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 117654858448982) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454063665) (lf 8560081960708442816524) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221195) (lf 9060614234) (lf 221195) (lf 221195)) (node (lf 11216124826914795126800) (lf 8486340038001930223660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262509879364) (lf 1130514566271811592) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2105593) (lf 7453223280784909303834) (lf 2105593) (lf 2105593))) (node (node (lf 1812127763) (lf 117653784674328) (lf 1812127763) (lf 1812127763)) (node (lf 1126004372998078618) (lf 100062672404534) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7453367404769078444074) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 918820091930968092) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 8412679177889687191624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135255501365474) (lf 7231871349203642138632) (lf 135255501365474) (lf 135255501365474)) (lf 3408225))) (node (node (node (lf 1335435) (lf 819749699509993516) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 123158993305676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 1026943867054456922) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 8191029990041315360788) (lf 2056371) (lf 2056371))) (node (node (lf 112710479093893) (lf 774704900767711256) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824099) (lf 9150539918246993887276) (lf 12550824099) (lf 12550824099)) (node (lf 14967038163) (lf 1130517865075179532) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 8191264180520473935898) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 860289795624386718) (lf 7527172404258653405242) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122609909481630) (lf 138000521019440) (lf 122609909481630) (lf 122609909481630)) (node (lf 3359035) (lf 909823886718713904) (lf 3359035) (lf 3359035))) (node (node (lf 1564831) (lf 1026906483659063324) (lf 1564831) (lf 1564831)) (node (lf 1646665) (lf 1035937872975020104) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 936849886690279432) (lf 66528037642313) (lf 66528037642313)) (lf 3244399))) (node (node (node (lf 4630814725) (lf 100064887128118) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 14362165334) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 123152819372128) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 828747003898052630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 900814488306286616) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 9150611975841031946284) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159665344712) (lf 101165137043478) (lf 123159665344712) (lf 123159665344712)) (node (lf 3260687) (lf 7453250308979743342630) (lf 3260687) (lf 3260687))) (node (node (lf 118209782145171) (lf 7527046286976412385308) (lf 118209782145171) (lf 118209782145171)) (node (lf 6644359235) (lf 963872580879171642) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1130517868430622782) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 999910180299456586) (lf 3227975) (lf 3227975))) (node (node (lf 2885984291) (lf 1116978477548781596) (lf 2885984291) (lf 2885984291)) (node (lf 13490495625) (lf 112157702963276) (lf 13490495625) (lf 13490495625)) (node (lf 7181262891) (lf 8560289124092278980616) (lf 7181262891) (lf 7181262891)) (lf 3506553))) (node (node (node (lf 1237127) (lf 1008918476045942860) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 15301738596) (lf 4228259887) (lf 4228259887)) (node (lf 8265082710607389065360) (lf 138000118751274) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056379) (lf 882806692101259286) (lf 2056379) (lf 2056379))) (node (node (lf 3288473609) (lf 1116994970222805016) (lf 3288473609) (lf 3288473609)) (node (lf 1515703) (lf 900819988146356278) (lf 1515703) (lf 1515703)) (node (lf 6510321755) (lf 137999044624410) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 936839987327451174) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 7822257242551085383708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 1035930175990972474) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307766132901) (lf 630578719320277000) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375445) (lf 936859778536783942) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (node (lf 113263389532354) (lf 1035944469373599828) (lf 113263389532354) (lf 113263389532354)) (node (lf 130307430383788) (lf 7453160222693544607756) (lf 130307430383788) (lf 130307430383788)) (lf 3539327)))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 12483166266) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301325) (lf 8486511197877514797142) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 999900281742016524) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 123154631311456) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 8412616112101741101100) (lf 11879702701) (lf 11879702701)) (node (lf 14295916741) (lf 666609718516678668) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 828755800259641370) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 123151745499160) (lf 14161191059) (lf 14161191059)) (node (lf 4094124061) (lf 1008906379203444790) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034719) (lf 1130517866820010022) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 936842186350706730) (lf 3244331) (lf 3244331))) (node (node (lf 14832345229) (lf 9150503880653881835548) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172895966150788) (lf 1026930672914874440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135255501365414) (lf 6494019600652427411464) (lf 135255501365414) (lf 135255501365414)) (lf 3514795))) (node (node (node (lf 1597603) (lf 963864887586111532) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1117015860944044122) (lf 6375989323) (lf 6375989323)) (node (lf 1126035161941164210) (lf 828755799856988180) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7526974222789667537028) (lf 85767946993688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12013838485) (lf 963864885371519020) (lf 12013838485) (lf 12013838485)) (node (lf 16577650839) (lf 1130496974890811412) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 112160655638556) (lf 14295474325) (lf 14295474325)) (node (lf 1564849) (lf 8412616119798322495546) (lf 1564849) (lf 1564849)) (node (lf 193520556802128) (lf 138001461477438) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309885) (lf 909831590682116158) (lf 3309885) (lf 3309885))) (node (node (lf 14966579355) (lf 1116978477548650524) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 1117002666804641864) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 855758700689211400) (lf 136904835899593) (lf 136904835899593)) (lf 3457393))) (node (node (node (lf 13221568645) (lf 102263910383674) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 15301640282) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1035953266137808996) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 7453223278585886048278) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695883) (lf 94565516541976) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 1116987273641803820) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966664) (lf 909809595953266710) (lf 136354475966664) (lf 136354475966664)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 963870386419851398) (lf 8412490002516081475612) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14161584323) (lf 9150548933142830039098) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 1044957171689521246) (lf 3408201) (lf 3408201))) (node (node (lf 3422904355) (lf 109962706092076) (lf 3422904355) (lf 3422904355)) (node (lf 15638012041) (lf 1008918474234003532) (lf 15638012041) (lf 15638012041)) (node (lf 7315742821) (lf 6124985642184786214924) (lf 7315742821) (lf 7315742821)) (lf 3375485))) (node (node (node (lf 9739988966106397196292) (lf 1008922874092453972) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 385067) (lf 136354877866086) (lf 385067) (lf 385067)) (node (lf 1008921229187940496) (lf 1130480481410842632) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1711431637323710524) (lf 999900282413105174) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1187981) (lf 1008916274136809496) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 918834386655871030) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 8560226090190170095654) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 837755299711893532) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 7822338331533634011208) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 7453151213295266594824) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490133) (lf 8191291228506517274698) (lf 3490133) (lf 3490133))) (node (node (lf 11611185315) (lf 12214550582) (lf 11611185315) (lf 11611185315)) (node (lf 112163810721930) (lf 1008922871877861460) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584145455) (lf 7453223273088327909388) (lf 7584145455) (lf 7584145455)) (lf 10470121500)))) (node (node (node (node (lf 1138821) (lf 1106026) (lf 1138821) (lf 1138821)) (node (lf 58827831877675) (lf 13422510152) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1026938369899003990) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 8560172032700990390284) (lf 679987) (lf 679987))) (node (node (lf 42334217805837) (lf 125353654567012) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 918828888023990316) (lf 3959873587) (lf 3959873587)) (node (lf 14295802005) (lf 1130493675819008012) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 7453277323980437848090) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 123152416636952) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 1026920778115612726) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376087639) (lf 1130507971483648042) (lf 6376087639) (lf 6376087639)) (node (lf 3178801) (lf 882806693846089776) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 954848890426392604) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 8412724213885960978504) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 828759097586614280) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 94565516541963) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416811) (lf 125358553464916) (lf 59926672416811) (lf 59926672416811)) (node (lf 778319) (lf 126450951569498) (lf 778319) (lf 778319)) (node (lf 2023543) (lf 909828289731313684) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 14227767320) (lf 253969) (lf 253969)) (node (lf 101167016476820) (lf 1035922479141044268) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711868629) (lf 1130514567077117972) (lf 16711868629) (lf 16711868629)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765))) (node (node (lf 30238650343447) (lf 123155772080156) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105529) (lf 918836584605384762) (lf 2105529) (lf 2105529)) (node (lf 1843421) (lf 114361558278224) (lf 1843421) (lf 1843421)) (node (lf 3309887) (lf 909834889216999492) (lf 3309887) (lf 3309887))) (node (node (lf 1302685) (lf 1008892085954936860) (lf 1302685) (lf 1302685)) (node (lf 44535120437257) (lf 954875278302806092) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093896) (lf 882780298453483528) (lf 136355080093896) (lf 136355080093896)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 918844284475113544) (lf 11074183301) (lf 11074183301)) (node (lf 792728653582860428) (lf 16643981402) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 1117018059967430756) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1117028512710705334) (lf 8560036930209727168534) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433759) (lf 100061598367768) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 8486340043499488362550) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 936849888703545382) (lf 3211543) (lf 3211543))) (node (node (lf 153933305790472) (lf 9150359765465805717532) (lf 153933305790472) (lf 153933305790472)) (node (lf 1017928978064244931) (lf 102262098313274) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731139018789) (lf 1130517869235929162) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260747) (lf 8560172060188781084734) (lf 3260747) (lf 3260747))) (node (node (lf 12013838499) (lf 11543461932) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 7010429357724455305228) (lf 7584194637) (lf 7584194637)) (lf 3473789))) (node (node (node (lf 9740205143287027277830) (lf 1117009265149542484) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702699) (lf 7379517379178834346028) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 882787995034877974) (lf 2105581) (lf 2105581))) (node (node (lf 11879456905) (lf 1117002666804314136) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 9150539923744552026166) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820701) (lf 1130511269615927332) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 855785095679164458) (lf 3522845) (lf 3522845))) (node (node (lf 837755303000948874) (lf 7822320292945868685340) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 112713432342661) (lf 918844282260521032) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 7453160220494521352200) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 15369347237) (lf 12214681654) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162635) (lf 9150611997831264501844) (lf 59928820162635) (lf 59928820162635)) (node (lf 876623) (lf 7231871351402665394188) (lf 876623) (lf 876623)) (lf 85771235967004))))) (node (node (node (node (node (lf 286725) (lf 12214951990) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 116560715481146) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939107644646129676) (lf 1117009263874408532) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584161841) (lf 828759097855049740) (lf 7584161841) (lf 7584161841))) (node (node (lf 109960827576454) (lf 123154631229530) (lf 109960827576454) (lf 109960827576454)) (node (lf 12819226791) (lf 7822257251347178405932) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 1130507969201946632) (lf 14430134467) (lf 14430134467)) (node (lf 974911) (lf 7674755344256643710998) (lf 974911) (lf 974911))) (node (node (lf 1204243) (lf 1117004865827602456) (lf 1204243) (lf 1204243)) (node (lf 11584834533905444192282) (lf 9150548930943806783542) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 1044936280029069354) (lf 3211559) (lf 3211559))) (node (node (lf 10537361557) (lf 9150485866255372320796) (lf 10537361557) (lf 10537361557)) (node (lf 117111747289221) (lf 9150539933640156676168) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663)) (lf 3490139))) (node (node (node (lf 1335431) (lf 16643981323) (lf 1335431) (lf 1335431)) (node (lf 102816082665643) (lf 136352864600136) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 9150621006130030886998) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023603) (lf 8560226075896518934540) (lf 2023603) (lf 2023603))) (node (node (lf 112710479126669) (lf 136348770959466) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550856883) (lf 954857685043019820) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248672326) (lf 1130507969470382092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 8191210137324945391642) (lf 3449251) (lf 3449251))) (node (node (lf 46731190542357) (lf 126450951569432) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325087) (lf 100063075188790) (lf 12819325087) (lf 12819325087)) (node (lf 123160269340830) (lf 1130525563669954602) (lf 123160269340830) (lf 123160269340830)) (node (lf 3359031) (lf 882802288686039088) (lf 3359031) (lf 3359031))) (node (node (lf 6375858207) (lf 963856089681149980) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 1026930673720262728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 882806691161735176) (lf 66528037642341) (lf 66528037642341)) (lf 3441003))) (node (node (node (lf 4630618117) (lf 954863185889493046) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 14362034262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1026943867859796064) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 1044916484390305812) (lf 974935) (lf 974935))) (node (node (lf 1187979) (lf 917528) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 1008900882047959084) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950549) (lf 1130494776001740822) (lf 16711950549) (lf 16711950549)) (node (lf 3162383) (lf 936838887815823396) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546404981246148614) (lf 136349911810076) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 5033730115) (lf 954865382698156090) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 122058139484230) (lf 3342661) (lf 3342661))) (node (node (lf 123155906789520) (lf 1035913683316555804) (lf 123155906789520) (lf 123155906789520)) (node (lf 128107132035269) (lf 9150548943038434689100) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930565173291) (lf 1044909887320539144) (lf 59930565173291) (lf 59930565173291)) (lf 3424633))) (node (node (node (lf 319495) (lf 109960491827272) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 137998105485324) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130793) (lf 7231916392896497319958) (lf 16712130793) (lf 16712130793))) (node (node (lf 1140957193) (lf 1008908577555300376) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 7822320307239519846454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 138001058578458) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3424537) (lf 882796791127900198) (lf 3424537) (lf 3424537))) (node (node (lf 50031738724379) (lf 819740901605031964) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042086981) (lf 1026922976736215098) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132963) (lf 6272523563778688778248) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211601) (lf 936856480001867844) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 11543642156) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 963886875604074580) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 14362001419) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 117655261102166) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577312604388730732592) (lf 882806691430170636) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 352267) (lf 7516930059) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 837764095804915756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12544308438262509879316) (lf 1130517864806744072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2105569) (lf 6272640667264605274138) (lf 2105569) (lf 2105569))) (node (node (lf 10134659219) (lf 1008923970718318616) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998013082) (lf 100063075057718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332690034775) (lf 1130511269750145062) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 7674728333653995716650) (lf 3326247) (lf 3326247))) (node (node (lf 121506572230805) (lf 8412634117704157593628) (lf 121506572230805) (lf 121506572230805)) (node (lf 7822338331541218279556) (lf 963880278534307912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108013067185963174) (lf 747672309632122888) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440993))) (node (node (node (lf 1597579) (lf 837764092583575559) (lf 1597579) (lf 1597579)) (node (lf 837765199746654346) (lf 125358016593996) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 1035951066443415642) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 819740897712504856) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824083) (lf 963864884297777196) (lf 12550824083) (lf 12550824083)) (node (lf 14430134423) (lf 1130525561656688652) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 828753601907441700) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 100066027552796) (lf 14295408787) (lf 14295408787)) (node (lf 12819308721) (lf 7822320309438543102010) (lf 12819308721) (lf 12819308721)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 936845484885590064) (lf 3391803) (lf 3391803))) (node (node (lf 1826975) (lf 1035913683048022044) (lf 1826975) (lf 1826975)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835916005) (lf 999900281473581064) (lf 136904835916005) (lf 136904835916005)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 100063074762763) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 14362214486) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 1117015860944126048) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 7010456384819777716246) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 94564040146968) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 1035922479409578028) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354475983060) (lf 138001058545686) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293455) (lf 828759099599880230) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 7822194192156302082076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5570650179) (lf 8265105217603160948794) (lf 5570650179) (lf 5570650179)) (node (lf 15369789635) (lf 1130525565012131902) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 1044946176573243466) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 1116978477548830748) (lf 2886000675) (lf 2886000675)) (node (lf 15638077641) (lf 1117004865827717196) (lf 15638077641) (lf 15638077641)) (node (lf 13355929156955920744490) (lf 5534689831825006821388) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539321))) (node (node (node (lf 1368199) (lf 112159515033676) (lf 1368199) (lf 1368199)) (node (lf 401455) (lf 136354743648356) (lf 401455) (lf 401455)) (node (lf 941365585509941392) (lf 138001460928574) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 893021) (lf 101165136658454) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 918844280247222296) (lf 5435957257) (lf 5435957257)) (node (lf 16711622839) (lf 900819988549009462) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1130514567479771162) (lf 6241869909) (lf 6241869909)) (node (lf 3195163) (lf 999890383050162214) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 837755298638151708) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 1035930176393625658) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108474179749) (lf 7453115184498247565320) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 999910174259494982) (lf 3391829) (lf 3391829))) (node (node (lf 1315075282931302404) (lf 112162400469046) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 927853687049044106) (lf 116555346821204) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7584178279) (lf 6272586616372495335436) (lf 7584178279) (lf 7584178279)) (lf 94567328481304)))) (node (node (node (node (lf 548883) (lf 15033524320) (lf 548883) (lf 548883)) (node (lf 1035927981531652230) (lf 136351925076026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323533) (lf 1008923971389489238) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 7453340366678639755276) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 123152819290123) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 900814490588217388) (lf 11879686289) (lf 11879686289)) (node (lf 14295916693) (lf 1130484879725854732) (lf 14295916693) (lf 14295916693)) (node (lf 3219847) (lf 7010528444612839030810) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 7114276888) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 1008906379606097974) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 1130525563401519142) (lf 6510338135) (lf 6510338135)) (node (lf 3260715) (lf 7674755355251759988778) (lf 3260715) (lf 3260715))) (node (node (lf 121506572181645) (lf 954848888949997596) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167501956) (lf 109958277054536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255434215590) (lf 7453250292487068925960) (lf 135255434215590) (lf 135255434215590)) (lf 3539297))) (node (node (node (lf 7158066364012550996100) (lf 94567328858156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 117661971955796) (lf 26941055131685) (lf 26941055131685)) (node (lf 647243) (lf 125351439925338) (lf 647243) (lf 647243)) (node (lf 991349) (lf 7453250299084138692628) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 85769423388696) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416491669) (lf 963864885774172204) (lf 12416491669) (lf 12416491669)) (node (lf 1108007568553951382) (lf 1130500273425743892) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 7674611236765148987428) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 116558702215196) (lf 14295408773) (lf 14295408773)) (node (lf 2105535) (lf 900822187169611834) (lf 2105535) (lf 2105535)) (node (lf 15101321425) (lf 12348989510) (lf 15101321425) (lf 15101321425)) (node (lf 3211583) (lf 936853188446388286) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 8412724189696705167388) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 954875277229064268) (lf 44535120453641) (lf 44535120453641)) (node (lf 136355080093924) (lf 7453340364479616499720) (lf 136355080093924) (lf 136355080093924)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 102262098051083) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 15435874394) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 9150621013826612281444) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781975) (lf 828753600967917590) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302663) (lf 900819985864507416) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 1116987273641852972) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189211) (lf 1130514567211335702) (lf 52233044189211) (lf 52233044189211)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925))) (node (node (lf 7896026205551422750854) (lf 8486276978811053899804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235326147) (lf 1026922976333479994) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 138002265882694) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162443) (lf 882809985267433534) (lf 3162443) (lf 3162443))) (node (node (lf 6644129827) (lf 112161729380396) (lf 6644129827) (lf 6644129827)) (node (lf 1044949476249731208) (lf 9150593979034708475980) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742797) (lf 6272559594774731063308) (lf 7315742797) (lf 7315742797)) (lf 3391869))) (node (node (node (lf 79791760533807327459983364) (lf 116557561544788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 917610) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1130484879457419272) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1044936278686892054) (lf 2105595) (lf 2105595))) (node (node (lf 11879456909) (lf 1026930672914726936) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 9150503894947532996662) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321741) (lf 1130496975964553252) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 8560289140584953397286) (lf 3375389) (lf 3375389))) (node (node (lf 6862900449933387776138) (lf 837755300114546716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 7896125307828606435400) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 828744803935240200) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3539285) (lf 8560289163674697580624) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263322349706) (lf 1008922872280514644) (lf 113263322349706) (lf 113263322349706)) (node (lf 925743) (lf 7674584201973245181964) (lf 925743) (lf 925743)) (lf 774704907143184412)))) (node (node (node (node (lf 1204357) (lf 868363) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 125357748158536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 1026938370301657174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13651122103079349665842) (lf 909804095509413900) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 80999653353768227677749252) (lf 125351842578443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499315) (lf 8412634126500250615852) (lf 1499315) (lf 1499315)) (node (lf 121510330671253) (lf 1130494775330652172) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 909828290133966874) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 123152819290136) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 9150611981338590085174) (lf 4228341815) (lf 4228341815)) (node (lf 6376087631) (lf 1130511270018580522) (lf 6376087631) (lf 6376087631)) (node (lf 3211569) (lf 909828291610361904) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 1008916274808094792) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7453277314084833198088) (lf 57731273498697) (lf 57731273498697)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 94567329038380) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 126458065109076) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 126451354222682) (lf 14027448523) (lf 14027448523)) (node (lf 991351) (lf 936849887495585812) (lf 991351) (lf 991351))) (node (node (lf 385041) (lf 737304) (lf 385041) (lf 385041)) (node (lf 11946721428) (lf 94565114265644) (lf 11946721428) (lf 11946721428)) (node (lf 15101255881) (lf 1130517865612050452) (lf 15101255881) (lf 15101255881)) (node (lf 3195149) (lf 909828290805055524) (lf 3195149) (lf 3195149))) (node (node (lf 47830836387863) (lf 125354795368476) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105521) (lf 8486421110491804434490) (lf 2105521) (lf 2105521)) (node (lf 1843409) (lf 138002669437008) (lf 1843409) (lf 1843409)) (node (lf 3350935) (lf 936856486981271620) (lf 3350935) (lf 3350935))) (node (node (lf 1843359) (lf 9150593952646429409308) (lf 1843359) (lf 1843359)) (node (lf 57729259970569) (lf 954875278705459276) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 7674728314962298044424) (lf 136355080077512) (lf 136355080077512)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 954873081494143048) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907620) (lf 125359358771296) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 126451354255462) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 828755799991205910) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 100062672109592) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 837769593363054646) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 999900283486847014) (lf 3227927) (lf 3227927))) (node (node (lf 153933305774088) (lf 7379517370382741323804) (lf 153933305774088) (lf 153933305774088)) (node (lf 1613893) (lf 1116994970223067194) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 1130525565817438282) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342667) (lf 909831583300108350) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 123156845821996) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1035940071595622476) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 7231790286609372577804) (lf 7584194605) (lf 7584194605)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 117657073041494) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1130494775062216712) (lf 5839151171) (lf 5839151171)) (node (lf 2105565) (lf 7674728322658879438870) (lf 2105565) (lf 2105565))) (node (node (lf 14026940553) (lf 112156226453528) (lf 14026940553) (lf 14026940553)) (node (lf 32439015923739) (lf 8412679167994082541622) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241755165) (lf 137999715713060) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 101166478835754) (lf 3178789) (lf 3178789))) (node (node (lf 837756402512576650) (lf 900805693421453340) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 954873078205808712) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 7674521149379438624776) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 15369281669) (lf 12214730806) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 1035944469642133588) (lf 44535388921869) (lf 44535388921869)) (node (lf 843855) (lf 7453232280287582666764) (lf 843855) (lf 843855)) (lf 85771236016156))))) (node (node (node (node (node (lf 548869) (lf 12483387450) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 117660227125306) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 1026938369496268886) (lf 114912724082885) (lf 114912724082885)) (node (lf 7583965233) (lf 7453277316283856453644) (lf 7583965233) (lf 7583965233))) (node (node (lf 109960827576452) (lf 7114276875) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 837764094731173932) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1130511267736879112) (lf 14430134419) (lf 14430134419)) (node (lf 778303) (lf 8191264178321450680342) (lf 778303) (lf 778303))) (node (node (lf 1543675923) (lf 116555346771992) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 1026920777310224438) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 7453340383171314171946) (lf 3227943) (lf 3227943))) (node (node (lf 10537361549) (lf 7822338307344378200092) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 963880277460566088) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 8560027915313891016712) (lf 128108608643239) (lf 128108608643239)) (lf 3318163))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 102815948431523) (lf 116561923440716) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 117655261233238) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 5682272796012252938260) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 136348770959472) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 954857686116761644) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 137998105100300) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 909811792090808346) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 126451354222616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819292335) (lf 1116992771199942710) (lf 12819292335) (lf 12819292335)) (node (lf 123160269275294) (lf 138001058758704) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 7674728336952530599984) (lf 3424567) (lf 3424567))) (node (node (lf 1302683) (lf 9150548916650155622428) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 101164197134344) (lf 62129454227529) (lf 62129454227529)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 100064886997046) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 123159664394326) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 9150612004428334268512) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 8560226080294565445652) (lf 974903) (lf 974903))) (node (node (lf 1187975) (lf 16643981336) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1026915280154820652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711852233) (lf 1130496975025029142) (lf 16711852233) (lf 16711852233)) (node (lf 3211535) (lf 8560226089090658467876) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279848181766) (lf 6715389547731715719196) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 5033746499) (lf 954865383100809274) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 138001460543550) (lf 6778806339) (lf 6778806339)) (node (lf 3162439) (lf 127555697705030) (lf 3162439) (lf 3162439))) (node (node (lf 1335331) (lf 1035913683719208988) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 1008918473160212556) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459531) (lf 8560199052099731406856) (lf 7181459531) (lf 7181459531)) (lf 3449251))) (node (node (node (lf 581639) (lf 954875280517398604) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 126459138850916) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556881) (lf 137999716098084) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712016057) (lf 7453277321781414592534) (lf 16712016057) (lf 16712016057))) (node (node (lf 3288473613) (lf 102261695397912) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 900819987072614454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 1130507970409906202) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 7674728331454972461094) (lf 3490073) (lf 3490073))) (node (node (lf 50031738740763) (lf 9150404801462079504412) (lf 50031738740763) (lf 50031738740763)) (node (lf 97926090784102505085681668) (lf 1026922977138868282) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474425509) (lf 6493884492663606050824) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244369) (lf 1044942872669372484) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 9150548947436481200212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 8559955859918876213260) (lf 15906676909) (lf 15906676909)) (lf 3441023)))) (node (node (node (node (lf 286731) (lf 1138778) (lf 286731) (lf 286731)) (node (lf 819750800901554310) (lf 126456320278586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 1117010363385856086) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 909828289194442764) (lf 974965) (lf 974965))) (node (node (lf 614411) (lf 9329049690) (lf 614411) (lf 614411)) (node (lf 1369155862660497424) (lf 837764096207568940) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 102762974726246480931749908) (lf 1130525561388253192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 117654858416152) (lf 10403094675) (lf 10403094675)) (node (lf 1126002723126591642) (lf 1116992771199811638) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 53332690034767) (lf 137999849930790) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162411) (lf 8560172049193664806954) (lf 3162411) (lf 3162411))) (node (node (lf 10537312397) (lf 918820093004709916) (lf 10537312397) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 963880278936961096) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127558852821158) (lf 7453232278088559411208) (lf 127558852821158) (lf 127558852821158)) (lf 3473761))) (node (node (node (lf 1335443) (lf 918828891312324652) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 13691076684) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 663631) (lf 123152416637018) (lf 663631) (lf 663631)) (node (lf 1859763) (lf 828753600833699860) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 900805692213133336) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416606373) (lf 8265105209906579554348) (lf 12416606373) (lf 12416606373)) (node (lf 16577716439) (lf 1130485979774369812) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 7453232293481722200100) (lf 3178761) (lf 3178761))) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 1564857) (lf 7896107285733515526202) (lf 1564857) (lf 1564857)) (node (lf 1585320401457348688) (lf 1130517867491098672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 1044931877553094704) (lf 3506491) (lf 3506491))) (node (node (lf 10671579287) (lf 85769021243420) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 109958679838792) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 1044936277747367944) (lf 128108608659657) (lf 128108608659657)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 102263910252602) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 136353804124246) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 1117015860944175200) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 7453178242589612261398) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 1026915279751708696) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 1035922479812231212) (lf 105015777091735) (lf 105015777091735)) (node (lf 136353804878024) (lf 1130507970141470742) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326223) (lf 7231916401692590342182) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 7895981168451274506268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644392003) (lf 8412679170193105797178) (lf 6644392003) (lf 6644392003)) (node (lf 15369789603) (lf 138001863196740) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 999913478834339920) (lf 3293511) (lf 3293511))) (node (node (lf 3422871587) (lf 100067101294636) (lf 3422871587) (lf 3422871587)) (node (lf 14027399305) (lf 8412724216084984234060) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 5682263784414951669772) (lf 1941613) (lf 1941613)) (lf 3187075))) (node (node (node (lf 1122313) (lf 1117004867103031372) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 15435907174) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229322190992) (lf 138002266234954) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 892989) (lf 909828289865531414) (lf 892989) (lf 892989))) (node (node (lf 5436219409) (lf 954873077803057176) (lf 5436219409) (lf 5436219409)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1130517866014703642) (lf 6241869901) (lf 6241869901)) (node (lf 3244315) (lf 7674755353052736733222) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 8412553052910864777244) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 102262098444346) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 7674476113383164837896) (lf 130307497435301) (lf 130307497435301)) (node (lf 3424597) (lf 1044949469739221062) (lf 3424597) (lf 3424597))) (node (node (lf 1315106069256880132) (lf 116560447045686) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 927853687049044106) (lf 116555749474388) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 925803) (lf 828747003226963980) (lf 925803) (lf 925803)) (lf 112159514787864)))) (node (node (node (node (lf 548899) (lf 15301959780) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 112163608428616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 1008923971792142422) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7453367388276404027404) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 97318457409680) (lf 900814490990870572) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832804037) (lf 1130485979237498892) (lf 14832804037) (lf 14832804037)) (node (lf 3227907) (lf 7453250302382673575962) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 7516930072) (lf 12013723795) (lf 12013723795)) (node (lf 1423171021246398492) (lf 9150593966940080570422) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 53332690001951) (lf 1130500274902138922) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309867) (lf 8191264189316566958122) (lf 3309867) (lf 3309867))) (node (node (lf 990878240020267148) (lf 8412670146501176623132) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 43435608825923) (lf 109958679707720) (lf 43435608825923) (lf 43435608825923)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841)) (lf 3375461))) (node (node (node (lf 1089541) (lf 1008900883859898412) (lf 1089541) (lf 1089541)) (node (lf 33538393350187) (lf 14227816532) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989319) (lf 125351842578522) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7453277320681902964756) (lf 958565) (lf 958565))) (node (node (lf 7527046286980976582794) (lf 11543085080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12349489316) (lf 9150548925446248644652) (lf 12349489316) (lf 12349489316)) (node (lf 15101255893) (lf 1130507970007253012) (lf 15101255893) (lf 15101255893)) (node (lf 3293449) (lf 8560054952304818077732) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 117658213859356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515697) (lf 900822187572265018) (lf 1515697) (lf 1515697)) (node (lf 1843423) (lf 16845832262) (lf 1843423) (lf 1843423)) (node (lf 3244351) (lf 999903583229689918) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 8486511165991677591580) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 7674701293364533772296) (lf 128108541542600) (lf 128108541542600)) (lf 3506545))) (node (node (node (lf 11074117765) (lf 1116994970222804999) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 868442) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192721) (lf 125351842627684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 7231871356900223533078) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 918834384642424856) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 7379535399074901999670) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398212635) (lf 1130517865746268182) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 101166210400294) (lf 3277077) (lf 3277077))) (node (node (lf 13745439023113) (lf 774704904928591900) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 1035930175722438714) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 138002668585030) (lf 1876069) (lf 1876069)) (node (lf 3195211) (lf 7674728344649111994430) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 116559775957036) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 6493920523659648335884) (lf 7315742765) (lf 7315742765)) (lf 3416479))) (node (node (node (lf 9740205138888510980100) (lf 116555749425163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 385063) (lf 16643981418) (lf 385063) (lf 385063)) (node (lf 5839167571) (lf 1130485978969063432) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 7453340372176197894166) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 109958276907032) (lf 14026940557) (lf 14026940557)) (node (lf 33539064422427) (lf 954863183674900534) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321693) (lf 1130500274499485732) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 7453277332776530870314) (lf 3440925) (lf 3440925))) (node (node (lf 711654513434574986) (lf 9150422815860589019164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747322053) (lf 918844281186779208) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062975421309026468) (lf 7231799291609604079624) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359063)) (node (node (lf 15369281699) (lf 125356540198966) (lf 15369281699) (lf 15369281699)) (node (lf 1679437) (lf 1026937270387376212) (lf 1679437) (lf 1679437)) (node (lf 876647) (lf 8560027917512914272268) (lf 876647) (lf 876647)) (lf 819740903416971292)))) (node (node (node (node (lf 1335429) (lf 1138794) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 126457259802696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 9150611998930776129622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056439) (lf 936825693676290060) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 125353654616164) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1532083) (lf 918828889097732140) (lf 1532083) (lf 1532083)) (node (lf 990909030104334484) (lf 1130496974353940492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293443) (lf 936849887898239002) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 125351439925272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341791) (lf 1035927976967716918) (lf 4228341791) (lf 4228341791)) (node (lf 6376087583) (lf 138000118366250) (lf 6376087583) (lf 6376087583)) (node (lf 3244337) (lf 936849889374634032) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 963856088204754972) (lf 6375596059) (lf 6375596059)) (node (lf 47834057990211) (lf 1008916275210747976) (lf 47834057990211) (lf 47834057990211)) (node (lf 66528037642343) (lf 7674638242969750470664) (lf 66528037642343) (lf 66528037642343)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 1116987274916986924) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 14227947604) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 7517061210) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7453340371076686266388) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 15033171992) (lf 385055) (lf 385055)) (node (lf 12349374612) (lf 94565516918828) (lf 12349374612) (lf 12349374612)) (node (lf 16711950551) (lf 1130525562193559572) (lf 16711950551) (lf 16711950551)) (node (lf 3244301) (lf 7453340379872779288612) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (node (lf 140750240546992) (lf 918836585679126586) (lf 140750240546992) (lf 140750240546992)) (node (lf 2105569) (lf 122058139672670) (lf 2105569) (lf 2105569)) (node (lf 3547567) (lf 999906881764573252) (lf 3547567) (lf 3547567))) (node (node (lf 1286289) (lf 1026906484061798428) (lf 1286289) (lf 1286289)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 8191237149027105013768) (lf 7315742795) (lf 7315742795)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 109960491647048) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 126458870415456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 1117019159479009382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1693419988264583272) (lf 7453250300183650320406) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 1116992771199516696) (lf 1695919) (lf 1695919)) (node (lf 7010591510958326464662) (lf 837769593765707830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 765696606900404250) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277079) (lf 1044936279760633894) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 7527091322972686172188) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1008908578226700346) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280612) (lf 1130525566220091472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375437) (lf 1044939574134489150) (lf 3375437) (lf 3375437))) (node (node (lf 11476983971) (lf 125355869110316) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1035940071998275660) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 666609715362562060) (lf 7315693645) (lf 7315693645)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 1035945568885194763) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 819749697698054188) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1130496974085505032) (lf 14430150867) (lf 14430150867)) (node (lf 1941725) (lf 8560172038198548529174) (lf 1941725) (lf 1941725))) (node (node (lf 1450129) (lf 1008918473160097816) (lf 1450129) (lf 1450129)) (node (lf 11584834534455804051498) (lf 8486466144289054965814) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305045) (lf 1130514568150859812) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 909828291207708714) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 8412616103305648078876) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 8412670170690432434248) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 7453178234893030866952) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 1035944470044786772) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521123394619293742) (lf 828755799320117260) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 1116978478823964700))))))
set_option maxRecDepth 524288 in
private def p31439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aea85ac091009a02c2859c66b0bde2daa4e3c66b187a2db40b289c6a16319e4026804f032d42be01c86a100ee081435780170d221d1c1d2502b887a40aa7dac43508723552351c75101861a8c36746a18e061c2c34886a10d5e1d3c7da50ad8d3242ae36480c2a15341c4136866b20e6338468f8d2318fe10e43038c3d16da059c853c0c30d8a1b2434886990d5e1d2c7dacfb500ed42961a180c3074a1b24851c7bf0e95428638587870e9d427e03280671a1d4276046826d0cd64274217860718ba30f45b6821b05161c6c34886c50e06030c84c816719b942766898d57213210e438586a10e9e0e941d383470942356c220852aa1370cbc6a05099839a0812815c0912055425e10d8b6ca12b0d1c25183a8a12700bc118509180ca19ac1019021038e345c847c283046141d62e5834709b60f9a80ec0932039328e046823901ce41d21e8c3d1208e40b41978ca31a31423636e8140a10f0414085903919c1349e085906e9947349c1e8832f208e0a1433581ab06560b0416c90871945422e039800302814226077842f20d941ae83580c2a10f333403690870336042c03180e7047209cc04690892116038421380c30d8a1b2434886990e361b7414681490c0e34f421f8d41094634da845c0cd0202070c69e85270c0e350455f85111589422604b88390b9634e2843c62b19ca40f40c282b8a10b1af4841c7d10e39349e1978d26a103013c03e5063812e404e21e80e087a30a14036901303ae418c0d583d0a0df41bc061507f8f7e1b7283ec5ef118941ee36e90798f7e1b22837c6cb20b73f3c0a043d1850a03cc80980570122416c036866b0656038416c905120de08cc1e8506d8186181c835c6cd051a1c86350872087a319ac1e8906b20da41e47d4844120f6066c66b8cd50c0e172c5b78167187d41ee6778ced0c0e172c53a5079a0f233c40d18cc0a0f3066c0cf8cd887a30f446934fb5800e0e921e8d073084e075c03686270c3e41d407780eb1f6a31fc69183d10b1608427dac0eb00da01f463c9071087a3ed464590778b96295a83ac26d2036018c0338cd0a0e7022c0468ce0a0e303bc0758c8ca0df18ac80b82b8a0db338c0cd8cc8a0d733840cd8cc6a02f02440c79016a0d31f3c36c506780e6030c80cd0190d5d41962518148a0c70b3410750618f5a1bc2809c62b20260b3415b4cfb99f631ec1d88cfca0bf19ac10d905d8bee283a809c2852025416e33581df046141662bd83a8a0af0b04827505584d2019480d5031a0621c0a829c19b028141460c3903ca09f0a247ec8202a09b1f3c381504b8666411a824c7d10dd9411e33b866b04be098c04a828320854116131904383b208c2820c7cf0e8d40fe2158067033e030c36286c90d221a643b1874b08b214341d1475b8dda1a763e886c68d2b05ac37686f10d2a1a74363875b0186002c1f0503d8cd640ee0498178a02b18ac30f806b00da0b9480a503983621ca281bc10d029940d636f87ad0e1140ce0a080730db240c63e786aea05f1f44369502d8cd6408e04a9022a057102c1f84fc7812e3f1a814c6a10e15409e026807c8f471f5c3d150258e16030c35086cca03b19ac80e5023850608b2810c1cd0405407e29b8526a03b04540be501b8512030c38d90198f9e1b1280bc0550161405633580d501ae0caa809c66b03560caa808c0cb0655403e0368285201b075c10747b380da0a140eb82108d4f1a9c3d943c780a60f1a805c0f900f91ca633586ab812605f2163c6ab0e51078e0f081e30c65080610082c68d531aa43e5500989ee14c2052c0a50849401e31f85a30cbd060e0b281828d5b1f0435687e1200b18f43445003853a0ae2800c6150d113ffe7e480349ffb14c431c84770f1a1dbc2464ffb83b2015c0ff4ff98c8e1a22392c7e30e493fde31a86629feb11dc7f74ff3827e0b223dec7bd0c391e1637b876f8f8e1dba373c6a90dcd1cbe3c287930e5d1df63f1877c8e4f1df43f187c08d4b1a9439382c89fe31dac3bbc7e30eed155601780310aa93fbe3268fed827e129a7f5c28304513fa6140822a9fcf140c2f2838308353f9632f8fe38a5e11ce3e287c70f1911a623480cd08e53f8631c847709153f7e00e803107193f76185830f012a0764141822a9fb701a407d807c810701a41e980829fb31c0c7ebc7cf0e350c3e335830e9fab033406e81c49fa701a407c807e9fa31d347e7c7ad0dbd3f3614f82b69f97034c06c80348f3719cc3cd87c70fb13f260ed81dd0c653f1e22083f49f8b01a408083cf00fd3f0e28084209f8310fc7dfc1ad0a453ef607c8fbb80d201f27dcc0f91f6f01a41e5807e9f6b3ea42924fb3821a04da7d8c50108490f4603483d101013ebe2f486809f5b14e421f84709f571d1c3e787628a4b322c26d8c8e87db025c1a883ec8a43149406e85209f5306b47d3c539087e149a1e3c06901fa0f1c03f43ed880e10f41f64fa5890a121c31882b71f4707f40fb80349f43141c3404f9f89de0f6c2ea8f9d89be19cc3be8f9b8fc61f4a7ccc6350cc2157c7cbc7c30f331f5c3cc4f958bd23e4e28086809f2313bc1ed84e49f1f13ac2704f8d8f823e2e3f187e09f1318d432086629f0f04740bb4f858c5a188c2c54f838c6a3e0632186629eff120424180349ef73dec7bec5d714e93dee0fd89e49ef313ac2868f7788f6137a32fc6350cbd) (ReplayFast.packedGroup 6 0xec48b183a4a2cb069c651914920e610e40cc806104e2030c36487bf0e96036c06a81ad22c645928cdc2c1041d45ee03083a7074a12841a3852122c9429e0d681ab1a9935061968d408d0743943b34217842e1a0c0d58d28a01b0c547cd43df84e20bec00a801702da0f7c1114683842e06b41a7c6871a610d361db823b80c2429a10bc1a719464524839819900c20f448c9900d035a339c6368d1b1a9a06a48cd8ccf0186042c36382170fa2172c26d86ed0e221d5c0b6816b07ca0f9c17e82f709fa1a0c00b834f069a08ec10f500da33606b465183d12292464c0d390730332018406186c50d961f3c3d6871b0e721a1c8bd8d2505f60c84160900d1a0608d4144516581ba033c0308d5d07ea35641a0835122c9466e21d919aa33f06b48cec6871a49466e21c81ad1ab1463e3358a10847708ec7cd42178332463c06186c90f7e1d2c10b82c11a8e128c86f508d8f7e42328cccd4d036e333a8cbc6c5018546568158d48a327459c1358d1aa32341cc67081cd2049463e21b8d46a31b09dc13c8d0aa31700f40f65165a2ca354a8c4c5852131460e2c29164a2f3172c5ac4ca38352328a812d0250409328e65181ad19b2036c34390cd199d328e6519179035a1a1c8c0cd41066e34c28bcd17919460b1409c862b0c3e0c64174918100c203ac34381ad011609d433591831a4a0bec4f451838332037406d80cf0cd608c4116803304660fd480d84351ab946060d3917f8d0e45ea651c1a72302339c8bc813901b606b48bf9183194634ca8c3c5cb1a35328e0d38ce70116066406480db019e018433581bb066e457c07582690876406c119822d1a36328c11a8ca5218633e28c2c133093d1eee3eb87bb0c39460e7eb810b0332018413b82030e161e1c37081490946351a8c0c13901b643328bfd0cd1a9945f60e682fb046608728bdc1ad19e145e60d68d1501b604e486691778d0e342a8b4c06122d145d62f78b20a2e70bec1905171a1ca1c7a7ebc0db019e19ac0e381cd1fad45be29a8d4aa2db018403d516b894214b42905169807a01ca8b3c27104ce34a282cc5cb1ab933ee06e80cf00c201bc67f83f519fa0d041a884a319f60e8a10bc0dd01b603540678d4907ea351c01983410946416410b500d81b60354806516587620e928b1c57b042140ce030908b0f0e1c2c1018013000a40ca845c0610d6e1b848455079a0f2081a8b0c7ad0e71457e69482c519914576335827f2209456e08682b8a2b31b3410e91578f0e1c5a821c66b19ee345c04a9042a28f07648a3515580d606dc258814ea2a3067404591508ea31cf43a85153812219ac124822ca2a30c840b4873b0f0e1bca85bd0b70185453e36380c28eb70bec061875b02d145363698126a297345c17d8d28a293025489151478cd60254123822ea28b0184072809d00ea450e87286bea283042c0a0513f85f6087289ec4eb08f61434270513b80da444289cc08d04391fa631a87e8a26f19dc335826304c209ec11851238cd6448a396c7d70e5944d63d68714a26701a4898c04f201544be17582e2a25b087c04e912b8e2e1e1c3615129812203d412990c2a24f0ccc671512583d60af2891c1df050208c2890c71700321e1c34f511f8d0e336288dc27d041d198633091178ce61f0c3eb87d4a033030c80c80748cc718d433146a98d521dca888c27d2019400623985308fd318f4330477f8fae1dfa0bcd11102f2339c1978ce482f3444452b881f0cd6069c0bc81c114c2144427585310a221e2c3c887d70f261dfc3f490011f1d444688b81390cd62844315861f06320c744fd911105c51f163e387c4a22f446c88b511d8d9a030a88dc66b14224444197911999ce40746675111863a444288bcccd222b407467251138ef61e4c3f446638cc611e427687c3091a1db63eb876ca2230bac4fd4fd78462346a387c70f1fae0a22887c60716dd44360e690bfa17e4082885c68719e1442632285150d11441e21a8d48a207024c3359102a20b06c41955103845e08b401780db0e5144062cd8f98a03b06bc80e50ff812619ac01c803b194a32dc087818b02f543f614d831d060143ee07990168da71b4c3e886b0a1f3278c87bc5ef13c9421e67085cb19d914962928c788a3f059c28f8cf0a0cb018c6928d1f210e068c83250f58cd606d4167832aa16b03c485a5039821e40e282dc01d20151c2682d80650d961c2406185fd04111a76061869d0e21434e3e7870e99eb33d48698c9e8107014404146998a6a149a348c06504da030c36486990e0e1b14348871b21e5415604a82830cd608b41199054a1e74264878c5f1051d43be0e68585041143b63df8706a1d7331c6598c7f21d3055c0a050e781d6039c6394cf5848608e467a50e58f7e1aca867c065219d438e2e58d10a1c303c403e50df80c6030c83d8148a1bb1284251852b1a29436e07780c28e571f8c39550d981d6039c838902b18e5435e06e832aa1ab025c1f88ca70816355a841c71121060a2a869c235193543460278fd2a19f00ec03950cd8cd618ac30f81ab065e0b9419550cb9a2216146aa5085a10a0282864c7d10d79431e66e858519d53e6e30e86731f361ee2862c6c50e1e030c0b382228fc31a243398f9b0fc1430e02b80b0a183023403281cd213242fe10f90bd8e0a42ee3e88710a0f341e438350b980ca426285bc6c50f9e)) (q (ReplayFast.packedGroup 6 0x1efc383874b0d8a1f3c3b191c1017a346485690f58b0234de6a3832d1a6d42b68328d56938f271c6854d19812e3462832c273017a01843358d131a9607342c2832b0582082268cc43d0206469c1fa458180c20ed404b851b0a220e8c22c834107ee0fca22ec68708ba45248ed8d1a88bb1a1c8e080970876067c045858108ba037c132828304f60fd46a38d0b1a520d442c280eb2386351222ec581238246cc22e918d04da09dc68389c7865a342222ec0970cd608c401983f307ee0fd421e822d0466187c31385950876067c045806101861b143e786bb0ec6475c8e980af0a2233ec4e3845d1a2616146ab4cfb8bde17c485981651389160634391c10876067c04580611a0a346c13b8581236642b468c45819a0a09dc68f91c1012e037c1f883f507ee0d041a88cfb0b01346636e80bd0cd60cac1609065198e43d468c51d9a38e40ac69751b3812e02f433580e301d6039407691b304620094070843d1a5e454c65551d7807202828e9ccab193a329c1da91cf8b0a08ea8e0c4db0876067c04591cf23a634843438d49050a09fc8e091d8a3ab12840a951d3a39e136c8eb51c181d647028e7c4db23a63484139843b033e022c03091cf018603ac696833323a9473e26d91d31a4209cc05e866b0d921efc38386871a920cac16091cf1a22476e19983d0a3a7136c21d819f0116474c07580e51a5a454c65451d99a221a4469651d7850647563438d48a3a701843358095224608c468881c704ee47468659024a39f018481051cda1ca1c4a681c42900c20d1c68151cb80c2340e1da83a4994701843359123046234540ec82751946340a8e4c061086e42b468e51c781d603946504d1d80c21d2c38383a5076242646864581833e022c03091b31a3e34740728039086e471a1a6c0eb086e16041a651c7876204e609c80c2a38b1d8c22d51c3876208ea8e0c3331a5946fe1d184a1029d458e03081c7002e07341d291631a21426e84d8d4ca34f009c0705195846a43e28bcc3331a6140fe07980e099f7022c07683b5207d328e061803d02731b248728076817b069c09c80e501da02f464c8cef2056469a05ec13901da039406e866b035606b405e90d5232a328c67d8d4d1aba0bec8bc4cfb9946465409c80e501da037405e90d5035619ac8df8b590d0e33ea8dfc1ab017a328c17d8d469947328c0d681ab229246a28cac13901ca03b406e80bd21aa06b40d58d47233202f40d684db1ab1448629e8470817b06b40d581a9027203b40728ca3229219ac05e91a9232a0bec5ac85cb224246628cac6290c3e12d46a68ccf1a963294251902b19f6302a05ec1ad035604e407680e501d64594890919909b602f469851218d0e325e656902b1abd02f665191490272039407681ad236606ac8b282fb0352325c08580bd034e41cc1a384db195a172c8908d03037644a28b2cd4d1a96329426d9194992f459464b902b19ad46ce6928c9f1a46136c8158d20a243018401e81cb2242088a8d7c2fb02d946ae1968d18a0b31a1c82c51a9a33a346a8d0c6cf018504e609c81ab035a467e8888d46a3331a1c6ae517b89e20bec2e584db09ba0f7c110822307c631c434283152351459666c84db19a944463438d58a0eb09e483a4139834e328c8a490730332018421c813919c246fc13980c299f7172c6a442178bde2d6a09cc139042e328c8a4861f0c5206ac0d690a71a3633ec66784b5094635242e584db181541d61398d1a8273085c21c81a719464524839819900c204e40da91991a3609cc06186c70fa21d5c67d90751a9133ee0d38ca3229241cc21c819900c2085c68d82730186037406d80d5019e330e1fa91a106a2351210bc439042e069c651914920e6066406a8061063209e406186c70fa21bb438891bf035206b488f8cfb22ca05a48ce80130212042c10e8caf0466444487d8cc3047a325a8b2cca322920bec8cf511fa0e645940b6810b223d459617d919c99f705fc0d38ca3229241cc21c819900c209e406191bf035a06a48b286c90f7e1d2c36387d10e221bb410b8165233a45ec8d791ab236608cc10e8cfb0396330a8d9c0dd0192033c33c8677016202dc010805907ea106a8d7d12923571a1c8d54cfb834e328c8a49073043a08840e58d030b9633ea8bdc1bd01aa036c65181a7229241cc21c819904f206a40d691b30c52187c25a916522f60eac1da8d510936132a8bdc1a71946452483984390332018413c80c30d961eb439c86c90f7e1d2c06d80d5235e15ec1d3851b22f54446315861f22220ad417151bf8872328c0d380dd01b6035406791a707ea46841a88ce8a37b126c26951bb87ee0fc28dcc3b502ae01d28d6c157028545966519149233e45948d381a71946452483984390332018413c80c30d8e1f4438882fb235a087411991b8a35b45948d382fb034e328c8a4907308720664030827901861b2c3d6873901b603540e38279235a083a8dcc217236f03248dac0db052d46ce03080c30d961eb439c86c90f7e1d2c1d88343074a46c62bd91af842a46b61608320a357336465f8cad021606040b451a983aa074c2f18f9aa34f328c8a481a7234b421c0bc43e78b960f9a8d1c2f51f35459621c81a719464524839819901ba036c06a80cf00c20f5c1f883f5080e459468e82792342030a8b2c0330d0e45928d0c6c90f7e1d2c1a0803300c2) (ReplayFast.packedGroup 6 0x31bc632852b0a4e12847ce8c6707453e761da8c698a6a356a633c7110dda022c00a8017069205a4111821d09e20c542e08f9c98cb1174138808b033a018406186c70fa21bb4388875703a631bc634806d0d921efc3a586c50f9e1d8c17d81cf0a16037c21f8d5b076a458c111821d04660f7c6968d53046e181c1d2845b06923e7a1efc0cd01be0a5a0eac52d08bd074e17d8271033a022c33584dd09ae0f7c2e583e30446214c11083f70bc6004c0e581d503a608cc342816902fe0c5404d8f9b18ca319c02b80b898d31174138808b033a018406186c70fa21d5c38886ed05f6189c30f866b0b2a31a4686d0cb16db42cc5b64c698c3e189c2ca82fb04e20674045866b09ba135c1ef85cb07c6088c5b582210bc6004c0e681d503a6160c0b48c6920191bf603083b5074645ac22c445d833a073c045866b0dfa025c22083f107ea0fdc019835108ba3434118822f04f608cc21c8d2b1a9e10bc01f90d5210a4602686cd1f08563ea4691445d817a110429584a1012e0fd41a88341004e00cc18c80610cd611748918231231a09ec06186c90f7e1d2c68691831a1d343603083a307520ec42c28d0c88bb110404b83f50682018468f845d0e961efc8c5c6c904f2030a37ecfb504f206740e7808b00c2030c36286c90f9e1efc3b1874b0dfa45246908d1f22f745241a3917b08bb02f4030852b0a4e12841d183b508b945ee1a3914900c210fc69183b522a7340c1d184a10a4214b42f8845e8dfb09e40ce81cf22a6058c8bd81cf033a022c687827900c2030c37e80d72307025436487bf0e0e1b143e7871b04f202f4030866b1a564604119822f005e071c10182c1058a0534668518184f20a2c3038cfd9f52355a37ec0950cd608b41188233038e076436287cf0dfa462c67e517b812a09e4045819d00c2030c36487bf0e0e1d2c05e866b22f234448658205040e071c00b82c1058a08c41d48cd501ae47528bcc08b00c2030c36487bf0e9602f41a383d91936037c295852709420e8c1da91658a6a344a64dc0950d8a1f3c37e866b045a08c411981c703b2462c67943d9868e025403080c30d921efc3a580bd0cd616141d484a10a56037c11881c72049058e04a808b00c2030c335827b228e119c11682310466071c0b18d550d8e1f4434986c50f9e1aec045806119fa329c01e83d882c7022c03080c30d8e1f4434986c50f9e1aec64d803d192e344464e834702c5325e0308c9699371b1c3e886930d8a1f3c35d808b00c233fc64d83470072058e0b1809ca2a709e4045819d00c2030c36487bf0e9634846828d1f017a01841a385850752340c2508d2321eb10fc295509b858a40ca6a0c26b04ea341a22ec5351a45074608582c521bd073e22e81cf03a2214484d4c978b0a4092428cc970116067417d8850992f03940768c9690a309cc6a08d590872025c03080c30d8a1f3c35d88511a6208ec6a98d5f205610f48328cac9aa719ac30385f716dd21466a08d59087209cc03080c30d8a1f3c36487bf0e961c1c428806d0d8e1f443888763017a09f468c8d5f1aa6472c2bd8211038e17dc1114d5384e6025c1a0801707e6088c1fb85ef08b521461398d59087202f403086270c3e19ac68a8595039a16141048851074e0b0416284a102a633620e8c45d039e356421c8097011634948918d1504ee161487a81d11a9a06746a950f588ba34940e780eb236609ec6984d539a8208ec6ac4d419ab20ec41da8d5307da357a0e7c45d039e03ac8c04c718be22dba300cd150c4e187c3358d590b2a147e2c28b6a88cf09ec8a941cf88ba357421a81cf1a9a074469285cb08ce34546a083d088cf11740e88d250116057c3358d411a621a4428f8a1083a302f4030866b012a448c141902d1a2a08c4195823304ee071c16082030e061f3c38d828922f1073e22e8435011601840ce827901861b1c3e886ed0e221d5c0e791491a4a172c17d917b0446004c0b441cf88ba10d4045819d00c209e406186c70fa21c4468a81cf1a4a172c17d81cd0445073e22e8d15086a022c0ce806104f2030c26b84dd18e2119c69890f50c02356421a808b033a09e406186c90f7e1c1c3a586270c3e0d1c2c28595204a0ea410390b3039e074432691a2a1eb09e406190ad8d8a1f3c2c0c71b051d119e04a86c70fa21a4c36287cf0d76117404580610cd609ec8a9822d046232b411981c700720f668eb809d07b2058e0b1801888bb119c343845d01ca03b48ed916488bb11748e084670d0e09cc04b843b033e022c03080c30d8a1b243e787bf0d761d8c3a590f507a234a46a385811a9642b48b250658472419287ac43b0116067c22e91c108ce1a1c139806101861b243df874b0d8a1f3c3b180bd04fa346487a8d3d9a960cb469e50ad847210f4832d1bb23ad119e8e084670d0e419407580e501da459413f91d8a0cb470422e84670d0e025c06f83f506a20d04132843b033e022c03080c30d921efc3a5906504fe469c8e485851a3941960308d471a16460c6a24467a3821a1c23380eb01ca03b48b2833323b1119e22e868704e6470421d819f0116018406186c50d921f3c3df8763215a119c8d34d1d865e3422233c7070e9609cc04b80bd0a22160483283ed087a0fc41fa80270682038468e84670bee17c462551a79a1e1a4469550ad8876022c0cf845d0d0e09cc03080c30d92))) (q (q (ReplayFast.packedGroup 6 0xfdc1fc83fd1a9e329c23380591a3e45f405a41cf80c234e2013c16301160184313861f08560ed40e7918d0b2a009c6a68d0b033e16140618c3b0d8a1b242f787cf0f7e1d8c3a5845f0a2a271a013c1cf231a0ed421581630116057c05e8061033a030c36386c90fa21efc376874b138e128407f8ca3012e0fd4013803101c209ec0a7911e99471b243df874b0d8e1f443ab842b02c6022c65191cb219616141f08cfd87ce0ff464ecd0508ce3272651c3472331271e1d183a706820d1c8a990ca839f0ed4215816301160184313861f039e3534685819f231a16542c280c318761b1436485ef0f9e1efc3b1874b08be14541d343eb994a119c68d41cf876a10ac222808b017a01840ce918d0886030c1f584a1039e022c0ce806101861b1c3e886ed01be034c0b1815f0cd6447c65182310946071c64b8cc487d71b243df874b0d8e1f4437686c50f9e1d8c0ce80cd01a60ed42158163011602f403083a3068200541f9816b07ee05fc22c81d38a5a07120e7c0d90c56187c0a9833705c1058e0e781d302c603ac07686cf066631a20b1c16307d633f40e7416382c642cc1e889c6a1670ccc4e3416387d6073c05e8163138e42cc84ec6270c3e427469550b38a5618ac30f866b04fe0cac19684b105c942a6061907b0285271e1f581d31a8d0fae0e780bd02c6149c0e989c707d642a41e8916ea1530fac4e38163039e022c0308439224642143a587bf0d92030c0b38fa90c3e189c2ca8d130b0a2db26a9c0c30d8a1b243e787bf0d5e1d2c1d18d39800e01da367cfa91a950fae4e381cf017a058c293852d0a5612840e9808b00c210ac1da83eb22920f4468d8d2904e6181c22f87670ed21efc39e874b0d9e0e9c06181671aa50fae1da842b138e073c05e81630a4e14b429584a1011601848428d3902ce030c0ea83ea9a73187c3138595215242ca4e3c1cf03a634f44e380bd039e058c2938c6f03a634e40308163039e02f429584a10a4e14b41da842b011619ac1a383a30e8e1d2c3e787bf0ec61b2422f845907b617d40618167097a2cd27d5c57b1f55271e0e981cf138e34f67d48d3ca24710e405e852b0942149c030912306820d1c8a990cb1f3a0e9a8a9c09707e9448e21c80bd0a5612842938061075216148b249c783a6448c0308163039e02f429584a10a4e14b40e983b522a60fac21c861f0c4e165404589c7216710e48598fab874e3eac22f43eb88721b1436487cf0f7e1d8c3a5845907460e9c1fb834107d6432a8a9c3b503a6058c21c861f0c4e16540e780bd0a4e14b429584a1011601841a383a30e8e1d2c3e787bf0ec61b2422f8583138f059c0618277138d160e2f88b6c82c7074c0e786270c3e058c6a3900d0b0634ac1e8909d8c0e165469bca710bee29d22c1c1d31a6e058e0e981cf087e189c30f81631a96160c1e88d130b2a161453785ef14e1160e0e981cf087e34f40b1c1d3039e1104213850b0116018433583b502c609cc8a9909d07a235246368d2909ae172c3038b6f02ce0bdc06186c50d921f3c3df87630e96116c68183fb0b061f8284ec1cf087e454c0b18273076a1104213808b02be0184313861f0cd6165484e85cb03aa030c0b38c7198e22db284ec0bd00c234b4865909c83ab1b243df874b0d8a1f3c3b183b500c20d1c68183a30b0a128468385210c0e07528a9c1d3039e110469c915302c609cc06680df011619ac2e5916318e22daa8b1c57b1a061d2414b87d104661c441105153839e11040e98d39084e022c0e7816304e601840b380c30d921efc3a586c50f9e1d8c1da834722a534e66a4832d1a71448e2c289c682c7074c0b1912322920f4468d5123839e10fc0b183b50882109c06f80d302be189c30f866b0b2a2cf4116823320da059c5b690a98b0a354c6834b6d8cd62db2836d085011601848bc906d1a59421613682771a0d2cf6030806f1a2e34142c290a882c7074c0b191492245058e0e981cf088210fc313861f0b2a058c6868b3d22c6074c1998ca4967b19e433b809907fa108459e4d0d8cd6343259ec66b167e17dc59e416383a6073c213808b02ce0594842876502c6458e2339123a356346a0b1c1cf0882109c64f8163193942160e78441084e3484688816384ee058a3b2c039068e0ff404f86bf0d7a1efc3e8874b0eca1bf256ec5cb15b9403621f8d5683a7073c05e81d3203d3e7e036827d01c1074e0e7844103a531a67d48d2e98cb3ea422eccab08ce348a0e9c1d301da039407581cf087e356c6978cab08ce348c17d85cb231d074e0e9845d039e10bc67e445d8872074e0e780bd03a61104293852d0a56128404b83f506a20d041f883f708ba09c40ce808b00c2030c36286c90f9e1efc35d87630e9631946a7803f18d2343c6378d2b1aa2435411c80a09aa30eec22c4c6f812e0fd41a8802707e219dc13e8d1901c203d47d84c6983a6025c0e7844107ea0d4405e852707e20fdc1a0852b09421174138808b033a018406186c50f9e1d8c36487bf0e963194633c1d109623342632c0610dfa0e8c1d885351aa1074e0e781d318ca35540e781d318ca10a467e4c65817a109c2938431085631a20e9c45d04e20674045806101861b1c3e886ed0e221d5c63281d31aa907460ce808b03a1319622e82710116067403080c30d921efc3a586c70fa21d5c38886ed05f6073c28580bd03a6) (ReplayFast.packedGroup 6 0x17262e081630b911bf6030901a8b93189c30f859505f917060138d2b02c3009c0b186270c3e05841e8859505fa2cf46838585069317bc61d4161804e05841da8163017a01841a491491a3a17048bc852b0a4e181c17e84a10a5a3eaa2e0c349229241d40b180271a3a05841da808b00c2030c36286c70f9e1f443b187570b82346c30383e7111e116c8dd8d488b830d248a490750116018406186c70fa21bb436287cf0ec61abc0b180271a3a05841da80bd0b820bec80645c18c0e117c343852d0a4e34921a4c02702c2058c04580610c4e187c8c685950692030c0ce82fd1a510d2630f86270b2a02f436487bf0e961bf4250852b05ee0bf63038b3c85ef0d3c6944161804e058c0b0914907a2347417b819d22f2346c22086071a92172c61f42f782c6009c0b0914907a2347483a83b50116018406186c50d8e1b243e787d10f7e1abc3b186ed0e96343480682fb05fa0bdc6368607187e117c22d85c90b8217dc27a91cb074e19141a48f9aa01b058c045806102da000c03b4d1d8cd6452c10b4d0d9a36345c3038c3f0d0e17dc6928d03088234820eacd31094633220b0c3b5004e058c313861f0b2a42140ea819d167a181c0b08d28967b30fc2fb8c3c82c3018468381610b0a1a820eac027210a037c04580bd00c219ac0618b3d0d921efc38381d506560b048778d1c83ab009c8428b3d01160184061861f0c4e16541da9043201a3454685844105f607546865043804e42148bb900d8116473a661c6871a512cf601380df01a619ac0af8445076a2cf41168231046600cc045806101861b143e78763198640348368442a01b0ed41f983f71a7b181c22d4b3d8c3e189c2ca8b3c9987341c82181c9192d1ce606f80d30cd608c411681c70466413a0b0c0bd01be19ac19582c101a642446834027817a009c0b08739198610ec8b58d5899871ce4213827d086210dc6378d191f6931be6af8d5b18de149a39cc427085610a488f852718de35520b0c1610e7206741998d3d22f11ce6199873902c2009c13e806d02c602f44278cc30d0e468a661cd4b020634648b180e0909f40348cf473986661ce23b2c0c3138e1b1a39cc161004e09f48a48163011602f4030876520ea030c36387d10eae1ce4343917d10a2149c637917b07ce3e723b2c161004e452404580610eca41d4061884f1a9610fc6a6484f8d8e1f443ab8161004e45240b1808b2302214421f844107ce356a3b2c161004e09f48a48163011602f4030907501861b1c3e887570d0e1ce668d8d4b1a320f9c6a44161804e09f40368163011602f433587391986067419980ff22f203840488097109e351c6528d4902c21d92661c3330e72009c66191832346351a8b1d1631a91468e8a48163017a19ac6ac852718de347c17d8b59231f172c6aa518399861a1c6a34cc38e72009c8a48163011602f403083b5198641d406186c70fa21d5c8be8d1b1a9a0f9c2938c6f1a9145f636487bf0e961b1c3e887570dda009c8a48163011602f403088510a56149c2508c6f074645ec00a91ae90a3058c0458d2510a20f9c6ae4cc38e72009c13e914900da058c045806120ea030c36387d10eae1a1c68d83e71a92025c661473986661ce21f3c34707cd42ce617851518151ce639c8d47004e452439c81630cd6347c699c2fb042f085c5ac4739804e058c04580bd00c20ed439c819d033645e466784411a920d1c85987590f7e1d2c6994739804e452483a816301160184061917d0d8e1f443ab87391a9a11046a4834721651ce6013914920ea022c03080c30d961eb439c86c90f7e1d2c36387d10dda45f413e806d02c6460417d816d002a46c48e55181a2923494220917b8d921efc3a586c50f9e1d8c8a4917b1a4145f61da802702c6022c05e806101861b243df874b0d0e4604699d17d1a654606285861f0c5212d466784a3181617dc1d3517d84fa01b4168911b042a00bc2bd815509420e9a8bcc19d033e3532013c333004d41e683c80c2a2cb09bc8105163812a461c4444cfd8c4e187c8b14027804e342c0b186270c3e458c6a34027804e33f48b2916f887245ae21380bd22d5459621c911099fb33f40139165033a022c03080bd231a030c36487bf0e96448c8b5c5270a6a355a8b2c1630c4e187c21f900d1a26458e2ca874699fb34e4653c1630c4e187c2ca91110e8f161461d85ef1879073e3438d5e804f10bc0e78d0b004e058c05e8ca70a56149c250852d1a8e189c30f83b50dfa16142ca874718761f3c2f7876308bd329e0b1808b0882351c6a48585068e340c8598ca38e92271e3e88756839f10bc01381cf231a271a633c09504f603824e3c0bd0a561284045819d00c2030c36487bf0e961bf46338d0e87e3025c1f846fd80c20ed44e341cf833a009c0b1808b00c211048c680c30d8a1b1c36487cf0fa21efc3b187570e96073c6878d11068e33f437e41cf8116067403080c30d8e1f443ab87110d8a1f3c35d844101be034c0b1866b039e0ed46aa8ca307ca0f842e58007194d073e045819d00c2030c36387d10eae1c4436287cf0d5e11040b191631aaa328c0e783e0a2c7022c0ce91cea23f10b46ac4d4f80c2030c36287cf0d5e01dc0029024804f009c6a78d46a1670f9c1f08d1b07fa119c6524d4f804e444269cc6871a29329e68f8467045a329c11980a0994709d406680d30116)) (q (ReplayFast.packedGroup 6 0x5f40828caf1f6a0f640ea91030dfb08cc37e487f8c52187c25a86270b2a023c66a8d5d2196128c43f41d59a5a457c66481d5011e437a1ecc31f01264074657866b017a05f40178105021e01bc7da8061192e467404681cd23a101be33580df046201ba18fc61f0c4e16547da802707ce33b466e858507b20c7c5b643d9811e009c67180eb07b2442a65cccd1197a32e265fcd1119aa32ec65ec2c502ae40ca658c027017a407c10b4caf817a41448e34c97868e10c40478d410cd6024c05e817d021e041480e806101861b1436386c90f9e1f443df86af0d261b743838729192e32766628cb121ba46b264bc66b012602f40be810f020a407403081cd003200ec65782c520411ca63358093017a05f4087901d1966331c3948d048e8f459c8c98d168e731ce40308cb3198e348c01d91b88e53055c86740d9804e05e405e80610cd603646739119012605f487f8031021e32dc0ab8729011a09cc2e58d4907ea351c213843d08821ce46a58d4d076a068c80c472981b20bdc13d8d1a8dbf19ac04980bd02fa043c082901d004e05e4030808f086a172c6828cb3198e055c16281410dbe1eb436580c301ca17068288c9e81b3036405e901f01b2009c05e85c1012e0fd401887292215170606c802702f202f444785c104f641648ce45c18cd61d1a1f3c027234903661f385c101be03648a48c97203a19ac06980bd02fa00bc315861f1939325e0138179017a33bc68c90868b83009c1f38b5701be034c0bc80bd0cd61704675817d005e08c468f85cb1aaa34646ab4b5781be034c0138179017a19ac21f844119de356c0be85cb005e08c469145c187ce037c05e85c11a32073a2e0c027042e463406f80d302f202f433585c1203a05f40178105021e08c403780e5233a172c8288ca88b83109c06f80d3004e05e43358cdd19da421c0478467046232640e380e5192d0f9e21380d901a6009c05e80610cd603b45ab85c1042e0f9c8a48279194e40740be802f020a043c68f8cd1197202340ab80c322361b24160908c87cf009c5ab85c1042e46341f345c181be034c01381790882463c2e043e781da109c06f80d3017a01843358ca7203a05f40178105021e08c468f8d0f19a232e404682c502ae41ba037c427004e05e4030806f011a030c36487bf0dba172c6888cd518da32ea037c42701be034c030806f07ce3414663808f058a030c83d90ea994f009c6754b578c56187c5ab901d0e12036433580d3017a05f40178c9da23631a619b82e28e1319ac06f80d3017a05f40178231021e041480e802702f231a422087091937068466a8c6f8b96331a384c279004e05e43848c650b0a438a636c2c521d11c26076842701be034c03081631a220f9c66a8709197531a680e866b01be034c05e817d005e08c4087810501da1a1c013821704f201846928d1519b232fc384c08d039a0b140ab870898cb16146824b57804e05e45ab914918c92d5e0138279076a03b4213817919ba16145ab8c65a10e11048854b57804e018423390af1931223e013910a90a3128c8d6475784ea34123a3c09302fa008c07f80e08e73009c05e80e501da32ac8288cee8d47128c8d68cbc8b93410435742f7804e02f43358ce71a36024c17b45c1804e02f43358ceb05ee347a1f3c027017a19ac6768d2105ef424c0be42178342069466c901d19e1058e030808f0d46340a013c163004e03ac10b85c90666085e17b80bd02c6009c07580e501da085c1f38ca5205641dc6a4445d9a16189c30f85951a8e161461d43e78cd6058c69982f7804e03ac07683e718d20bda1f3c02701ca03b463283eb07ce45248ce43e7804e039464e80ed18ca329a10bc6270c3e19ac6978d4b08ba0bec3438b591abe172c2fb8d5b16ae1104637859482c308e45434027804e10ec0b084391f5235620b0c027087605848b78d5e804f009c10b83d102c6189c30f8a570bee165452a421d80c21ce210bc1630e8e087410b8d46843b1d1c0b0888f011601842e08027043a45248c980c30d8e1f443ab86c50f9e1aec0b188511a960f9c6a48097205610f48328ca490a31d1c0b1821785f6085a427c4a10a55085e33582168e8f08748a48d1f043a45240b08d231a36223c04580610b82009c8c980c30d8e1f443ab8fa90d0e214210ec161111e17040458061231a030c36286c70d921f3c3e887bf0e361bb438887070e8e31b46a3816302c2213c8c6888f011619ac17d8b5902da004c10e823921aa438c03090f298db1d1c6878161111e022c030918d01861b143e7871b0b82326c8788c6c99371d1c68f4c6d812a030c36287cf0e3619ac81281c7045e08cc144474782c2223c0458061231a030c36487bf0e0e1d1c63682fb2312342a636c61f0c4e16540b1866b16b217dc5ab47478c3e189c2ca918d02c2223c2e081630116018433587471a16346c04a8585187640940e385ef045e08cc835474782c2223c0458061231a030c36487bf0e961d1c6828c6d224634e2636c0df19351d1e30f86270b2a058c3a3488f833a1b3c8bc45c1804e058c2e085c99a560f4467e8d068b83009c69580271a520674045806104f2030c36487bf0e961b1c3e8875702c234bc05e85c12292330c7d388508b8334bc17b843f224505862178161004e17041e8909c8b8317040b085c91a8e45240b081630cd6347c30382fb16b5) (ReplayFast.packedGroup 6 0x1bc04a827b046200948a38467045a08cc045819d05ea03ec17b42f59f6a427c0138c8b05ea0f441f3c10307b310fc07042f981f60be21e8c0270d0e323a17cc02505ef007c03e42f5804e31f46468c7b18e609d402183fd01d2087685b80a080df189c30f866b00de46940ce8d491a16346c2e585951a8e11742c2816716d501be17a91a50c3e009c313866b0b2a01bc6428d491a16351c03480fb0b0a172c17b845c80df187c313859505ea4694315806f05d219ac17d821d1a22335486582c515b5087617a91a50c56187c03782e905f6087430f86270b2a0be419b8d0885f319ac1628cd118de147a10ec66b15b9073e17d862b0c3e0ba431484b5039e136c10e42f5a34a18ac30f806f05d2346c6908d05198e0b1463586270c3e19ac68f859518ca2b6c5848b1f05f20bd426e84d70d0a171c2df8f9a839f19ac56c8b4b066e238c06cc13f199901be03791a5039e01ac315861f01b10bde5b58165138a42c403e421d8b9618020e7c0270c4e187c3358c7d190a322c17d85cb0b2a147c64440d9866e0b8403fd05b029901be839802718fe348421a8d0500ca01ac037807f018646a47d480d91a4501fe0138c7f086a341403280fb00d61b243df874b1a3e0d1c63283a507520eac250807f003a053a043c053010d03660748c9f017b0134870406f80de09c41378d0a80df1d5c68d402780de0ccc01383d100dd009e03780bd0cd60bdc04b8027203a05f401883f501be4332013c2f7012e03640e780bb017e01bc01380bd0cd6337467183d919c20a0c1958231058200cc10e83f487b303640138cdd05ee33ac0e780c1017602fc037817900c2189c30f8595218e417c4f09099208e1a8481583b519dd0bde03780bd0cd60bdc049817d005e423c17b80bd01b201bc013817903aa414482390f907b2172c11c8ca887b319ac04980bd02fa041481e817f00de40e480e81cf017632cc3948cc70076055c8a6434f8f5a1b5a17bc0d9039e02ec05f806f004e02f4030866b19ba338c1f38095205a0a0c11882330656071c82b41cf80de0bdc1ec81ce85ef0d3c03741cf839e025c05e866b0b8205f401883f501be0bda2e0c0d900de009c03086270c3e33746758ce304d2165421c85852322206482a434f869e0ccc65741cf80de073c1ecc3d1066601ba0e7c06f0c56187c0e7834f203a32bc8ae832d05c90d3e075806f004e449a0e7c06f039e09941a7901d21990d3e037802719ba09a489341cf839e009c2fd8178839f073c03782f705060d3c046808f1a410d3e013817901b201bc0e782f70506075403080c30d8a1f3c35787290b961a4468842f7a03a433403741cf81b2009c6718ced19ba10d40138ced011e01bc82a83e681b301bc01380bd0c56187c335827f06560cb488a82e480df009c05e80610cd603640378ce71a524464049901d02fa32bc0178031020a043c0e78d4907ea0fcc6a380df084e10f422083f705ee08c483a8d4d011a068c35180c2839f009c0378179039e342c8a49186863f018406180610d921efc36e919b0281073e047802700de4464673866b012602f40be810f196e055c81e817f01b232bc87f90cf0d621f4435e81cf034635343679051194a0ff404f41cf81b201bc69480272232339c3358093017a05f40878cb702ae32bc86786af0f9e1b643628269011e041403080c30286109c21984a10a563532037c0d9004e01bc0e7806d22921d1c1ec8097004e02f4335831f19d605f401883f50882444218fc097017a018433586df063e05f46578031020a043c1fa83f3084e10f422083f7069e1a8c061808d01121702351c0610d8a1b243e787bf0ec61b7437e8cd70d46357a37ec3b51a790c7e01380bd00c2338c660907301d610e406186c90f7e1d2c18f915306820d4467483b107461284251852b19e11b7e01380bd00c24074671907301d610e406186c90f7e1d2c18f915300620d041a88ce9076246fa0e7c06f004e073c1ecc217088232c20e7c0d91a8201bc04b8027017a19ac0e78d2b19d6343c075901d02fa043c65c41cf81b201bc04b80bd0cd60f640be803107ea1c2421e8441039d0f666a0802700c2338c66e90c7087203ac18f915306a233a41d88d4f0d42003c102431f8882223a037c06f1aaa0c7c037802702f245242e58d1e863f01bc653901d063e0684668431f81b201bc8c68ca70cd6024c05e817d021e32bc80e8cbf231a03640378ca70dbe10d4881808f0cd6024c05e817d021e0414657901d00c2030c36487bf0dba0c7c04786fc863f01846648cb518da341a037c0d9004e05e4037914907ce40746578c9b07ce19ac04980bd02fa043c80e82791f6a018418f83d91a42335465d808d0076055c06186c50f9e1abc03a83b51f3a2d5c29343d9817a407c13c8061011e030c36287cf0d5e009c0bc901d0cd6024c05e817d021e10fc2e58738863f0f9c3358093017a05f40878105203a3ed4013817900c20c7c04780c30d921efc36e8c6f0b96018465988511a490c7e0308d2119aa32ec6ae808d02ae128c85441d59a5a172c68b406f81b2009c8c6831f00de085c658870916ad01be06c918d063e19ac04980bd02fa043c082802f203a32bc037901f231a036418f8093203a32bc33580bd02fa00bc082810f00de3ed4030887f01861b243df86dd193a03648c6831f203a21fc3358093017a)))) (q (q (q (ReplayFast.packedGroup 6 0x74428f82c51c9e399c6bd8e5f0116067407582fb039a088c38987110e2e1efc3e887870e021b1c37980c3084e19f428e86911d0d1476075851c8cfb022c0b68003021238a415a8e53046a07b20e8c27500ca07446bf8e9b1d2e393c075808d039a068481090330e0e055c3df8e2d0e2643ec119821e83a309d4032808b0d9e3bdc72f8d9501d6074458545fb8a7e1a02224c1ad0a6e0712146c6bd0cfa1a8c2fd8ed11d96363c7488dfd04d6023417d806101d6067411c82210e221c5c3e887870d8e1c7436180c323ae1b24778826b051a11247d48eee8d9303ac030826b0a3b147406145fb858a17ec72746a38d7a1a8c35e867d011606743648ed11d9637f413582fb0472088436bc7110fa21cd48b946c9833a022c03282750d92367477b8e671c0e0bec0e6810b01ca00e411187130e221efc3e886970e0e1b1c00c820901860e8479546c984ea019404586c90d9f0bec0e686cb84461c4c3df870720411b2672f8d9501d60742342c1c9048607b20e8c275033a022c0e886851e2d074613a851d0a36074235ecee31e463a8c7838db51cee3854032826901160734075819b021600e411c821f0e261c443df87d10d2e1acc363801900ee030c1cbc3971eb91a8e7488e9b1be23a5c0328275011208e4886467d8cfa2c2a34ec60104451a1634286918a6e06b4293468580ca109c83c85851e2119f633e8e91058a393a33ec08b033a17ec7688ecb1cb237f413582fb021608e40b682210c0344d437845fb833a022c0328275058a399c6bd8e5f1bd603ac17d81cd007208e411187130e221c5c3df87d10f0e1acc363871d0d8601dc061828b01420eac213844b07ee3a142e0c10108d916fe3c3873a8b0719f419f45258e0e1efc39b451f9db213761628e6e89af068481943d18a2a2ab210ec2e9004a087480a83d085fb0bf426b816519f6272226bc66b18e10f4607d862b21020ae217ecb3d0be230ea17cc73d0eb90ba603e821d865a00920bec7cf0dd502f604480e70486010c04e4025817a009404980270cd6069c0be8023003a402c6458c85011e069c81e818502fe414480e8027190231dc8738c7318ea09ac03181a10082087404e86bd0fa21b1c17c80c3191a10cc7d48c8e843b009c1198239220631fa05ec025034e40f40c2862b066e0ae203ec0271905009601280bd19da33ac033843105fa338c6738ce5004e31e407c914919c209c4839806d00de01f466d801d006e0134029823507a232646748cc101ce0ffc0d0821c817b0ba401280bd1a52009c64280f92292346c6a4806d0cf219dc037807d19f20974027804d2162014c11a8cb7194a135c6a240bd804e321407c914900da19dc05e42e985d203e4012806d0c5601bc03e804f05790f4603681a905a20532174c2fd004a45240138c8119160f447d482e889af108c0c083ff12950bf6012914900da19dc07f82f7017b0bf405e83dd81fe09f414b42fd80da014480542f7804e0cdc64141d583ae07fa0e7c69d044502f68138260804b00948d28027039e31e2012c025011602f46a48d0b1a52441c0ea86cf01de181c17b8d0b0c4e187c2ca8d4705fa16140b38b6c85ef009c642806f19f209a4032906b046a073c68d41d59a9a136c0138c8500de073c6948cf90cee346c12e823513b505860348051010102f60458025033a35040b08fa9017a34446968d5b00ca10bc077860701861b143e7871b051e34b205ec02502c23ea46a0819d011610d40ea83dd09ae01a405e806f01f201a404a86770cd60bda26bc02718fa41c4646806508cf030c30390ac83ab350433b8fa90cd60754174806f04ba119c6828cf31a260bec11a8607151d119e7d482e900de01a421a819d011602f40328cf5211232ac26b8d0085d3009c3358c7f191a0bec2e5910e83ab189c30f866b03aa452c5b785950b05073e07c8069012a19ac037846700f905860128d41033a022c0138161191634446968d5d00d201bc032843b19fe135c05e8ca882c300940b082e9012a19dc33581cf01ae032c1e8806f05ef098c17b822e89af090c073901a87bb0254013866b190203e403783dd08cf007c0269137045d0f760138fbb190105860b082e985ea0f420b0c02505d205848d442e9804e320468b846705d1073e04a86770cd64114116416185f600946a0819d011619dc335825f02c2073c11c80e7150e20b454684db07ba345406181cd22b10586013866b0a4a0584639446785f63ea401386770cd6320469884db00de097467b8a87047a328422ec04d1f890fd629e81c487d71b2c06142f98852436a174c2e905eb013403490e085d319e433b866b04be108417482fb039e0bd46978d5f0472136c54341cf8cee097c3358ca1195a136c0e78a8685eb19ac1fe8a83167608e426d8d3085d319dc12f8d17193e349469184db07fa2a6c0e7ccf500df01447de4025804a01bc8bf8ce681ab01447ed406f8116009484f8fb500de35246858d471fae0d1c2c281a9199e042c06a85cb1a360fac8a38cf90086006434987d10e92425485340d588ba136c0d68d4c80df187c01286270b2a18ac1748025035a01bc01280c901b60354067866b039e0f448d482f704610ba668890cb05ea0ba466a82c522ea2c7a17ac1b7233101be0d48025804a009c0378c78804b00940138c8500df01bc04a866b04f60be411840258cd6) (ReplayFast.packedGroup 6 0x1efc36a475d8f9e465a3aac7cf0f511cfe3e787548e631cfc39846fb8e7e1bea374c73f0dd11d5e3c987908e971e4c3bd47478f261dca37cc7930df11d163da87a68e871ed43b0473d8f6a1e7230ec7e30c391cee3f187a08e731cf43d847378e7a1da2399c73d0e890c5e3c383168e531e1c3d746938fa21a4a38bc7d10e851bfe3e886fe8ce71f7c33947118fba19ca387c7d50ce51c2e3e986728e131f6c339469b8fb219ca30ec7b90c390c5e399831680331a6c00c46978d2e0062349c69300311c1e17d819d04e20c82381c06522c91bf6085806320a51bc6036911a8ddf02547f443f3812a3faa05cc091017102d604880b4841f01b410743ef812e0fba185c09707e5084e0368212842301b4108421580da0852118c095046108a604a822884570254115422d812a08b2117c095045d0556335830a829b01ac0a6415380d6054a042c06b02a901a603480848167024405940b1812202c205bc091016d05460358150829f01ac0a7408180d20202186c66b06190c2633583088ddb024c7c34177812605da0bac09302e905ee049817a842f067410b46eb80a63ee2367c027191d1b2e0138c8c8d93009c64446c7804e321a362c02719011b0e0138c7e8d3b009c63e43a1804e31ea1cdc02718e90e660138c72869b009c63c4123804e321203fc027192101ee03d807f1dc63c1c0e68ea301163c8c13486df1c7e048c70a80e7047201040c0912c82471b7c71f8ea3073636d479181a91e0e01ac0a98123033e12c47b04123807603ac08481cd011609a403284b11eba0e647b040c38bca1a0203fc07b00fe1b240618e9b1da23bdc703808b033a09d417d81cd04461c5c3c386f30d39030e0918e971d9636540758065033a022c36f8e35035209ac035814d02a600bc00e8119022e0e840e48eb3096612c478886331e2e0d3421b8f190186159c36281ff0f9e08cc359c71b05111806075803b02121b3a1d0c0eb00ca0674045803b021209ac2588f111e2e0e6621b80c3204a1b1436387cf0fa21abc349807707320062091c6df04d602341d08e2d1d2235fc6f8803b039a03ac11c821f0e261c5c3df87870d661b0c36c809d02461b2a1d0c6df035209ac035819d05f618040a6826b011a0bec0e682230e221f4436387130f7e1c1c34b8065033a04141cf86eb01d6030c84c86ed030200ec00c83a11c391bb66f0803900320e8472146eb9ae606046b64601811a37f4718823902120604110860102d11b7e0d486dd80d640da364c07b0d923a6c7688ef704ea073403581a9029a0074082828c8d9301fc03d86c91d2e365476581a900d605340868e35007600740a980f300ca0674045826b01d602442588f111e2e10dc061901b0d8a08cc3e780b50d5e01dc1da83b11e2a104478546cfa29a433a364c07f00f61b3c36446d981d6433a367c1cd035209ac035814d005e0074082810d051a38b43678e9c8daf06942588eaa8d9f06a435e81931afe00ec07581cd01e6023413580910d96087c1198235016a3a2c366c33b0d0217940ff46cb839a019404687130f7e1a5c3598707003201dc84c83991d4d0a360798091073e05fc14646c980fe01ec6c78e91035201ac0a6810d1c6200ec082801d05f60674075806101e6023413586bd02fe05a437786ed0f7e1f4435986c70e3a01dc061828f0756109c22591211ddd1af60798091051b02cc058828d03891a8e3468f928d3b1a7434fc06b0352053234ec08b020a04340b481811c6d01fe03f807a8a3b08e411a8df2873f02340ce82fb0d3a05a21cdc04d00d6438203fc06b035201fa146c68d1f2901ee03d828d1dc63c8c7518f071cee0734085819b011609a403282f51c2a039c11c821f0e221f4436380c3073601bc75f439b84d2022c0e68239043e1c4c3df869700ca010c860839b00310a361468e9b1da23bdc733808b033a0bec13a81cd058a1b5c111428d84d60bd4146851d1d2e397c700808b033a042c162839f0d1f01bc759439f81ce01940e4804304061c2c3c386cd0d3e1b84061801902920e7c788451d84d602340e6851d1c9e37ac17d82230e261efc3808239039a01bc729804303d9147616281cd011a0194135851d1be208e485f451d858a0734046806504d60bec365428d84d601a47658e911cb237f4046819d05f6042c11c82210e2e1e1c3798169030244c471841d1833a0194162914082d714e47e0407b851a07447718f231d463c1c6da8e7704d2022c79981cd01d601ec0ab8e3f01e61a8a03dc16b033603ac0e6808b04d2019403d810b01d60734045826900ca00ec86786af0f9e1a3c38190c5003208141cdc3a11eb901ee71f851d2182087c38987110f7e1f4435986c700f6030c1cd8f5c8a3b08d428e416b81d60734045826901e605ac0ab8e3f0d47405c11986918e1e087a0b5c10b033603ac0e6808b04d205ac10f87130f7e1acc86791691c7e147615a8ebe82d703cc075808b012208cc11a90fb1d7e38fc02b90cf01621abc0bf87cf0dd605aa0e8c28d03a23b447658d8f1d22396404682fb033a042c28e816d02d205fc046826b01e619f434884491de11a4638887d10d8e1b2233ec08d0122088c11081cb0466430c757451d82160bec046826b0dde1bc43df87ad0daa1c541118221000a072c1198eaf00ae024407990fb016238c40bf8157024d0746146806504ea)) (q (ReplayFast.packedGroup 6 0x2d5c0cd8b4a96af2d5c72681a31d492d5e0d0819d034a39425a5c19f033a39e259dd0c90e912c7e07680e501d63822585c3a50b9201da1ecc1ad02020f6256ec06309461e4c7e8814895b700fc07583bd00ed2b6601f83b1074a172403a404d809a02ca541c1150d3d223e2f4842282eb046c14f81748283068416281408fa715b41e4838e8f73043c0d3818502e91c560ff82a10571147e074804508020282025c23503961ee2013c04b004e0cdc77f44dd879e01a2225c44b085a10dc7b5444b9ee610ac7b6402780961f4c025888f0a3e009c13781cd06660cdc2258f3285cf0cdc07f90fb031e015412b825301661ec4281882c851b02440cb402786660cdc0e68f3305ce0cdc7998027039a09bc17d82230e2a45840ce83210582137471d81a9029a042400e828c8fc71414340451f8096223c13781cd0fc644cc6bf83331b6a112e17d844b0a3d1f8e02583371b52012c19b8e9d0096223c19b82f506661f8a0cad0fb00aa095c0ca488f911e3b62471c7510745223e19b804a8eb70234138875a839f023413882fb039d06560ca882c90ff14f4234485186a60e32416c33d0d010ce619c86808fc73ccc0e682e68fbf40c410147dd853a0ada3edc0390776100403a87d9a286027a173ce0f05ce38ea3ebc01d1f751f5600d8fba8fa70cdc74e47138e2641fc0e847cf84e642aa28fc3370e0e0b0436f851e8f7b140c34043e785f606740b441b984fe06e41f347b1826e044415b47ad86860e8a33ec4a1029d012e33e8f1d0cfa012c77f470386a60e42025c67d00963a7236bc401013d1af61c885e51f8500660a18fcf00311a4633385bc88270964340419581ee065420980b28d1f1cac385460180660e3a28ec4a302910d563ae91c485af12c40a9407b853e0c3a025c68f039a012c03d835505ae0cbc707435581d6099c04682390d210b5e02580eb0d1e0734046807b06aa0cbc3de8e3b02ae39bc0d583c705ae0ae21cbd0e500ed0d560d5832f072e0d521e3c7b102990e5e02b80270dae1af471d817f0c010d561978ebd01d6099c11a870280971a3c3e7835501de039c6b68e23078e385c0e6826700de14746f9821f00960e5a1aac1cd011a0d546b682390f590d5607c83550fa301447dd4355839a0d523e7c07b05ea0cbc6d447c786860e923dfc1b50db90d5604683550f5a08e46f947bda1f608cc3d647b984ce420c10f47b58bb21c3a3d8c11705711ebe872916c8e07072c01e821f239a01ca1aac08d046a072c3d6435386aa0d4c319470180ae096420c80b48d67067c3ae468f9db219f6197807a872f1c4c38081ec80f7009403d867d072e3a6c77b8f23039a09c417d82c10f691a160278fba85cf060417344478e221d5c2974397804a01ec33e87031d2e0e5c7008f0705821a3c6ca84471dfd17f6080846a873f0e7c0a744478072039c0ce808b04d201942fe87052052432435b911d00ee109c1d586851d661acc04f83f7088e170478a468580721c1437f86848bfb09a416082070072039c0ce808b04d201942fe87ae8d67060415a8e348d1f1a3c07382690392090c101904d0d651c0e33e81cd04d20e5c012807b05821ec46f88239043e1c4c87687028f63073413487b10446087c17d82391c290e5e33e802500f60b041cb8f231d363bdc13882fb039a1ed611187b18e2643b41014397804a01ec1cb82eb1dfd1ebe855911d21ca1c8403b828f075615ec2d08f190e6b199c2dd46d780aa063c35e43978cfa0bd4012839700f5112e11190bb0e690e7e32c82e0872f0734046826900ca0b0401280f3073e36d475180eb0e061c1481490ed21761adc10f8233046a43ec75f8e3f00ae042401d86d9016a02c4349807702ae141c73b8f33072e42ac0cf8f610f5e45521cfc2c1004a0e7c0d480f3039a023413480650e061c14814904d21da42ec35b871b0446087c17d8233046a35fc87d8e8b01d638b402b803b016a02c403b85071d3a112c85586d7029e1ebe01786cc889703cc14784270756112c8908ea8873f073413487030e0a40a485d8223043e0bec1198d7f1c9e43ec07581a12116055c71642e782120e7a16fc2df0c4a0b9a33ec02500f60b047488ee31d963b4417d82710cfa37f411c82210e2a4584383467d9dc63b2c012807b05823a440ce82fb0cfa1ebc0c78e308f5f3a4417d819d0f5e19f607982710cfa1c548b083208f5f3a44084827105f605fc8a8431f80da0c7a34ac08f0d291eb613386908f53019481247a780ca41e20b1c43102c51a8603386a0873f09c41cf47a1811a44fa3cec0ed1aa11e4e21990948f2302248a247878cd63f723bdc42b23951de604491d680ef018403b407380c201ca03cc06100f101d603080748ac318dc2b04169811605a2101c0650405028604480a0843f023410f416d811605b21d2c06707490276044809c87c7023c1f143a380ce0e8a1d4c06707510e9e03383a684130194104420580ca0812103c065040d052603181488287018c0a1414580c605120a3c063028d0506031814087c3023c1f043e5811e0f9204fc089013d124631c8490891f18e4247448d8c721232111c08d0445122e31c848a8443023411045638c6e158a2aec6370ab9157e31b855e8ee701ac84047698f8e1ef23b0c7c70ef11b963e386e48e1f1f5c38747198fae1c6234bc7bf0d2d1c063df87008dab) (ReplayFast.packedGroup 6 0x1a3e44b88a5112213ac41f85d70436140c44883110122024c3478165101e1ffa40ac23f0ff220fc44b8805102a21ea41ec5af0ae120be32585491f35205645284f30c7220ba3fec5730c5e0ada3fcc68b0fe6034406780c506560a5c19f47f7863a3cda3f8c5150a3622122e2c6310571170e6718530847f1fcc2e185c50ff208fc3fb884702ca02540498e930436212a11fcd19102a1fcc2e185c50ff220f43fe87f1047e0e54442423f8c6a034404880950056024c278816505360c447498def1c9608fc339873106020b141078e8e8fe3170c2e28d190fe61fe43fe829b062218d404880930b9e1fc427881650ce61a3c6f78e4b0e6208e41808e99058a0f7474747f19a321fcc2e2883d003622143f884b7098614f443e885f1fa604fc7368d75076a39c241ec5c30b8a1fcc3fc87fd107a210c2f78878905f0a6c41748438436175c14d8311012200a400d809509f61a3c6ff8181026e38ca41ec8750b8617143f987f90ffa0c4427d86430c6a20f44054839862220de31a8d38905f0c740f347f99a8a070404b80950ff2141c43588851126086c1ed8efe902f1d1c24547f9838221cc42486430122024c0cb81210ff1200627c880a8ff3198c44245c58b861fcc40088170b8a0c4431a8d450ff213ac7c087c30e1e175c3fd45c58fe6205c3fe85c509e613ac43845c5862218d404b80910b8a1d5c29984451f061f0c38785cf0bc634c4210c50708411ff63fe85ef0ff5205e18886351a461fdc6a2884509e61c443a3875709e6025c0488533105e141c421884708f2205c245482f89e602440498197024234bc42348019002170a415c70f104f1f0c3f4480189ee0c4431a88010e1e1f0c7c188049003175c40f45c5862218d43e587111f06348a2e1c7f31056200441888270fea13ec189829b0c8618d404b80951fee1f0c3878d490f7620e42e185c51dfd209e32181c1106e352427980970122024c7fb87c30f961db43ab848d0916048429981970a0e20bc40bc40107f2383a400c82b0fe63464400850509fe321a400c83501261fb440087f502ca392c09f8833096e321a400c0910126203a3f9c2f1104e1fcc40b88009a9311e441a4d478ce61cc487e4817866e205a694c091012a179c69448178122025412f825b0b9e179c41181eb103e205c40285450b4a190c7cc47f38fe6201a6a2c091012634ce282880f8266065a3eac0c50fa9202e63a869a8fe734641788827065e1fcc405821b103d202e068802b041e02540498e491d1a3a5416288048fe7202c3f98165101d321e06780c50389219e2a2855e902b0344067809706560092405c1c10622025c04880931a66219c2838197065e0cec0908133004a1a042e7880b102a13cc6434d33862218d42f18d331a831a6c3e28c8a990f18d4388869b0e8e321a69cd1171f0134ce048809309d213e427a8197026621ca433c3110c6a0244049884310d63e043e28d310d3613a427981970266219a698c5d710d934be23c848c9a5b19347f94d2b89f6193409f8125094e3fc42464cdf8052006c09b468f812a024c1818cdf0d1d34a60fd826083cf0c440f348a38c5e0af241ec83d1146177441c483d8ba2175c41e489f913e17642e988a2913f226c2e8889e8f9b190c3e646a58d4a1f9a3e6c2c91fee0b1c3e64d2582ca1a3c1804d238bae212a690c4710841347e28884e09a3b00e403a91430ef1346e354848c9a3300a4067814c991b323434d4d17995e122a330c6350cc1345614081df0421344e13e8d069a23016405a43619476289c1b08a1883cf175c10d870b0e560bfa0f2c1e503ce18ca687c77f1a1b1e2c2984d0b811a099c88e4d0783ae0842682c5370a51340621a83470b0a0ea267fc0f5049202d267ec1ad01c133ee13d829699f309ec1238cf783b208a267ac03119b63dfc09b4cf38b5216945d54cf18bb232f2677c59f0b46166c5d24ced8b4a158c675cf970cbd15862a2856099d31a9c3e446d3824e1b4c03a4ce7820203cc6f143e580720ff404f427389b60f820b3c239013a44ac89c400b886a172c13980e907fa027c35d90d30e7e0f8c1f2800b002e31940b3822299cb450c04e4ce38eae1c42349c6930d61338603190a899bb017c01a4cdb8aa2195c31940a7852a17a4053825e99b3099c0e58235043d335e21c857d07493356303828e99a306bc08a8084999f0c1c1f94cc984ae331e07a80b4998b06443404cc386460a941844cc1863a3e0c7c68688997f14543388ffc997b150c2af4cbb88ee123265cc477221212343b787e6996f1a2c340439589fe17ea1c5c38b00420e5265ac059081e32ce1a8838c996318bc2bb4caf8e8e1c42656c511195713ac2984c798ba631e2654c76d0f32157430c848a89cf146c2734ca783f60af2652c29f057932861c1849e993f196425a4c9d870615da64dc31902a91be637c871099331e2c2974c978a22138a648c747191f1f2c7fb4c8d8ede1232645c63d1fed32263e18ff6990f1f1424686151fed3216098849e9907153c2a680349903122c1ae8425088a14ca637c4ed18dd31fe09982bc98fb0a7c1844c7b83b208aa63cc08f011a31ca63bd13d0f0231d63e28ff698e715142e64c7185360c741824c6f88f21392636c283060e4412635c0650e9e428c81490ab001e0812632c08f086a1d725b6c091207d2d5e02c80b29697))) (q (q (ReplayFast.packedGroup 6 0x2a727c6c2a5064605527c3cf870bc2177c54f4f87958e178c5eb4a9d8bae175454e4f8180ae02ca7b9c99d09fa2efa74ac7470921357628a8d5d1d293db632a858a9ed714542e1479b8f36157a7b3c3371f7601f27b2c64f0b293d8606691529ebb19542ca4f4d82ca25fa7a5c6450a361f8279bd153087a1092799c51b182911ce29884730cbd301e28a8c06990b140c1c28c849e571cbc1814f2381ba053278ec64110153c6601780310462037c8a94efb8bb23bea78bc3190d113c56242803498e7174c6394f1386b2454a640c5070f861f2c3b6875719013c463a3879e90bf167c42f4f0d86f220f2785c2e31e0f06bc08a81769dff04042384efb8b4a20aa77ac5ad0a963bd2657ccaf091d3bde22a8ce29de33bc46004ef58c9e162a778c5f117f92eae2f785f717552ffe2f785f717fd3bbe24386329827146c6094c9f890e052c64f4eed81de0d52771c1250cc5324664884909da30a5413147a588e61fa2356c6ad1fed1da63b487a50b993b2e28a85309d7f07642bb4eb386f215da757c5451d513aae2e88c5a9d5318f47cc4ea78f86197a752c3cd0b1d3a8e0ef828104613a7663185d918b10e5e0768396800709ac0014cc18c8e33023e9c05f0fa51d6e0ce875a839f06740e7486b8b3621aa456c0ed11593a6e07c806882d302240b44cd581de335256ec1a315b9058e07681629cdf174c7374e67888a399a0c1c3130305028602180a09b7b0edc6de4889833e2222424c5d3109133ce2cd8cf28daf03a436b4d2b88ee34aa682c1ad1a09139e23d84e6992f13ac64b47db81d21f6a3d0c2710f411e4e03387928f2300e43c84e8b83c23a2a71fc1b31c7d3a660d981769aeb141c6ba4e978352053a2b0c5d30ac133c62cc8cf09d2b13cc65d477981ca1de2749c66b02f600c481d80dd22a606c40124d979e263c341d88d96910f16141024881811e22047bc88868d531aa47c44e9183ae083a746c2a505c13a2e16582129d0f075c1094e858bb21572674c60d19d21fa273cc29f02a908166ad820490f3073443c498b89da262a73bcf4d0b963c12737c3650ac12f665ec8e6f0bb617645eb4e6f97b2315c2ef8be097b317442ea85d317b1262e27d84f9131533be2d38cee98ab169c2d085ab18a9399e1da874a9cbf17c42f78ba89cb3195c2a5858a9ca728942cf8a1e9ca30c3c12387869c9f2874677c5ab14d933961b28363142d2eb62cc85a70b4a2eb25d0cba719de2e820a3c03919c903c681a8146809b03c40264e4d83b207fa0c1c4f10305392e31983531c93154c01a46ef83be1bba672c0e519ca01ca721c0f9119138fe22085269c7709f41084e378bf6071207dc0fb119138d62ef855c90d718fc2a1886b0cbd38ce2ef8f988de716143794e318a06127a716c187016538a627684790915389e0e486a09c470cec3404ce399c614ca70ec5350a51385e2f28fa09c2b101c2364e099e96172c7814c8f8346128c0a1474b8e960eec1de8f6e8e973d941df8f66894b1904252874b191d381e316849e9bff134c268850308fe127a6bec3ad1af936f61d98dbc8143090c0504dfd865e00926f9c1cd0f5137c613790b89bdf1ab43f4471d8dfe1c726f5d1950d8534be2768d2e9b9718743e04dbd875e36f26dac5450ba6157a6d4c54b0ae536762de85bb0a9615da6cac5430ab9164e13a909a8b1f164c310858e9b1f00e48334d7f87623cf2650c47f0a0632826bdc4a10a5135d62f480af084935ce28291849adb0d1c1f04d5f9aa2369a6aec76d0f1613cc2984d5b802e00145854d59807e01d46abc3690e2e1ac26aac4eb0fc135461da83bb1e71353e35790410745353659d809e9a97194c17786bc9a930ed41d98dca9a730ed47a24d338bce1a0256cc34315b134c638b83669a47082481a81489a33346477a857d1dd934662c2857f1ee11e263c48fee9973179c0fd8cb399620ada422c84519311e263bb878891930f4c03448ad8d6a1d341da83a3000e01d2350c2690f5108163508204914f18b431881e8912f0724379c27704090e5e22c83970ecd1b061a883ee82d309b407390aa82cf078c107400385f608e436081690006004c0b346c18de641848ab86c10f42001404e488989b605b20b3c26702cd22160cd810b029121f6197830890f70d64319487984de08221c9c05d09360e4a439c1a1029121c6464809b115921ae3e187990ab921a6335868090bf18fc32f484b88fe1964319484986c6211e2a2855c908b176427985a706c632a2421c4f3197120f62a5883c906b15cc2b8805f196520ce151812d057920c62f480af04bd20561b783810069203e02c80b8900f16dc35e48059b123b541d88ed68feb3b242e58ed88fdf208c2f7881e8fdb193c35ec68b0cd108fe11f88068d1f1ddc253423f9a32201434781c1047e12fc35e88330fea025c014801b0126131409b88310fda11dc092813f1a56389c71484db10691af63f981c101a2033c04a86bd0ff6086c195831d1df51af63f984bf1a32203c0b28093012237bc04d8095098a132429d853d0d7a21b443487ef043604fc72446bd812e0244016801b0d7a1072407c7f3063a203c10d8888901f0344067809506563bea3fcc4fb024a32ea11fc23f114e17bc452468f847e1fe43f98805053620543478891107e0244049880f1a661ffa407c86f0122024c04d81651bdd) (ReplayFast.packedGroup 6 0x3de61b8849e9e2f11fc24f84b91c97017c1c78d1f806607fa435d113094d1e5e32a8e4a8ed71f0c3e0877f1f163f5c27046ad8c7a1ab2377c4f3146d1a3e34787c0861b0c342b0c76b0dde1f9c68f8a56861b035c33581330a0a0ae415e81eb1e2e0bac2b0863d0a222b1c186847f093e1e5c1ae805f10d633b40ff8fc90caa3172186c78702be198c52585110cc613ac3cb847509c20c344f845618c7a3fdc4ed87c30bc21e647bc847f0972127c1ae85610ac616a45ca4f798c7a3fdc3e087770f861e6452b856106ba27cc45e8a45093e145423a8fee90cf174c4334f1782660af415c907505d641e453b85110f0e057c28280d70f2e11fc7bc479783d619ac24f835d00be15840ff879703b23f247c583090c763c5a7bcd075118e27fc3db8a4e9a3f1f9c2f78a588ddf1dac377907117da40ac57b851120023e0a687cc590bde316a3b5d07514ca1dac377c29f1a1a1bba3b5d07514ee41d47bc829f20f21dac3c3815f09e6347c2888d0e8ed70a7c27982bd02421dac0af8d1f0f021dbc697476b853e0af40908e79063217bc2888d2f0ed63e2c7fc8b289cdf0d9474a8e6e9b97121466d46ef99860c8c17586ef1b9619648274f79a0ea290a788c59b14bd219e32f8f9710cd32fe3cc876d10ce32fc2464f0d81ae29726e5c2a5201a3a32686c02f207d33462758d0f1ef1170e27585c2997f04848924ac988a6338a563cac70ba2175c2e98ac89933144428a8c0c87a314441e8490b8a2214544854c7789e613ac5f74c7586c63eaa422c455108930160908490953b0d4c1c7488b953a3e1a3dbc47b0a1a408489e47899e22158a331c64118ed111e08c815085df1edc297428d8f1214ba06bc0d70bca4014786844714c217dc52f40d7888e29442238a61088e035c51c82ef0c7a111c2f7829f17a6198c63a81210f020af41468be8888f111c2f290051e1a0bbc06b888b14ae1f9c778488b8bca3c3444585f714a92f8e242835a91171f9c838444785de035c2238a570fce28fa223c0d70ee20bbc83985ef053e416c828866b17de222c31e8dcb1fee1f0c3e5876d0eae17dc61e90771d963032177d005180a111c6268c2f053e246c17782f109822c4c15b8521182a1e1c28d813f19a239ca223cc05088e3ed43458a76888f3014223829f1882144406b8c0317c640ac631845320863262223c0d7200a34345f6903717920a7c31c8c3f08a60bc426082b91816048428a8cbf088d343606b8d0d147d30166029079a0ea296a83bc6550c6611d42438485091a3e8c09082bc980b301483a8a64980b40146028fb50d16179478685ef0bee3182602c0d720ea34346025075853e0bc415b82b9030a1e1a602c5ef180941ce06b8d0d20e317bc520506f88820fc2686c29f0a2213ac8218d0ca0db12143195059887a0fc2802d05901ae134a3f3c51109e618f463a87810fce347c802815f063239e2821c4790eda1dfc245848d1a3e0d74090815f2085416682c868b0cd60a7c17882b705721e1c2b5818d0d0141961769002a0bf1df4270505b825e07f415e505981ae1a2c17890578cd2194426547b78eae1eda82ac47b0a1a3fba829c3810ae9111e27984469edb11041f74bc78a963db25dbc54b0ae91dc65e38bb6880711e41ed835f089e122c20187430ee13f8e7f18ff6a087414c3c3900b0aee007c33f8f91832e03cc05a4be988f23e425dbcbb709ea13ac5da4bb7976e13bc5f45037a06e17542eb8a9a9a3f11e468f4dcb8a9e1534821485f8c6a18fc2a48dcb10bd14962928320a0a718bc2a7900a9a43024404b80c501a63482828c0930056402a26bc275058a055c07584d68e4f1c9c212504f9f1a0c8c0b88e23829e0b7a06bc0d70a0a19ac14f813305720af42b78e22901718d4405472787d211c206bc13301ad0c363938f82851b057c3c340d78a0a127c14686310902120c15e82b91f4607dc06b822b10f90ab60aa830d012a0ab2822c093012a0c32821c2ad006a40fe0b9900a855b0aac1568034851b024c1464f2387e23c8c25a4f379e6e108a550c27b04552a7e54f85d50bae17445504d2780c6349a81ec453089e2eba81dd03b187e175c55f503b8ba2177455e5039a07217542eb8aa2a0732b4c2f18be2a06f2af42f18bc8a06717947864fb58bca3ed2818c15f09c940ae27984eb17d9409e28a9008953f2a7c5f085e315a1409627b84f5131d40863c087611fdd2a7e2ed85dd153d40763b08780958f40742ee85d9158d407662b85e115a1406627b84eb135d301e2888c06a02f195c2a98632a02b146c2888c18937b405461984f11379405627584f7136540363778308841b18b4311820ca0170c3c0aa828304553ff62758938841b08342ca4ff38a3630427f8d0011fed3fae1ae849e9a8318d46a04fe98caa18ca5eacbd5132613d44de4bd589fa13dc5ea4fdb9fb613d427b898c9fbb13f449d4fdb979e13f44da4c978a221e043f38c971faf40140af8c9a9d7f3afc1154fd19fc61fa2675c5d319d6211a40bc5e10e1d1e7e40b879e9f8711e423b8c0e814b141c0524fbd86ca0d8c5bd4ebf8a9e3afa7dcc4ed09e630ba7dac66b1f413eae23c8d169f4f0d946544bc789da13e42798bc69f3b03cc0584e959d2a1e7a177c2a519860c8c32982ef0dde0b822a1c5430c7e44027c9c65705c9345e31c8d1690f70d5c43d4a9d8ba6)) (q (ReplayFast.packedGroup 6 0x3fa623f8fe8959313d4564514588a614ca6c9c5e51b2538e623c8125091937b604b8091012a024c04d8e011bda0f6c0b288529b27140c1c190429b0b17a47d04d678c4a18bc2c54d6582ae38e23a5c597076e1d2a6b1cd651b0a358c11a8d669b0b08e411e8d849b07126c1c8407b812a024c03d4d659aca360c1218d92a283189415b513f8bca15c2703c5030706381c64e51398baa13f4387513781ea02ca0fac54f03ea327280cd019137213c461751358ba2202a898c31509ee1c3a896c365108d33b62ec8660828b041c0a245c98bb233b203cc5c900f11d068208740882310445ab512b834241d284ec0ed2139119e07784668a4b09d41628525040d0786142900f041e078415b5127850a059a16acca91d4d078e319859503c60b52300c01f0c010b5614282d5041d4496378913b05420ada7f2c5e703f636a238ec0f9038912ce25980348513018414443a18cee09741d0428980c6019c6bc41ed81d6099c0e5803d046a0a2438e81ec90d719042868fe48d1319144358688a24741c41a88024a23f1c1437f81eca23717942bc51198a0a127a88bc275040d221e21c88869aaf00fc1a283ff1aae44560728076a22718e427d870e836f06dc2954a6da22229b453c859914e544468888a6b0b3e299a888c59b0b4a29c21c7c02d071d443e01c809c8287042c0a1510d9c8e0ed4722510ba2e20a22883c65d0b7944161a384310749440e01c8074952717742ec8a92a20300748804bc585360c0257ac08d011637b2233c26d08cd24164828bc5027e2bd2880c031071d3ede0468267046a406a029c0531f6d137607e84dca1ff077c140820e835f04540d750f983aa43ce14e82eb00b60ae2878c011002e1ea2877c43b085e14ba875c10d02a143a60da8152a1cf13ec40550e38a1a32aa3cdc6370cc2184c3cd50e18266400a86ec5030849436e1759002a1ab0c4c387482b8c6a0c4c27e882aa19f0bac3ee472f80be37aa270c72f09c1433650f8a210bda288a035c06b055a045401a50cb8bb628ba863c5d10baa28c2352c6470d4a3fe2112c22501ad404e0d380930202404a862c0ef1a7904e60308138a187078c10950c1812a0a0407050bf88620d1c1d14e99822a3a6219ac3350d0114760d1851c8ea71db43a950b981d601da858c6450d4a4422857d02904113da61d88f689fe313cc7f850ad85321872349c69300ed346e68d865ea15318cc24a82bca14f13e47f050a186fa20f2456c42b115933561368cd48897142c225488f815e223a423c5d3108d32762f28c9c8143039c050508d8bce423267ac10d1d2d107e0198cf4883b107c33f841ca13f161468090a1040d42761dd803f00e9205e31b8816a13713bc34d4fdf80ba3f7c09b5099809e02021c6c05d0719425615182b89f6b167c7da478589e211e4092848d0f0a060a149c26304c20a4c1184ed18a223fe2051c0a31da1410e04880970845052e0a582e4896712cc82150938c46189408f50918a9a0dd42b8400381ce000a847c62f0c420b8a806c389201942362a781f50ae540560d386aaa00f0aa43554c33a02a401c619506d8cb241b20f3c1e71851413e0fe904ea1170a7466d502d8d8a40b41cc508987061092843c3750902127a777c6551ddd41de0498095061d338e2f1844f09ea338a6f5c09720ed0e8636280251bd60e82842c43f0a51420e13d8228a103014c7e941af835e053a816d02d21f208e436146d7808a1b5a83fc1d9045d41ee14f82b8a0f30cbc73c507786a200d283ac1070285112e219844aa0e70a0c1184deba04637aa838d15300490d5e1ab83eea0bf0b9417081b5029d1586064856089b31cb43dd84d906013cb6142821082df05bc0d4811e9e4f18d4415439f873e0b7a6cfcd9f1e4e0ec4796504f9f46408482750518cae12cc319504f82520ae27bac1090eb53dc617281190c6535267b88d491ee9369e1d983bf1b4d12ae25584af1f91410e32c8eeea07f15cc317854d0a9e0af481bc1290069408615082a3006940361ba900c89670a9c81044ad896612b43195021855200d280ec43f08d540360999004a00f1454607500590660af4150803488071754201491382660afa486c1fb04c5108605784209217242c489851b1219400628a851114893fb63298fd6822304440898632913318f444c4fd785520b82447c507111d394e7298a228ccf199c79e4f4b89de3d2a7dac5db0cc1200631a88009e1b31ec63e4ebd9cfa35dc1da8e7a89bf193423d83db09de146c63a901d09bd3ac612181469cd73ac42e58ebc8b3b16746304d0d8b5216945114c758a3631d2606c47908ee3032642c477148931d623d8fec98b313b463a489ba0be1c2a44cc6450c8e2c123cbc1c101ad1586066852a861b39ac3338e7e81af0c34786830d01ae32142b084eb1869158618680d7190a158461a850520ea316444d88990cd60a7c0998d0d057a1e1c0af8663183611fc24f84b900be2e8c3cb8c51200e1f2c3ab85110a61321614f830d01ae321478bc4eb14a532167eb8fb5061a035c800813305720af4282847f1e2e32140ff81d910f9400631e8c071fe13f5e7da830d01ae3f5c3f385ef17f13f5e06b830d14a53ed6186907501ae29b2186c29f06193c8e8378f229f5719543198e498aa239227cbd01700690c361868a61061a17bc5314aaf8a362aba7c3c51b0ed5) (q (ReplayFast.packedGroup 6 0x4646e980811b9a066c6ef919b0b0a10e419683eb1bae461419082c50fae376a1f5c32d01be377c08c8dd30b0a02046e6917d04f609fc6ea8ddb039a45c4162888509420c846f291891c3a378a196cddf0232374c2c280811b9a0fac8c282d1065a375a1f5cddf087204646e98585010237340cd808b00c6466c88e91a120521d4419085bf1bae0fac3798d61002e00141d4813f20cd16fe0408dcd0232374c190832d9bb20b141968dda8643377c21c80811b9a066c8cd808b0232374c2c287a685a3377c0408dcd020a008c014917d01c646240708de3087e10f46f28add1bc1046601782d10232461471d8dd682330b448bf802f06420a041428dd51bb604643834321a33e0b4601782d1050a0b36166820e85a302040af9093005e0b448c28dd70de20aa463442d18af6376c1688ddf08721c1c6ea832105e63a8a190c0811b9a022c0cd919b00c644742df83208e0f02046e6808b0336466c031911d0b7e1c1a168cddf087202046e6819b0116018c8cd8105006200bc8be82c105a2375c8c2820f21fe453c8d080df1baa41243a882fb22a637841a388890752213c6f247d784fe0a0c6eb8dd5230a1cea0dcc0811b9a008c014917d0372040c6ed8f9f058a374a382d0b9000a080a16bd03510f10b4613e802f22ed084e6f18fa91bc906de86f81198582084a08bc2c50405020608c87050102045c6eb827d1ba609ec6ea81cd0de6377a08cc1151b9e020408b8dd704fe376c13d8dd505f609f46e981cd01be466c01890bb0446172c8d341179bbe06dc6e9918505ae35846ec81151b9e045c08c919b005e0b448d1821285af020406587d6836f461416b8de5087606da1f5d1850b0a389c0378dd0836f06dc03281151b9e022c8cd90ab21464474814917d1bbe161437987a7002e0b041d484a102a50b5e8bf9185036e04546e7808b233645f46ef85850f4e0b0416b41b78102037c08a8dcf033e379425881b68103377c014802322fa0204070919d1ba6466c07187d319ce1d544438d608103377c8b18de3233a374c83083eb1baa073421381151b9e466c00e86f30b0a1c3439d8751033e02046f28347088237828b1d06107d63754213919d1ba604546e7919b087e377c6f28585033e1cea830d1631bb61f4c6b080eb0b9b0ccc6eb43eba2c6376c1f58dd9059e45921f5c427233a374c03281151b9e022c8cd801d223a42ac81490a307d610f46ef8de30b0a1734040c427019a0e943bd808087d704546e7808b2336109c8ce8dd300ca0fac83090ab21460334082801d005e378411882f31112379421f8ddf1bc616141a38d03074a02066b083ab0101469e8a98de0a2c7008c014917d234e038c8c480e11bc610fc8b151a7822a373c0ce8319233a374c0328117233600c401791a51baa073417d91a70446172c6f08fc722c5469e045919b217645fc8a751a582aa08c28cec5172339468e64a84390af6022c8be81530caa18cc2c38de7076e08dc11d519f805e08428cec02f041d466e8cd8265005e083c8cd82792301466e13b8dd2a33345f40a75197829e3732106c2a7041a405a442c27709461614442518b885e462a8cac3090d55464e21c8585074946462bd919099ab33546ed50a5875a42928c8c5851a2a374a8c7d02910f1463639b8458a31303b48c15187875a1eb20f2c1e50461461607591838fa635828c0c2cd1bb545fe21c8ddea2fb06ac6ed81ad22c545ee87f808d1ba945de160820ea2eb03b409c517381fe375a7ecc3b519251f4e7218de709ba378c3e98dde8413037c06d86870a563792009c1a100c60b1469190ab21be43b400982089a4700340078d228e73181c0778265050a0a0c6e98dd50e7237446f88fd90e8545c6132827d04fe374c6ed81cd058a2216104903511093bb63038eeca2df096c11a89d2a2d7373416c8ddaa2d305346e640858942128c0424e3f8346067c71f4535876a14d46f14cdd86a633728b3c1a122af37641688dcc9c7f37345418dce9be7375c077826d0c0e345414582351ba90046008845e9a1703e46738d610eaa00f46494cd5865a3762042c0851b99324e07680768fa71c8c3d5cdd7066e37623afc0ef0c16117a3aac3b5075a35843758ddc8e8708d414547298e72374c0eb80ef0eaa1d8c3d590a30e5210e403383b508be00442bd8d151a0e37541428d0b1bb606846e682130a2f0b446ec4011876a10e43bd8d03074e00446f0851706963792166c2cd1bb11cee0468df28e731c8c6f38405010635822e6c0170de510160778277076a221a1aac4071bb90d2e0cc860701de10ac1a583a521461d9c862845f07ee14b47b68e3f0062373c0ce819b1bb6373416c814c86970d047e34237a2ca3762008c3431bba00441a087231bce09b430380ef0856019c8d0911d06aa1cdc39c915707ee117c11b85ff0af616146e987d31ba2336468a8dd4846f13d41a3834306960044077842b00ce324c2ea84050ebe1d0c39d87090b9a08dc835472399aa15f41d9860701de10ac38f872321461cdc66b83a7218a117c1a083470a2a0fdc6f08f6d1bc9459634f81151b9e06741978ddaa2c71a1c6f251618b0a0d0c21c83a8a2bf14dc25a515d8b5e179c6ce5159856e400c8a8c05b026d34760728d1c84e309c41aa514b802a0e8a0d8c30f03620c2284cc4f309ee24d207ec0fd2131451e1da83ad1b81) (ReplayFast.packedGroup 6 0x379201bc7ab0022374c3e984051ac10016030875d215604e46a986af21da00148b6813f040500a60d0823680231eac8c287d31ac201840098c9500da00dc068826505020a146ea8ddb011a00a46f1842f0c0e377c1da87230232379c6e881d70e5200442bd85890bfe1a1c2e58dd91bca3784042834b214a3772008c7ab0052378c6ef87231bce004439a8dd880970efc5114011806e1eac0148de30502375404682851bb609948c287d31ac20eac08c8dd11bbe0eac21791850fa635843918de7002215ec74381630fa6358401f83c91bb9004639180111bcd00a601b87ab00960eac1408dd5011a0a146ed8265230a1f4c6b081490c0a379c1e28ddf1bba10e41a1803f00ee04e435781a5208200a46f283a31bc214e425086f2829309941408dd5050a376c06f918522fe160404691850fa63584030917d0eba069434c8de4823300f411a910b00ed012e01b82811baa1eac8c287d31ac204646f3860502923744025831f0b961c7c6f090e507da2b6c6ee41498f5604646f386050fa63584036801303ae05243978ddd077a288a0a4c7d31ac200dc1408dd51bc2172c6ef83b7144104666ef820b02320fb46f04119806e0a046ea85cb0416052406f87ab0fa6358411d8dd10506046211dc56d1d0e41942dc420b8fa635846ee83b1029200dc1408dd50f560a1c1058e8722de3742105c7d31ac237741d8803f006e10e41408dd5011a0a146ed82650f5646143e98d6102c7459c09c4149806e10e414080df01a201b43d591850fa635842bd8589041605246f082cd1bba00fc1a183b1161505266ea82870fa635842e58a21076237740a48dd104b608d44f14149802632546ec8085855e337201bc06d22fa00dc6f190631bc2377c01b8de300da45f40428de5087e430407083071ba9021601b8de30f56004c8be81630756052413683470862023c8c287d31ac20184009917d2156428c11d8793010a0ea211dc26d230a023c3e98d6100c2468417c8c650e3609b429e828f0bda11a41fb83e282c710c404787ab230a1f4c6b0826d02c608ec09c857b007a341c6e841498292068c8b440378f5600dc6f387231bbd00de3d58ddf065a15ec13680118c0e00448c287d31ac23f6401b8007007e00f43bd8ddd1ba21d3c2b681d70e4207fc119828a8023181c21587d31ac20ed48c286af0d72410439b8010865b377c3d582870fa635846838dd1007a3f6435b87211be50c7e1338742860f172c40f42d788da020423882d18bd217ea166c3c51c290a0e1d59120846f0b0411b8dcc844743fc89d8260810b455c0424213876e0812104c4b11bc906e60099198836f10ac1d687c682c738fc0a4c1a3034a45aa08cc03d04da461444380771ba61abc03690d322fa09b466c88871baa43046e9408188da14042384029868e10d482083a50b0a374c2bd90bf0942019c869808f002645f40148dd50b9602046eb827d0422071c11182f305f61aac6e74081802645f48c2875d0342465a014c347086a41048c883a480470edc66b40139bbe004c21b842b0425004e0a482d11bca008c6eb8119010237340b18dd305ae466c6ef858500263352011cddf02c6374c1688de50292008c01487d307b235842028de2829304640b18dd31bbe02046e6919b029216140098ddb04fe0a0c6eb8dd50e7237c46f1870d0ea234048b08de107da37720a4c0df0232058c6e982d11bca377c0408dcd020a02ec8c491851bc6375c0dc827b029237543708585231d04661688de522fa128408c918905ae378c06f8e1c8233377c0408dcd0942058c6e982d11bca008c01481190342376c3e98d61036e0f646f184050b9906de06f8d048233058c6e98ddf036e376c08c827f0506375c6ea808d039a16143504119894208240b18dd3036e376c6ef858502c6374c08c8dcf01023734031919b005e1cec3d48dd503920c1c6678dd119f208cc80d8dd6836f02046e684a102c6374c16281b702c6374c6ef919b0b0a1e9c104c2d11bca008c014917d011e3784220856101c106de1688de522fa037c295416385a237948be816301be213c3e98d61036e15ec0408dcd00c6058c13e8dd7230a466c1408dd5011a0a146ed81a12156428c08c8dcf023a046c6ef8c9504120e9c32a83b70e0d06de1688de502c60a046ea808d233609f46eb9185010237341428ddb0342037c082802f22fa213c0db416382c60cb46ef80811b9a041401787d31ac20ed48cf857b074e1d347e7820f058221cc8c04163865a0b446f28ddf010237348cd802f09420b3409e87d31ac214dc3798de107d6058a166d18301023734250832d05a2379416b919b020a00bc291831f0342376c01782cc8e0f18cc2c38de68de711047df45239bbe0ed41688de5006245f404780011bc201d422083ef0d72148c1fb87370b7f14b422c432d85a23794011802907b2378a16bc023005245f4071918901c210fc6f142d1805e0b5c6e9832d050a45dc16b8dd3065a0a140408dcd0346377c25181191b9e466c08282d121be02346ea83071d450b4601782d107d715ec108432d8d0e376a16bc0811b9a0b5c16283eb1bb50b5e1968dd71bbe161416b80811b9a068c251919b020a0b4469190de87d70cb42e642d79bbe02046e6810504f609fc6ea8ddb058a0b5c28e432da30a02046e681a31bbe128c8cd83218b0a31ac87883a88233)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c40f247d78b4a16ac599831312fd163631786251d4616323e9c11b02f51f1e18e8ff88d43177c350427589da38e208bc275022d0ece1d99146874319ac1d047bb885e4312001c19d00051eae2188d6c85a3140416847a98856461a141c65505051e9e1268ffa8f4b140c7bc47a1a08e40b23c9c0e522050f3e01c9114878b063c1e240fd879e03f21ecc18507b11dee0448af4882303dc208441f805a107a3b5c63f1f691d5631c8f1c8e870aa47b846458c8a31d239dc4f91cdd100e2768402854f0a9c80b4739970e14545c8472981e62d5a391c0f31c591c7e02d8ffe8287066c0a141b38472443a0c6c1b3021e06340bb471d9abe3d0a38dc37908350b5627a836505a91c4e3d290088e1b13d48a24285827e0a12383c515063a1f8237cc13f0df11c163208ff08b6316c43f641b9835a06e237cc31d053642c2379c4f310891b8614d8d2c8d5b18e4646468f8d1e197a355c4f102ca226a354c35d18091a8627c8fa6846b18e411a4699824a346a33ec3150bba1a6a302c29b1a4917fe27d81250d5232ea2e6c5cd18c217dc63145cd8bde17c462f45c7811201840728d8e808707241218043223d0e7e1cf814c8b3b18dc31c8b7e8b33178c898459380ba360a2c5c29b0f751606215845a82b7018c030815a8a470de488d4441862a0c4c548423b888208ea1b0c52306c228b22b0c0e9007235346814535803e00bc09b436186c2148c1af8a1c8a570174381452399ca0d8205bc0f3016d147634688688a2f10dc25183a884e710cc13944e79fb210ac6a7449d80c209a4833448b839a1c4c3d0446d82263c52235c29d21163e5a21acc8303f6038a210c3130df2060a1f5c1fb20090f76087817687b3043c0d38176878b03cc059c05501650e160fd81198cfe04641abccb105790d561aa85990b4228721aaca1f0b4e299a003c00718aa0d542d485a318a50d5662a835518b50b4630f82d086ab155c62a859c8697366c78f83bb1e350cb6017801d03fd0c860288fd2863f0c4c4054307990615d217fcc0520f50be681082bc85a7228c2ba42cd870a38c2165c54b0b5e414a161d0f3219d0a3e0fc812f05790a2e30a84fb19190a163f481590dce1f2a141c5510b150a0614e82eb067e0f74170423b86a2454a11ac4fb046908de27d897c846b04946464213812e110467e42118a1a3342007c00f1c1637dc11a8e02841719ec19f420988c63ec2103ce711c7a055c6d54205981214546164203993230c2100c1a70e39077e152900683733f54294417384360e7477e416381b60842002c06d000904661ba8389093a4012071c5e70aed031e23d8f8680e3038c0b18119018e2944311813319161f043bb8f8b0f861dfc88c862518fe017c83b8635102218ec23d851b1ff2129c3b58319058613bc73c83090f76057c0b981d909ce01c42e38bd082c7046406386550c9e058c5a6829b063a1344099863b0c4644641e48c8b0f821c94100858e82c7282c063865502920c7448586ac82930c7414d813f0f9904f610d829b063a0c4417f41198caa193c26640e38caa291a063c65713e9021623b836509f2122a039c1f9026a0af2038c0351efe0dc488c40378bd2035a014c0f70161004e2f48420802310b40d2875c801f003c77c823d1d75003e12182391d6d003686d913a800f2e846798bad17650006000801101fe09b46eb4001a2fe00dc00891730022038c3e98d6100c2001c6e68ddb0342003485590ed0eba1abc0008dd3058a164c382808500e23f646ef40018002001c6e68ddb03421f4c6b080610022038c006875d0d5e032c748800f1ba1003600080071b9a376c0068dd3058a200a006d17b0003376c0008dd3005201cc6ee8013011a37540ef808f1bc20044063872f1ba2003416080071b9a003c357906910e612846ef851d1bca034629b86f2801f003c0084073802245cc014808f1bc202346ea801119ce01cc82080d11a2901ce3e98d61077600440668c950d5e1d8c56d8de71a2a37642c38657059618cc86283f706ad00a60038dcd0342004407187d31ac201843ae86af010a01cc0148ddc81a3377c2bd81b6810b339c0084073800e37340d087d31ac2018400880e30eba1abc06380c5002632546ec82cb05a600146e8800f9a16377a002c1d719b9000616080071b9a376c0d0801101c61f4c6b08ce701fe375c6ef83b5000a000400787df2171001e00880ff1bbe001c35780851ba606e42508585096201cc6f24007802645f40a68dd7010a374c0dc84a10582082413487d31ac2004421b8ce70eaa3f64382800711c61c32042c01322fa145c0a64073886e410400887d31ac20e9c1da8ce6802300446ef4029807e0eec6494011802645f400880c10109004606880110052376c01bc32f1bb1004606880371bc61f4c6b087ab230a00446e982690b0a084c10283b11bba379c0398119213e378421e82cc8233004c8be84a1027a465a039c0111ba600dc6f185850fa635843d58269040e4134357870d0ea203448c2801322fa01cc00383a90942053c6e681a302d63792068c01322fa0216042867d023210c421b8de101a2379208cc7ab0022374c13491850641034601b8de3087e1f4c6b080d107560ec429a835508d503463d580111ba609a43e98d61230a221a042c7ab0022374c6e680371bc609a48c2917d08720c8425084a321ea) (ReplayFast.packedGroup 6 0x17bc5c0458b8b3a1fa43e1864306221db4338866f195211e4697835d0b1604842a283610f861dfc54a89498a0e2522572cb370bde2cd2309c77f0eda19c43378ae515ae2b9c3098ca9062211e4697850706ba29ec0908948974b2e942f78ba292f73d345c94237846e31ac4bd46058b3a2e145d38bb315de2ce45cc8985046e17643024a938bb23c9a4d0cae509da2b9a442c7c50f861674442870f13422df484d8b728c272b94576861315c5238e4718a93174931ae27d84f116f9139610d84e498d3126415c476984361da2272c3db08f6059479584e498cf206c3c34c65827e39d2631c47f1721318627884fd16ed317e24a812d18bd25e6277897898bf2e843194c55893e1e54241848103f207cc01a4b799ace0ae24c3c1a902a52216442898716f1182626d860898133024629cc5307fa0fe47064c539e7610047074c099c223d241ff8f3c980b40540cb4bfb826641ea435c4eb10d52f6e15786f49147228c59c4bd38486274a5d6c5350579206e0bb83dd065a3292245c81b091510e640d84388e3f206c38f43eb90360faa1c2c81b07090c1e40d830685f3206c17c4435903610d2109c81b042511b640d846c9743206c7244b9190363eaa08cc81b023111ae40d846a970f206c66e472f90361cba5b6c81b20a12d3640d8c829677206c8094b0b903640fa57ac81b1bd52b7640d904e95b7206c8104ad990364032551c81b20090ab640d82ac902b206c40a4a919036319a20fc81b083d2a1640d8b6c948f206c7d14a1f90363e92070c81b01c100d640d8034943b206c7bf49a9835e0b8a4d0c4ed09f22dda4c4c3111015261e2ef85d316f51e7e27d84f912f118560f58db48c27169433883650d42184c30a879f1d0925fe2f48cb692b713e41b282d50c2618543cf8e348d431a847534949815e223c0cb83d72061238e2f085d3152908de276823691472ccc2d28b3691372bb42d28aee911313b477d48878c861982413c6a1104d22162ed85df174921ce40d812f206d213e086814e908b0ec4773436786860d9a417c4770d591ff60fd85e70ff920862f286a2903720842f7881a8f2b1e5415e4811826631fc318911890073f3c456415b8626056a3e9c3310d011c6e2f2871a8f5704dc15e47958c62127a3bec5d11f351de63188c7e8ed702bc2f482628eab175c4174753817601d216ac5df05a91d0609985c522311cae2e98cbe8df713c486a46f786220c4c4ad46d98db237247b48f6e8deb017c38a46e586220c4c4a446d99cce0ecc6e2411d823a3e42369c3fd0ef11b464d4851b1341119e21784668d6b1ad470880ef1c091ad607380e91e3d1ace3598d0d1c9e29aa359ca7919de28921b4c401008a0eb41a181b70e820da230dc08b1a4d077e0ef91948b8f18dc31c8bfa89670234044808f1c01122e7bf849e887341b425943f38bd208221f3c987132626244c58754869f10bc303845e85f713e43b5426f882e2d5a133c4f51fb9087e6228515183907360e6826f043d09366b28da2848f055c2e342239006264427b8bd2822f1ea459d851e81e3068416280f1022d088604586b2840f3ad46fa82391d71076e03180651cb507461b08f4082eb13f427c897a82833dcc27d84f91325046e18a8a8480db10bc776400d85720a8c801869f03a241ec71e8e7100c6003408d8f1f20060afc15c834f03b60a8c119824d0fa63c0474f808d04ce066c17a8dab040e03ac0a0848b05f63b6c0368e870af605d48a784391e8505d685d82210b963d243978f431e7a10e456c414181d6099c79a900f1db6442c36c411b801a074489482be801b0afc71e8e11008239c408381d120f6003411982b9054605ec74f818102363c7c07383e68237074483d800d05720a8c0bd8e9f200608cc7388255048e088c1f98f011db60ccc2458f34801b38f470880411ce2041c0e8811b1e3e003476d83f306663cd40a086db205e049c0c08e9f034e05d21f9c0d5040d046e0e8907b050e046c0ec8cf707e6032c06d81c50d1a0cfa0bac1750571046e7088e3d03a241ec780861b03023a7c0bd811b0571186e11c80e71c7a0104738810707cf027435f86d5024e01bc103434f83a2015c7ce41d187ce074203cc3b100f1074630d820705720a8c15f8631200605fc71e81c103760534738810703a23a7c0c38e110082049c36886d5069e41a435f86b507ce36ac36980e50dea1e4c04e8f35046644ac37284a12232132a1f3c06f057d074615f81d100de36aa0e8ce3d020e0afc801817f0076049c368834f20d205f435a86f51e6a07441f38edb21fe3c0237ac3331e3e1b648078eda8dcb076c02f81ff1e8615b41db8f508da738446d580e51c7a01040bf83ab0d3e36ac71e8e71040e041c369461b8572400c151869e8c2f023413390aa8207040c23840798f5a00fc03c46098f56328c85f45138a262f6c2f18aca8a2717842ef8aa28a1f1784210c5df13a90f067f0875307810fee31b85d921a90c06396877f0602186c7c7427190221f0a0c1c4530c19056e31a81650306108437b86f50df61f14372877d0e561e547fb87e902b6057480485330c2a185c30483bf01da144c28784e506020c0c04783fb04e10e3e00d838e89c313845e2481f8302000a408c76d1a5d200e27a84fd13751f8658d85d316491f7e3ef89210ba624a23efc5d90ba2247a0f2c6250c56)) (q (ReplayFast.packedGroup 6 0xc54188897098eb24b418a89ce98cf3f3414f8c668f5700cc018802103fe1eaa635c1330e820ae4630c37f06da2b6a5e5c2b7057e04bc56d487390e60af25e2c87315b60ae2133c267145613dc49948d789f613e44c6487190e2235a5d8c2b717620ae25d7c0db04562eba5d8c32d22a12eb61508bac975f0c9463e4b9ba04a26e25c1c98b17052e5651784fd12812bfe5d89099147116a62d485a28ed30a6c3b44aef8c82190c57f4571825a15c250ccaef04b920e60fb8a1c8b57070426845a98c2620e42d58a1902b6165c2d484b7172a27f453a8a31118a293426f8a5897332e644c884ef13612e6627e84f117952e562a58b949073165c2d48fe51072035c2cb85a91432152c5ca85ab0c6a298c51889e51772338a41cc5ab0b2e16a450c854b172a2a7c0ad89fd14c628c44f28a1309ea20e25bec375054222122d4c5ab0b5229aa3a5c74b1b7a36ec1dc8dc2876f369c6d583b71e852bc627e84f115e128662cb8b9b1fca2df450c8b7d0b5629025becb7d038219742694b7d82b62df454b89d313d624c43218b9896fb2ebc0e085ab16fa2ebc06b8597173616ac5e2815b185727944fe883914252ebe2d58baf17bf13ec27689b0975f165c5cd85ab175e2f162e78f7b1b512ebe2d58baf1773250c18a89e4975f16ac0ad883713f92a5e5dc8baf0bae2a5a5dcc5d10bba2a525d9c4fb09f226425d8c4fb09e624ea272c29b09c92e9e06d83251e192e965308a1112820c0452b4b9f86260c444954b9b8cba1aca5ccc31521cd2e5e2cb8d6686e713fc268426186e644fa07ac26104ba03d40594acd822204da538c5db0b3e2dca2edcacd14e117562ea859f218e29d22eac5db18ba17545ef4b95870644fa5c9c0cd01612b362e885dd15992e4649485d711a5176e2e885db17b92e3e4a1859f127d2e2e7148a45214e28a25c4ca3d0b3e29025c1ca2709fa24d2486c5e7121915d63f785970aea0b4c576c54d15d9056e0ad8b819a6e17bc2cf8a6e96ff2df42cf8a5f09e628f25becc7714c52dce7be89e494e331742eb8ace8b47168c32e8e528b4716ac2d18a7092f325e42ba4b399812285a0adc5971cb2056a59bc10108dd2cd61c184d29667281418889d687d722141f548a3910a127a2b8c59721221fbc2b8862d0c4e18844514b2d8b2e3f924bec97d00492bbe7c0825e95db153c44245558aaa0442574c033004207fa573c4fd17712b967f98c2a952733d416f4a7b853a0bac86790f905c1286e86782c303fd280614e912e935343e44d0c2cf05c9265627684f91451260e277899492fb0ba43d0497b9e6642ca4bcc06f07a90dee185837b015a3cda20fc021083d0b3e14e82cf22b6053a442c135110925a615289a902a9257631e84eb0a223f8a451c71f093d056e451865d02b612f4359415b8cba228c0ad85a50d66298c25c8a410c7a056c2d28ff10a222962451c65d14da056c2d288a30cba1acc47a815b0b4a195c4ae8a13054a0c8c7c681af225d25760ad85a5149a11dc45188c50382250c18982351293174c53a48f589862902451c15b0b4a228c52648e385d64382451c15b0b4a298c44dcf890f961d5c8718a588bff284c2c589e482b71974359815b097a17fa442c12d00691c1623b82348bff292432e86b3110a056c49e88c10bfe1c12444c67d13bd22160e0815a8e0b130c51d415b94ba210432e86b302b612e45fc863d1fe2144461b415b9082056c60e82eb043e43843828bf89083294c275863d0a22180c7f1415b85d6056c888879f8cae0a941918f0b1f19056e52e893d0f3e2d9c27b90db024224840ad8c368f3f24f427b86350f3e283486a87c319151f9608682e48e871d0c82f47d7865203823cfc5d114d11ce62428b908c27184c51146a5821e04da30ecc6112f225f20bac79f02ea2dca309c5ef14410c06189831d1da214440b283010fc918160d590110389167618a88168b170c4440b45598e72144428d8b8889b314446aa44d5827e146c3524237846e289213ac16509e2351a11bc6b313d608dc500827509aa23e418e87e902921f045c78f8b096e2e7c7688b9689ab190c26c85d90cbe19843e1872d063a37bc2f790fd09aa2e5226cc6b315d20c7447a81490fd22e2c3e084b71f162e6c7688b9284eb08dc13a8ba51402288c18e85a50fd237bc2f787c11f162e54768851b173a12dc5c64275846e2ba44208ad71136162c31e83110a0a29ec0998c5506ba33ac57542378ab208dc5778b39130a0c741898604846f1acc13a8559046e167430986430c3a0a6c33087e9063a1f0c3968bc512f617645c184d9172d18765998ced166d09d62ac827511461f5c189898284eb156413a8313130617bc4c042758ab2162c321865f0f861db45968969166209d4470458b95ae0c4c4ae45598d6616742c58559170a2e9c5d98aef16722e6432385d9053611e4276870b0c3a15145d845598b16156226cc4d91bdd184e5768ae913422a4a2acc59d0c26190c32f888511120c74321865f0f861cb42ce8bc50ab22e0c5be8cc109aa3bea2acc29b0c86167466084d9172e17bc5ca44d98cbe1f0c3b68e2909da13642ac8f2691132cb459b8889166122163e1877f0eda2dfc5c984ed08f234bc7148f27110a04841ae894911c5184e2ce8aed15d2268477d458b8b162ecc2f78bb08b171fa45d287c30c262b9450d858b1706) (ReplayFast.packedGroup 6 0x426c4584add83f60df451e4ad9945e426c52b4ac98a963fa2554c7411a8a0dd44fb48bb9a5e30da098c8bb053e3f3483d900b03fa1a92095c13102562d32553cd7515ea004a37ac91302661bd43a041e583ca097254ec4f71e4d2a3e02a86a493a327444df4a8b8aaa04da544cb650d422cfa538cc51073a2e8a52fcd290bce15cc317905b161529562eb9130949332746c98aed1c0d28f6419843501c618bc03943eb9a52179c848908d0af20e241f542cd8c620b321a7c0ef069d06ce07281b293e327c441ccd4510711e966a28c6a84c3153413045c78c6a171a349c4810f49183e0308692893b03ac24e428b8c1e0a2a503c29d22b101b6136806c89cf0ed4273456187fa1582292c1a10a4901ae822806a870b34a41c244359a5210d24fbcadd17951f863f085d90ba22c624b5c315154d253602e87b082372534189811a929b25ac188894c93eb43ac84a815092e727d418a831112e527d6546831312ad1cae2a2872a93e3351456c472b88ee42b439549d997ca031c5f649d180e2263c3508998936b19544cac62f0b291aa631882b10d5125be31786250b29137e26f898e92b301cc54e45d58baa2be2497cac518962c5409e8b6091eb3514408c81118c231fa45ccbf309ee266241ec1eb056a3fac2b1423b847612d2354c7a5059916a64ca8c428b3f258c2788b068aeb3ee42ba42cd854222141668ada8aeb40ac5f94571863a1b82291cbe5027e241a26fc4f109fa2f2208ed025173613f45e840718b52137c2918071023a179c2cb81fb0ae615e4317835d06fa329c0908575151615c45c4457582b6167c4fc8a3d0ae3190c2b8411d8a462cb4038cb8111ea070447a815b0b52148c5cb84df0ce2165c06b8575166604447c187c30eda01c40fb8bb70d520af2038c07111e904464f48311139d01c62d484df0a4615d406b8b3302b62c0c5cb90330a961fbc2cb8bc7125e20f408e803502222ecc03887c10eee22e418888b7139e276482a89da917322e44f48a0920aa281a08ed0330a963e1408e492fa0660d745c587470f962eca47ac4df106e056c2d48523172e23d426188bb2016057c4608c750c8640cc7fb87c30efe24bc18a88b71dc6276a497c93312822fa449c48f58b52148c2cb865d0aea2f1c26648c1926a0c544eb4837973e24bc18a89d08aeb2c0c819854b0fde165c1be90a10aea19fc0fb8a1d0916221408ec97906b5044633f86770c66044408e45718ce23242291c5710a4616a40e088c5128612f45268f890f861db43fc88f48ae3148c0e085a50a46137c33885a9106e190c49e88c10ae228ec0928ff70f861db465d84bd149115c62d484c30a47148c2b88a8a929326d418a8ac0908321044b7831515112106188831312a5148e2b88a630a4629622b8c5a510822972291c6431fee1f2c3ab8cac89f313e44ba831112b113e61898315151d137e0ad84df0ae2167c4fc815b0b5215c426f89490b3e148c4fa84c3206627bc4f684f9097a27c24bcc54b20b225e24fac9490b5215c42cf852309be056c31a89f513f240cc56489ec9293137c2b888378b4a056c4fb44df9292137c2b885a5106e3c5c52e499589ee26fa4b8ca5d09ee24f24a4c5a90986252426f85710b4a20dc51d85a509e629724a4c4df0ae220dc2d28a3b09f622760e0893c906f137c32185710b4a44d453444df906e16a444e84b906fa40cc2b8859f0a46137c3f7883904ce056c4f848bb83ee2eb241bc5a9113a40cc26f87710b5215c42cf8523106d22762b8859f0b52148c26f8a5f0c861fbc538880b06fa13dc41c8b8e8a471744537903315cd137e29185a9098615c42d48837113a40cc25e8995146a22ec51f8a2709be28da44ec59f171213b452a45d598022aa409e8b468ae316a40ad85d5097225c444e85710baa14142d487ef026625245ec8ac7176b0ddc62a4949976a298c40584eb14b122763f785710baa16a41be88398266204488c81fd107120064508c79113917562b885d514822a2c3218bb514c613cc7c188011016173c5638949015e320423c8c3690032a2c3218bd9100228c25dac1c10ae12dfe1298cc68bab18f42d485d52066148c4058a3109f229022eacb891516190c29185d514e32dfc40545d59516190c2d485970a46202c27c8a3106f244fc2f286270d4515c65da85d50b520df42ba81f703fa1fbc50e84c30ae2056c25c89710a46202a2b8c4e9044617942b845d5976a148c2d4863d0baa2e3c81982251015175631e8bb50a4617548738b888bab2ed429185a9206608946a045238b52165c63b85d514e207ec2914c77a0663f9454f4bb592862ed463b84c30b5131de54586430b52298c27b8f8310161f2c4a487570972087c80449a592ea05244d246ab88f6146c3554c138b9e1ef45ec4bb58c7a250c52084fb1016252453549f18c6a1a6c3e28f891016190c4f84bb39f123e0c4f84b0383fa0b2a4c5ccbb18390f9e4c583e709fa13c45da4aef95de24cc277893895df13f42788a289307260c4cc84f9131d260e27d84fd17750f9e338898b13060f9a112cbb304492b9e2e890ca95cb0c4c13a4a8b82b627f24b8c6410c862c0a112cbbd09fa266a0b8cc0715c9038673c8c7d02e2089407048d791ae25c24cbc63f15dd081610285111825166e506859b141d25c657389968ae315c424f495592e225541898a8a92e3))) (q (q (ReplayFast.packedGroup 6 0x5ce17881730c9e1fb4041807d076614a603d829f20f6154c2d043b38c9e0bc43f685ad0766181486790db05860a741938329083e07cc0968fcb110a08c429480970fe23822101cc9904050ece17883b30ffa18121d9d0cf053a0ca44d441738d160bc40b983850b6e1af430f8625056e0ae4190849909363ebc23487850372298c1d985151e8905ce30682f102e60a7c7e6907b0f0e2e9c1ee460d85e2433c14e8653064e0ca468389a082e7408c4fa81730c1a22d448e88e90602245a2a9c62f0aa2154c334c885057118360b9813f1cba39b41ce860c82e72b7c590817314fd183684b8ace8227044c26745a997ce04fc57d41138bde044a1b1c4fb024a0d8a089c11314990d8e1b18e951091044e4a18113148223143fc81250eea1ba42d44083a1a2020c15f45a982b204fc4fe45a78bd238da101cc170a36080a1e0cd51075a36921afc0df21ad0bbe177860c826304c41e04355856e0ae402d8fb2861b41ec7e6829f07ba169c63342fd86fa16bc58190a1176e19fc15a8b06826329dc26084c70992044c0988929189627245928c2718021454695413185e216c418682f10b62130426484c706aa0bf45738131147e17c42ed86ac85fb28fc31c88b902261a2c178870505fa0cfc07f81c5034e39e41af86ac85fb28fc31c88b902260c6433482fd06bf0d7c092890f11ba239c32485a885fb0bc408989f5053e3f3483d832500b604dc0878e51038a040446189fb149604fc17e4669924a049433447058bb21f7c3f08c1b180e34aa1afc35f142119a64218c2086bf0d7c33446ad924a30845b583130e0919a627d83130d5916a618987068b4f093c187455d98122dea1e0c0c314ed0bfe1c285bc8187030c53a42d19faa3bfa061c2f101860b443f68e5e85a3218c17f82f105a2433c86d82c3053a020c24a812d00fa2bc42f88ba885a326041688b9d09ee23dc178868b09762e344fa8aeb027e332c666873d1faa3bfc738903d16f6140c4bf8a95062a3daa061c2f10d160bfc25d82d10186433c86d82c3053a194c6a58083092a04b424c807d1f921a0439e856b143608cc7d785b7023a2bc474b878f1125030e178868b05fe12ec16889f501861fb4334861f0c4a0adc15c849909361a043c4830d0aba0f042d484f70b4e246c5898c65182915767d7855c87830bc434586690c4a0adc17f82b90c3e04b439e87ed07821e1c5d381768f1317942aec32108d215743c2cf511b560ef479e43c185e212ec4fa82d107811cf660983850f0903664a083131421030e178868b05fe12ec4fa82d10186036480c873c81b31f842ec8c130fbe036460d473d8186199417f82f10e7a16dc3c4866b00f60a7c83d807318bd1e2606182d105fe12ec44089b916be0c4c3c4488185fe1cf411982f1097627d4168878f88aa165c0dc8fd51c8614cc77f878b0f1e3d3c7388dab0efe1a9c03181a30c1a10ec075826d1102406a39ec0c305e20bfc25d82d10e7a1ff614f8fcd20f61e1c5d3812d02ed1cf64b987891faa3bfc39e4789988626e45af8c150c6e1aac617473d88aa34ec77b40c38cca0bc434582ff097627d416885ad0e7a0e14721807d0f0a0f0427480c302391e162e787bd153d0e1665c849b07091cf6335829f1f9a41ec2b385a1892a18ca1e0c97303720f0469f8ccb1a6a128c52542ff947e0b4434582f120ae0bfc2d687090b42397a384ccb903f61bce4a682be8b4318e445c813112e60f042ee895711a22a343c28abc87833bdc1aac5f118910bfe51082d10d160bc482b859714d222e42ec836306aa0f047e682ff03d61e222aec45508a22f421e0c55d062626e41e089ae8abb2d7c5ac83c18a221bca1aac6390e121cf41b1855d0c32345a168c2d114e90c362f889c485fb39c43038e6285a3131451f82f1097e0c3416884c513060bf41aa868b0b421ff43348a9f026225cc31283c10571168618682f1097e0b44262898305fa0d54345853b1c8601f46998681153e04c44b9856b057e0f0609086ad06bf11e423b8c0a86ab31445eb8c1b174629c42d0845106be0f0217ec5571f7a16dc1c583551e810b46262850105a217942fd82fd02f10b4634582f10b6e19a431282d117610c362628a3f05e21fb42d68a6905e21fb42d684c516020e2c2cb84bf022627d47de830d1f7a16b4262838b097e14f429b86671e7e2ccc5e1845117192cce2518f3896030bc43f685ad14d21764280863905e21fb42d684c5022612fc3458e4300fa3ebc5d8829f12e62ccc5b68b51160209d46054b6d88ee2ccc27d87051a2e0d8c47b4b33930231644d7411385e2433c86d829d0ca6281c6a580830a6a044c086807d14020b943198b2d8b0e3cb2247c365091d07d65f784f1133503de7038d930706140c2f290871e6e015c24581f50162033407b91531fcd2a6e54d84fd09de254254dc94b09e22a6a58ac93909da24d2585c93b09e22942578ccdb17422db2145c28b0cc125862f785f71641257e578895f09de258245cc8b909e613ec4dc4b0783ee122a336ccbb1785123e3cc876d0aba186424743579a5e38a4090835d06ad0f9e33683e695f3421c3ca838915452bb606591a495cf07ec6948cb9056e0dbc1c08ada91fb07cc17c4385870a34a40fd8a3d194e421c1c48ada85570aac11388b3861e06c41ee42cd859a0ae2458c8b1227213c447e48b19166) (ReplayFast.packedGroup 6 0x1ee4179843b1b621a1c6df443b8a4a0dc67aa8f21080a3d5a1a5c32f04160a2483c8b4b045e0fc43bd8277084e0d2c6d88dbf02ba0b1445c434b963e42ac85190ed06960b1488b434b9eb2145c7aa42ff9b660eb46db4295a0fa230a067c0cf0186020c17884d109fe0ad424f8f85219a05ce04182f109a204ee29e86d8819f020c17880c30b7a1ba42684083819e020a098c8d1123a114447f408385fe433c15f80c3026208fc15b813b16fa020c27f862b0bf604d4150838f06e217aa09dc0830a7a0e54061808305fe1a340b98fcd057e14f409890fb067e131486785bd14920d7c1f88b3905fe433c041868d02e60cfc7e680c3056e14dc09884c50b7616f452482bf0f7218ac1af83f10af6165c87d82a1045e1dec18c853d0a5213fc2fd85cf05321ad41a586ad0c6a18f441b8845052a197c33087cd1cd61fd470487c30f8a22c409d843b1c4d05ce041853d072a04c404182ff219e3f340e1829701be030c15b8537057e0ccc31582e70a7a1314150822f0b7a29241f884cf0aba146c6298172899f04c404182ff1f9a030c15b84c50b7a29242cb862b09fe17ec2e784cf09f22e647938a78899f04c404182ff1f9a030c15b84c50b7a29242cb862b050e13fc2fd85cf0d5a33a422885ef09be133a294c08305fe0adc318862b0c4a433c3468499a24a449c19f4385916e3622105cebd0eea082a17fc0c30262020c17f805f09fe126c86d82b9047e18ac56d82cd0bf60dd42f5423f80f608fa17fc38505fe0e521dcc7b31a260cfa1c2c53d01050bfe0618083098a04c427f85c521f614f42de85570ad616ec2fd857b0d8e1b2c1cc83690d910a5660489ec841735f46bc41318186082c86782b71f9a0afc3158131052a1a3427f8d330b6e224c11b849b0a7a0ee214ac38509a216dc44941318186082c15f82b7054218ac7e690cf01061a347ca84c505fe163409883c504b504c631786250de21642041c4d10cba030c0418130849f25fc2de420b8416093c0fd80c30a7a0a542db83958db2184a14ac5b7098a126c29e90db20f606e411b420b849e07e40f981fb018616dc1058097071e0d4414a85e908d20c3636c90cc8417093c0fd85b7072a030c26882951a96082c0d5830d0c090a5626882950c3e1af21cac0c303f6093c2db825505d20a5626886bd196e1894634424f8186093c14a81f903e6025c1c78031143a131434681fb05fe1acc03f846b0fe6163a14ac24f018607cc0fc8097071e0d441ca912905290e5606181f303f2025c1c783510a5219dc10581ab0cfe193a1c7cadb0cd10a560f9829521b60ae4378896e852b0a5412a81f3012e22141c7846909a2126465b86c90d8e1b2c83783ad0ab21b3a1c7c5030e4d093e0fd80c3049e0e3c262849b0b7a2de21c7c7f7049e0e542f4867b018619dc0fc81fb220207cc1c78a1d08d61fcc2a98f6509a12346227845512050e560f980c311a21a341ca833f0c56412c15c80910e520dc4442424f8fee07e40fd80c311b219dc33f824f041606ac32780c30cfe171410581ab0cee131429e85bd0d660c3446d45c58b8a127a46dc12d092a236c1dc823691b711ac36c8e7710c5193e0fc81f3038a03142a98c55143a0acc319864f09a123663fb81f30186236434684ff072a0cfc28e904b01e641cc50c853d083523663fb88d183e614a606184d10d16193c19f87e11faa06ac542825f209614a483947f783f6030c12a87f70fda1acc03f839509a1232e28184228fef07ec88386ad8d5a04c22bfd17502720394708451b95c62cac28d87f68afb15fc2be8ed68a372ddc28d8b749173236428d88da83c71a2c7b281e30de20cfa45bced7076a3b6a457c6d9046d0c7e47c88cb115e238447d85dd063d224e17891410d790d8e1b188b68f570ac402e87ab07210d8e4ef89e312560d8c4eb471f80b63f24319871f0a9a07fa440c56d0ff908f67568df9047a3b223c3cba513f51e163c2878690a3265c330484980e229da267c9731e4d044e49485dd11a1030e08980c3099d21166048a2e9087302457947fd9a3e0e423f9d13b201e0cfa3f8d13b201e160a20bc031004204da0f2c0e30bce07942fd426f906e3c9a0f2c29300b2105c137913710a2032c0f247e18196036c0e247a1906e19823c7c0ff0f1346d40e247879b22362c1d68d8c8f0b1e141dd83b51dc91e164228eea800300ec01c80008e9735a46b783ad1ad51b663a586d88eeb0eec1d88e808e7b1e8419f471d80ba017c15f43bd877a0eec1df8e1a877b38941de8e188e0f181419f45cb9b8e172c6cc42ef88aa0bba382c2eb00f61fca1cec8c7149e27fc1ce813f1d050e76527839d14e51ba627f82b50ad6127c31485fa8d5b044c04185a08c1b196c8544247876a3cbc7228e211d063d7c13582468643434419090810f2916862f78a7887731e142d083bf077236922d0cdaf07763d021dbcc1f0a3630e20dcc3b703710f0638e83c11afe36aa166c49b06e20b321d9c2eb154632943f941739e92172c78040cfa1a20c8415f4083898a05cc26282f117561a2c32780cf05e2020c5d541738bde05ca067c33f01fe071406781a90aa628048928f648107193c3f6808300fa14a430290db053a0ca416782e5092a161c0f141b99b5e3d441da8f4682e706e40b98a4c83731a2c178833f1faa06e407f810300d2080c6d68d391e9d)) (q (ReplayFast.packedGroup 6 0x3be359833b065e1f841688dff09a6017c3de85030bd21064206832d18f61b3434f887d0966071c25581db046e05ec6a48b4b089603bc000910d048e3bcc7988e8902ae1272077cdb91b4237242e58d991b0203bc0e7411b9942208426940078006003c15a82f105d6083c34881fd03f615b42b581c90c52187c33c832f000e00c48388b931e6d001e34f915f1bfd000e1078007096e0cbc00181c3023619dc31388350049046e00781c303f607dc0fe8003000e083c157870505e205cc29e853b0bf615bc36c811a83db1acc03f41c3841e001c25b838b00060e5429e80068007003c00381c31f020cbc15a869103f607243358e93069a1b141cd8123073241fc0c080030d850726007869103ee07f410782af0e0a05cc39a400785e2001c269417583ee05ce2a5813a800f05cc00782f1065e0cec7ea85fd0392001c0fd811b0db215bc89184970d01001e0e4800f05d61f847488fd50bfa0cbc0b982b505e2001c07891010d3e05d20f2ce4b01e1072600782eb0fc23a440b9858e82eb0dcc866417385e2134c007869103fa15b42b381f7056a0abc38282f1041e122c33c8fe90b7504ee77787390069046e51285a3027503c62dc84690729003e10783070d1a03c400785011042179452488690c52187c313862b175a15dc15e8387026e043411d802520e60e82007c0f1060e0bc4107811b001e12dc15e8ca505a62eb431586250c5e079454f822f101e0c8442480710b41003e078811b060e0bc410784b7175a3f7c2bc8bb70b9e179c5c183c502ba08bc00785a30b99003e007826e82370c1c17882eb041e16ec32a811b057a18c40b9411b81e20bc418385bb0a96083c32a84b7175a165c175812105623f7c2bb915d0b9e19dc3198acd08ea01540ae822f0a7a07b40ba89eb0392046c4c28441046a2e1208dcf270c86346c08d41ed8512358c10383bb076a3c9478481ed1d81081e6b18d9f1b2e07b410341c991aa23bc47d86431a3503c618382eb041e03c415e86310c4a05ce151869f22bd03c61078307096e0bc42de86b300fe1a340788f950f5614f487d86b30b7a184c1b18173077a07241dd8ec304863ca20e4cec704863cc20b9cd871b42090c6b840f185e216f4359830705d6083c25084b7071605cc15e82a3065e1a7c07890ff06c20d02078c38b06c237047618e7f1dd239047ad81c902ae03c20b9c20f060e12dc1c582f10b7a0bac29e88af065e05ca1a0cdc11d863ca40f68f0e84df09bc4f3430785e20c1c1a08a4909a50d06183870505e20d041d9c2bd0d52134a1a0c34105e246f21a0c2f105a20d02183c70505e20bac18382bd194a0a8c15084d3023208dc1978fd50d3e17040f4839d8b7a1acc1b9c3711b923d8c7988e471d12135c779411982322be21b8c371089e1154518437194c6114451543078e0a0bc410782b11faa17f426991bd106604d41a083070b76367433b8c62868316f41ca4321801e0a264f38a9b04dd083e021820f05e20a2419081c109950c866a282cd0e810a2602181c10086083c34582f109961414099874112262aa45fd82b9220218ac34081bf0e023012107c5ab0085082e283833b1f5d030e23483e91dfd020e28285070715010e061808305e2010c1b9832083d31f84107417387b239e20aec29f02a3402c5d783dc82772a5c09d40438086184a09dca1713a6289449884fd019f0c547934043818605cc02181f7019e1804281808305e216f4359807f092610ec7e485cf06e1033e06780438186020c0b98033003e0ecc24d808305e2134409d808305e216f435680c3149205cc00f85bb22ba02e46ce86770b9e15ec2b2859700660ecc175802f05421344854863b0b1207a419b865f0f961b9c090815105120bcc29e81510f0a082c292829502ba010c19783408513197c3e586e70f8a1f0c31a8121106e408c3308ad912be22c429e8289008605720b9c1730c250e2647c88ed08a623ca0b9c0c3073a020c382817300be287424b840505e20e24359807f0876173c15781ff0bd225641b8c63b0d5a197c3e18799107a0dc20a4cb6712422c6c0a48c1c86e30dc4534439d8186020c0b9840505e20e24359807f093610ec15e82eb106605441ae82f11ace0e7426789970cbd133e2e787c30f3213146ca884714dd1316533846794d617b45344389871201c4356438982e6030c041837507121c1444283b30ade101403f843b81060bc406184d1092e17ea202c70505e216f41c4856d06ea22141d943b18762250a183c2d3026a0c1a0b9c1730c250ec631a8a590df6284a17fc4fd0b3905ce17f817286e317bc535434b8c62120444282bc863f0c7414d84d485ff030c067883301061c1417882eb0b2e16f42dd8d9d149245742b285cf0cee19fc57c813505622874319863b05fe289426881bd02ee0c7a144c2890696362c6d882c51aed0d2e1a0834b1cfa399473d84051cad0d2e0d082c51d9e37ec773808908cd0d061b88ee0863f197c3e0877720f21874330831f0dca2b5c597864516610bfe04182f10b76030c38285bd019e367433f8af9056219dc2b28135143a18cc2c4863b09a220cc442835b1492457405c81210af6165c17581510d5a197c3e586e70a7a1e141058337065e14dc1a080430e960bfc0ae82c510e1010e3c283b10776387c6cf8ec50086225a1a0c32f02a2082c1a081210696) (ReplayFast.packedGroup 6 0x36002820f0016001c00181750ca2003c0198031004212142db8ba103c5002e002820f0016006c0168d450722059a005c0050006002c5fd84d28017000c0028007001e002c006400f979607cc0fc8bc4801b000c00281bf046e001c0198031004200344188aa705ae037c118400d8b7a03c2005c007000a000c19e84d3122609543f14007800e08fc002800313ee15341078a1f1552002c14f86330ca2134a005c007047e001400189f70a9a083c50f80ef0d161944319800b067e06ec070835f0101002e002800701de1a2c70b8469041e000c0ba85970b5a08fc50f8651218627dc0108033155205fc143908307be073c15f856b0ada2dfc65b81bb01c20ccc0c48527153e0fc40e8800b0392003a005c00d1086009c2888e13037236b47508f030072002a0e7c00701de0014001868b1c2e083c0ba85ad198a15a40e741c98ee2072460482ef0a2228a20e8cc091455073e23483c12199072652c8a41080628c2077c0050006001c55484d2801b30245e44007800a000c00382b90266083c0e480050006001c15c812f02520adc11f820f0b7a1a2c2db87f301dd001e001820f001a001c0e4c17509a5001e0038003041e16f42db868b067e07844da40818c4a18c429384b4801f30240404007847e001c006913b000a000c107800f057204a409784d302ea03bc2db41758ca21af2007c00722761894317829f0566040c5ed800e81032cac57188ed063a0934734400f8006003c2de8f650b6d003e35e88ae801b001400186f4800f000c00282b70c4a18c4489820f09a61af400389b50b6d0016001800d0c560adc15c805b000a083c25b861f0c523ecc8af400d800a000c107800d0cb20a7425b8a0706aa121c8af400d800a1a34001820f097e00340408f9503f616f435984b7001d02060028003041e06f40708081057218c4312915e8103000c002823f001a083c159805b010220840ba84b71fbe14f425f85bb0619020625b8bb0801f0e2c0e8400d80060afc15b86250c62001410786df22bd0016001807d0006083c007865109761af400290db05860a7429a8acd06aa423c59682e4800b000c107800f0ca21af425d80050e12003438e88810de50036001800f0d16001410784bb0e121fbc50f800d0bca194435e8cb30ace073c31940058006003c10780050ca2201a002c003041e003c32886bd097600342d681db0bd2079415c82b70a5614d40fc8081027600142a88fc705a2072422441e5801e000c10786510d1618c424c89b483b7194435e85ad0d1612ec5d881cf853e1e3c38340818122348404b80c501a6020420e41c981e610720e1c6f7088225da0b9c9c318722da45728b1c82070f7c081400f89a61fbc001800d001e184c2dd82d1059a1b62007c503041e11fc32a800f1f9205cc2de8d6705723fa409a855303fe17a4690417399420acc564400f856e29240b9400d8006083c00690cf21b60b0c14e8659001e1a2c25d8d4b159a0d5417285870771003e234800d0386436c2dd800f2199070e107800d21b6000c269829d08d2212c56485530b7a003c43185ef10c906e67388f35058a3b6a0bdc46906c20dc4333400d801a1a2c1078003097611a40dc81c3067e3f543f081ab150a0cac83d805b1fbe04dc018817a8387083c25d81c304aa07220e1c20f0ca21af425d81c30b6e15ac0e4c509196d070e34587f30ca21af425d85ad132a2ec20dcc003001a083c25d8469057e1ec4379802100aa3f540bdc3ef07822ce2007c00f0db105ce2de8d6681e311a40dc400d89a63f54234800301e20afc83d817303f608dc1b8800c82e7000c15c82a3057e08fc0b985bb03ca291c848867f210d05ce00182b91ace0ae415f820f08fe16f42b6849f0fe226d2078cc8701e20a8410788850c5e126c1f88be281e304b409a8003041e0adc0b981fb190e318c24d80f082e7000c15b812d026a083c11f8c630b7611a40f28a4706ea0c32077c65517421652070c6df078d020e478851111e5000e00181c101c2020c00182f1041e134c0998ca10d2207b2070c0830c3e18a4175820f023637f2041c0030382020c00182f101c22cd40b940e18006020c283870505e203848de80ef04160cb40bd8037083230120bdc00301060cec7d0416782ce134a041c337010505ce41c84d281c3083c001816702e5020e00181c101c2020c00182f102f615bc0e184d282f7020c00182f113e2134a0b9c2f109a50386001808310720bc40b9408380060bc4175820f02f6020c1c59101026612dc23480e103920cbc19d869f0d02073c12c8c04839f08dc2de838b096e04cc15e839d1ace3a2a0e4c00302f60e2c2f581c386761f8a070c00302f60e2c880820f096e11a409986010e0a0a7c6528b870e5e12bc221832f037e03820bdc00305e2083c0b381738382134a0b3c47f1ae5000e19b800282373c8c018830a81df46f41d9400f89363f7a003c27d02cd001632a813708da043425a400385e2083c00782b50006001c002866b0c4e3a4c1a686c507360cbc012812303da07ec650913f20fe32d4361881f07310016001800f056a0bc4107811b0676001c001800f055e1c14175820f01de075c7488e8703d2037c32a82831f2a0cb40ea800500ae454c29e841c81df0bc419d80070006003c15a82af05d6083c07784b71f2a14f4309817300be1b620b9c7fd0db1)))) (q (q (q (ReplayFast.packedGroup 6 0x3c64f789d7140a04f451f40e1a19e038414f8ca501e207920a0c5ef0be2312480489c481e303847e68ca5053e19ac11f865d106604d40018b4d05fa12e430640e1847e197403880051492000c81982d10c4e208441b8aff1e4e2dcc2f885da8173144438940858c7a1fa433087c301c2205c2104005800a082c021c4b90005001605c804302e600140e185c70a260504388874703c20a640e185c70a26050438887470ce60b1c44c82cb049a0c741648189120a021407841e192ee2d245a987f911d505ce02180b90006130c28981c302e618dc0f0417397aa1c443ab817312ee2d4c8138b62808702e40218141038600140018259045d010e021800481c3277c2f18a2c817302e410a82d30173001410580438c5e0a8c1508003102a15dc33f8631093e130c4428fd507e20d6a002c005008607d415e8281003a02e408690390006043c0908141038600c40f485af176e0d7418580e103c6079a070c0e1121107a60908141038607a20fac20b008720cc002c005057a07d413a813700860a0628985c70282070c34d876f05010b2e4848be70ae22bea140c945149e290c3fc88c680870b2c021427583ea0af4002813700062c0c10acb83111620dc6a041f5842a0b540e18513142a05ce1408173138626cc4b389a7132618dc18e8f4a82e722640b986370e161c940fa8b050d562c3a0fac29b063a09d40fa82c882e705cc58e8c39076e184418e816509c10b5610a82d3800620dc4458d410986099a10ac00500060bf415b420b953e18f40388b830f4107264d38b5306022c12002c1c905a6222c1338a6d000a3c9c10541c985a60af432d81c9026a2d34001837d0aee19dc3198215143a229c3f0822c85a70afc0e4c1c90415044e5c885d10225096e320868e81eb179c29a825b01ea41cc13d91a484b714d4486825b016641cc576425b84ba096c2f3805515150b462f282d10ae5035617a80d504bd073685e81cc85a33acc2dd42cda016064437641b1853e0c3c0d8881a858b35140998c5506fe0db447e8034857f130c00142378ee22a7c11b8071057e27844fc8311110d0afe15f89cf13ae276c4f1829b08f2217a15fc63f131108de50885ed141d04460388635057e0b1408889ed144e2754517829b046e0c443aa42c593c20c444284111932e18d416282cd13fa044417d42cd846e0a6c168831105990b464f2885f13c50b360388850858b28fc4eb89ef146e28d42a483db08f61da215fd05d14210ae62cd89e9141a190c158ca0514160b54501428996c21c4c4ba4287927a24ec49a895b12650a0e0fd8add0b760faa140c281136613bc4c9428189fa13c45e6427d8b5e3f92137cb61062626ea12cc5af1acd087603886350439094e4f18a6122622502126cb0512ce1fe446f424798361fe448f423b80e22a245a2423788f23212117c22f14ee29cc4ff8a15149e290c53c8549053611dc31c877c846b177c5de423180e60adc0f9838e845f08bc5828649164508be325864d184907a653c89e703d2290a115ca9d101613d44a541e183c230e45b48165138508563f08214843b29ac53a8a410e56293210dcb1509e213ec51b420b8386082c4f3420f94ba28ac51c8f110d41082e52d894509e2296c53b8945149e27fc50a84e5146507261f38a9f00e220dc428416782ce0722103ce9d0ba63aaa0facc0f027e24620f6c87b084507a62ee882f184a17b461441e79f8632ba0f2c53502a1078e31c89090c722fc460185a9177e0f6c66941e1988e30e460f89230f6e2c72098c131071100a679b8055005202c420d80cd1e2500f601e8fd883b7056c79341d18052106a0e7cbdf03e9072662285dd158100361a58632800f001c00641b986ee43720c8c0db045606c20c4cb6912462c743708c1e82f702bc1b583f282eb0db4442400b80162b542ec8aca82cf17842ec8ac4800f001c2ec88ce82372ffc77841178c4618841ad4103907e086c42c40f196a6079c55b40ef95061efc0aa40e1933a2d245558bbf17e216a404d81651bd1030e56983151395020656a83151399009e45d8bf880370c9473c400d800e234a005c5dd0bc2316a003c5dd0bc22482002c4f912e617b44aa40039d3600140e08007219e083c002800321c2002c2698d4b21b6003433a81290cb20a74161801b0b5a0ee419982e08037006c11981f304a6009c7e5833320e1009e1cc802706a20872013c6c90c4e12843638be3022e030c365401b87be2ba48a982e8801b19d40c7873c8017001c86d8121219e07ac1078659000a000c870829d0586002c0fd8703001a025c06280d3111e0b5c1e0885b10c2217439d8862801b001c14e820f000a000c87090cf001607ec0078dcb0b6e352c269400b800a001c86d820f0cb2000c87090cf0016134c3458d4b050215ac0c883348017001c16190cf001600ac0ff400b800e0b0c14e820f0cb2001400190db0252433c38f81d50c5a12b41724007800a070400180070c560adc00681fb001500361078003000a001c31582b90266134c0ba82b70cea1fcc2db86271eb9002e1078003000a001c31582b90cf2187c33a86770c5206ec070818f12fa1cf411d811b02061092003c0050006001c0058aa903f6179c15f84d3032232da005c003041e002c00280070d16361423484bb07160034013801b02e9009e04b80911812216a00dc38b02f5) (ReplayFast.packedGroup 6 0x7e40f98159010a18dc31e87e91f321f0c3e585410a8a078c3ab886d17a22f74335829f02763b2c5e1411d8aae00140f58085036a04743cd41b58aae2f62067c55702b205042ab8159010a033a08ec00503d63abc08e40cf9266099c4ea850f019d0566038800502b207e40f981eb0bbe02142a1863d0fd238cc3e585410a8a1d5c08e8941105606d4335829f00f607840f4813b0e1a07d20f4cc5d08a6257461d41e18cd60a7c0f981f900f607ac3f487c10eee150c6248b13123604ec60a8645185d06d65af914516dd05d628a899e82b3001404281eb0bbe18d431e87e91c661f0c2a28252810b05640a080030986056400281eb17b218f47cc86190a8a2eec4c780851201056603881590c86000c2ef800503d6150c719865f0a8215143e187990ac60d940ba879b036a130c0fc81f317fa266443a8313168a19ac14f813b13b106d600184c312d626620bac4c313050566001800503d6177c31e87e91c661f0c2a287990ac6130c1b28af682ab09c43f441418b4a28c2021c1b5008504462d7897881b300841bd408589f61a62021c2cf21d1009e0cd861a801b312c6138663187d00160388003004e001447a800d0bde0782006c027000a070400188f502b10016070802717b2433c0428005022217bc0708bd9010a047406c8f26800b009c04287e90006001414f807b194a07a44198073001a17bc08e804302822e84155834b02ea22141ad83f101ba0f740aa8319041e37ba0a0c7e9010a07a42f78043023a0a7c0a0820fa16614440638c1482831fa43e5875702810036002829f004e07a40398833194a048403d866b010a1fa43e587570f861e8c3cc90cf008607d442385f706ba082c5d088b30556003408bc07b0432089c639888507ae045a105cc2316420a1449341f5989627248138c2683d302140f2c1e10bde05665308a2f12b628fa042c00302b2130c0708bd90fd21f0c31e80850bde260c4e883fb047502163f487c30f3218d4112808503ca20ac5b7912d168d07964e4912d1335056600184c3219e329409087e90f961b9c3e1876d000618f40f285ef097a260c0ac86a10cd905664838af70a4605620f3c0c717c907963f487c10f8618f40708225000612f410e41e18c7a29043508a3082231fa43e08f8b0f8618d41118f2704de078486a8965022226c20f0cb5b0a220a220c1c63d16b62d1c4ba8ee311d102164c890d51681009e03890cf01c228b40428003004e23d400180e103c21fa43e587570306079c2f787130972087a013c0850fd21f047c580e1004e29ac2f781e483cf17bc622402781c21fa43e1876d194a048401385ef0f961d5c6218cad186907966218b1916ca044461a41e1938217bc4df418398861c3462b4085810a038451640858006130c0e0808500061fa43e1876d01c207840c181e50bde27020f2c82b141907860708ca50fd21f0c3b680030306048446b84bd0bde262c5fc418397ee26fc25e8246810b03845ec4005a19e01c40c181e50006021411f88110972197400281e10c7a18d43f487c303ce17840f4913112661fa43e186350bc244c4652812109ea3c9c4548c75050a24da0f4ca2b05fe24ea0f3c7e90f961d5c11f865d0006204400284b913ba079c4a590271531079e3f487cb0eae1f043bb82f300060eac2bd85df09ea08ac87781e71156251c4a78317027e14543a784a7095211f41d241e78fd21f2c3ab90270e1a2ad20f0c63d01c218d432f87c30f961d5c0f381e103d2166449e41e9931a409c5e041e19fb62f3c4a481e083cf2b044a99027156102160f281f50ee2038431e808503ce0c440f480d7056107d60f2877101c2277c0428311062a283406b893c83cb000c26181e483d31fa43e1863d170602142ce88c10d4224ca0f3c9d5104e275a0c1c0e10cba29b40f380e103d2000c11f881104ce222c3f480850f921a9c0fa8315127a24ec499893f0a8609040c18bb883eb1fa43e5875713c217dc25c8ac312ae409c55941e9857e079e070865d14da079431e80e1041e079c44587710fd21f0c31a81e92262162c14380d7057107a64ea86a113ad079e07084c483cb07043f487c50f860384445823f0cba18d40028b83194a3c9c09088c11772079424789330cfa27520f2c8891279078e08e898f21aa2cfa0f0c5e31e4d04ae316812b223106366618f8d1a2a3c1c16f411b83520b7a071c37d01c5044618e8ed081c716bc5db40e181c234a40778a5f0312038c07ac3c9000503be07085e7022228f465c80e30c4e18bc15e80f5031a13a403887e90f861db486780ef0242152c310862d0235063619c87d304c62a3c0aa411b82360d5c65d8a45096a142c0c68c9b1bdd03d603880e1022228f42f380e30c5a18842a5862f057a153c313829300aa10d435280f51042433c31e8ff70f961d5c08681e30a1612d40f041e382820a2466089611649078632e80e1022228f407186270c5e18842a5854f057a179c14980550d4a03d441084cc82230384694807106ba000c56e827d07020de41b782f902422e0c3f487c30eda124408d40e181c21e5c867811101c227c4038800304b20af409087e90f861cb43b680f11a5e05ca088d0cf01c2197411f818905a204420c4c62f0a9a153c439411181c227c403887e90f861cb40788a9f000605cc2768111097a08dc615417393e6295c4ed813d1411)) (q (ReplayFast.packedGroup 6 0xd441e786b1219206cc07a8ec880d301fc72a81a91bf203240288ed500a636241fe842900d101fe025817f1bf203240288ed500a6362401c8ecd01d2055c717805d00fe3b7c3f783bf19261ac486480bd07ca06cc7568ed91d920d4407ac1d9178901fe1e48d891bf2111476b838500fe164c2db83510af6158476c407f9d9a37e42b685691d5a098c5e9404b80a23b54766804b0c1603d476f404b80a23b540258edf079203242248edd085a014476a80531b123b346fc8445070a00e40748c9312621adc35c87210e6e040422d404b8192014476a80531b1201fc025410181360a4203fc3ab1d9a37e404484450192362401c8c930d72112439b81bf0ebe14b40e28199035615fc1358ed280d300e464986b1219203a404f839702fe074a028c0c900a20eac1dd80691b1101466fc80510202362408a823300fe147a08ac3331da610bc6c4806101d20224064822902fe1b5c35d8297236e099413d875d0342067472a8e8f022a077c541422986663b4c2178d8900c210040748089019208a43b1829704ca1d7400881a1033a3b7472a8e991d1d08a63ce852d0f1104060288d891d9a37e411d84010ece1eea028cdf90202014475682291dbe156c76b857d06d108ae74b8e5484530324464410181923eea07fc4dd1db503e617a8df8813b02241148233013a09e485b40cb86860e8c3a886b9079d032606580cd0192407a079c4a10f51032e0798ed70192032c06681011db63b745428df9045e3b6411f80c9019603340808edb150a37e404480f91b12018407f8ecd04561464036422f82023b6c07f8ecd0192032c0668a851bf203e46c4842d04560d1c1fe822f0da61afc35d90a30e7e42fc28683e0845f032c11740f39dba03cc6fc80f9048208dc76c424181f2362401c81011db610b4115839702023b6c066823f87ee100411f403d9b1200f4756423f8d823b5211dd0e5079d08de6c4803902023b6c216822b07fa0e5a117c233048608e47568c7b1d9108b63438ed284570eac0808edb070a3b5c1d690811da9089e7268ec8844b12c472a418985e216c400140d3948e03ba009c013031103162d980028027025c06280d30382004c447837908e106262f381fb031215dc1bc8002844714140998c54843f191c18e84d8843b14342e140d99d460a7486d82eb219e076406c90730cb22a4a10cc3231986086432c90db05d63454549421999860a9419182eb1a2a0b82094c2ed0ca6000c10a85b1098e04a210ac4c10005083e04687ce84172d3489f420399e2080a0b1c32305d6058a0fcc1fb01c107d61da8001800201d20f4c0d7045907961be883883c7179475941e180ae104c0ff41d1875a16020c8d0692082128c21b914b191d05de0c88177201505963118164837f3b5c21b8edc8207040c45241b59a2a3cb418441758a2205d20cbc5b31a95052e32c814a831b40244e6418396e617742e889e2823f195c08f417994ca25148138a4e82e70c8c0b1c79f031904a614e81292006058c0f987dc825f04bc51c84ed14a104be27586ee82530a74094817305760cb406dd05f0f66341c17180db029d04a614e87dd200604bc09481d520bd05ce29a816382c63cb43f2905e82c70b8c1708163109d046e08d816e82970aa40a5416f9fda388a0b2c62d0c621d0a0acc50303a2232a0a0c0910126141c0cb411f9f26043482f40f190ce406204ac0950122097a06cd0731d460b8205cc3231d1901fe8a183ce801b01c404281c100fe001407881f903e607ac001808501721e946a2850502660b141578a1d091612e40b7835d0c7a054c67585c9023e057c00640b983ca01fe04280f10fd21f2c3ab87c30f3207040018141037e01fc19d833d0ed620c40f581f303f202546da8bc500622a9c22285750a66298203fc0af0bd2141c6c2904b004a03647dd80b900fd05062838d4502662ed2078c085038203c2052c465014903c604280d70fd21f043bb87c30e5a1e6400180f1097223d40f58db5149605cc53088c320aa27ea078c08501ae1fa43e1872d01e2175449784f30bfd03c604280d70fd21f0c39680f10f8605040ac858b0bde28420acc4f30bde29820a0c5ef13c502e61e483cd1ae9021603880850c7a1fa43e187990f4605642f481651b6a33ac2f781eb06ba000c05c8503106612e48218795024204d40a0866b053e17dc45982ab0416221450e8117174221ec1ad414182ca000c05c84c309721fa43e185ef0ba618dc0a080cf04064354144414192ca269445a40b9810a05640b287e90f861e646da81eb0bd217bc3b6814102f219ac65286a30242060c5f780b917e9060e6978a5882f31fa43e185d30c6e073c86a8182828305040b2c1590fd21f2c3ab8085000625040b28179036a12e453080b9204e302a0dac63d036a078405c8bec83c31f9c52b41b5985e2fcc771891a82f302140ac89410f0e059600185e90fd21f0c31e85010d1a3e5428e8179098606d40b288e71dc62d120dacc3f16b22fb427d83fa82b306d40ac90f6836b278c0acc00302b2155c56387e90f8618dc18a9131222606d42f78a410986298a0dac7e90f86155c563863704a605642ab8ac70006130c3f487c3062a444c51f4159928205062f78942823b2c2c27b8ffc819f033c27584f11375033e61884f7136102162ab8159028200140f5811d0cde150c3388557019e) (ReplayFast.packedGroup 6 0x3b540228023026e016c75688a90ab607c40f7809b002e356201fc0631daa006c00183ab0046032476c8069021a1dcc6c483cd1dbe00fc09b805500b601b46fc403f80c63b5406480690ee6362401f8ed900060eac009817f00f237e43c980e507fe1f6203cc069021a455476e8ed90026062c74784db117901a672a80691db101b6756855b1aad01a60318ed50036004c07e8d891dae10c403c801b1dae12842518fc11db9018e00d83c30005017621f8d7a807b362400987ae807303241fb8401016637e200dcedb00060eac01180130192006c76a805d0796362476b8039089204dc7d98edd020a39542518803191d00e63f78edb1b1203b4009817f031e37e401c87930d62432404f83e507ee3b641a889f70725006e00d91331b11006e00980c900c203b484e86af20d205f401e8449038a3b740cc81a9034e06ac2168e551d1e006c769814302161bf4110831b11ca14340b6403d802605fc0c7803c809b41043d48ed6807b1f6c6fc402380463b6c24480c909363b5401e83f7009a01463428d88809b0134009803f213a1ac438b83671dad01361d68ed6807b126c76a80231db61224009803d07563b5c1a1805100c6362401f804d2139018e064868480a3126c76a8401078a37e201ec023007a3b6a026cd310d6100f600981308047004c064803d0936008c80e8edd01fa201404140238972008a021c0c90085008e00985210045010e21e846e807b0fdc24480131a1203f424d8d891daa00fc76b880506ce1ccc35c879300ea37e407581951d99008e4858edc8027010c6fc804d1b1200f476d80c90a7a004c0e2844903523b7472a800307560f0c76b81bf1daa128c0654013807a3b6c29e80431bf201346c4803901ca0324684817f00a211c423480df084e10f41fb85071dae3b6404f83470d7e1aec851873f00460f8c76f87f503d2004c1274051807a3b6c1e18ed51dae0d0c1e68edf0756010c6fc804d1b120f3c357904119ad013601e80fe808700f476d804300a202ac0268fc51b11013601e8edb00a2102c76c841507ee013402181871d1e063c7178109032605fc68481571caa027403f8335105a3b747698ecd0866136c13580eb0d290146026803d1db611a4021818f1c5e01446c481571caa013403f8edd00c60ccc1164063807a3b6c021818f1c5e01446c48ed707863b541a183cd1dbe0eac0ab8e55009a01fc0df81871d1e00ec04581091d9a03ac307857d1ab5014601e845d1db5013601e804b8a7a3b6a021c03d1db603241fa82f51b12018401e8edb08223b546848199034e06b40d581a91d1e3b747698e550116055c7178195078a3b341fb840b01d609ac76c834508661d94139403d809600f417a8d88807b00f402180c9009a14ec0e2404d807a012c68481ab035239540ab858305ce38ba01ec0431dae10ac025844501923424028852d00da01340318d89070a02ec03480c9008601440368063017602fc3468d090096013476b82331c6e104c12b8ecd221600f2036c04b05ea06a472a804b1a1236240ab853f1c5e0f147ca90fa80c7014429680431dae10ac0258445019234240de804d1b120e14076806300d343ec05b8f9d1c5e0fdc00e805902ae116476a8e550ece0d0c0a790a309420e8a031cd090192012c0218051037a01346c480ed0d1a3b5c2158067082638dc756825104ae01a2026c04d0b4e42d2028c04b05ea3b5c0648043038a06a472a81a71d1e022c0cc8067009611146848d89070a055c71783c505ce0fdc0368ecc80873b5c215806700961114684818f030e064c7178e8f00a236241c280ed02ae00ec72a81a900c6027403b8ed50686010c76980b5074612840a981650236127c26640b58116428c8c540438076010c25084e6813b067c76e807f8962148203bcd8901da022c6848077066a20b47698ecd04d645d203bc05901921c0420c8ead1a22332412880699d9a3edc7644063809601446c480ed030e3a3c0c98ed70856019c0648d090a6e14fc76e8681033e018c76a80590e02106466480b5007a3b3412890e50c2e3b22031c04b030e3a3c0c78e2f00a2362429b8edd033e14b401d8445070a04240458ed7068603b421580770272183c35c8d5b0e6e17cc22f405185ea012e6fc804b034e3a3c0d68edd1dae01fc222838500d2395425180631db2014476a8d8902ae38bc24d80dd0376105c8a9407f80a23b54029c0c900a5018e1fe86088097014476a804b00d239543758d8902ae38bc24d805d1a12018c29d81c1105a04dc3d8856f04aa0cb2031c04b067a01a472a80c900a23b543758d8902ae38bc1998ed30342018c6fc80e91a1207140bf8185198a3a3c085807f1dba10b43ad8ec904f6092c0f4407f81d202240648ed708561d6c764827b04263b6413c90b707c901a602581a900d2054c0a7809d00fe134429b8edd017a0b6c11640bd86663f5a03fc1a900fe054a04ec069009606a40a980511daa0f2476f815b0afa163c539807f866605ba034cdf900d2012c21780e91dae019c0d486dd1c5e01045418e8f030205340828031003a00bc1998ed3033a1d6c764827b055a0272034c14b0352012c199829d073d012e06480511daa014c2228385009605fc6fc80c900a23b540298d8900723b340348ead017a450c6494069809605fc6fc80c900a23b540298d891d9a017c0348ed9012e))) (q (q (ReplayFast.packedGroup 6 0x130c45f8027004617bc2f8890120662492011c4b9004617bc487402f854e2212011c63d00e2197c2fa85ef005e1f0c3bf800d0582008c48a402f8bde247a013c45309ea12e40388fd10bde1454487402390d644f4286847b089a115c013825a803b13f42f1869a803343ac2238e30802f3cdc0588f6102b100568c98585215e1d3a009c0091a6d00460628892801317c42f78a6e8003000400481a9002e0f1a004c01721b5000676b80c91caa004400084a31dba11240bf82f51bf2137400440019dae000476c83470862395400a801d0752004c36d89c70bee0f8a009c0011db23b5c72a8015003a42fc1d583470862004400b8e2f020e019c0478013019205140a1912b05823a3c76981611d5a011c00c83e30eb21a5c0e58c6d1d9100660008018803b005c71780011db20d1c21880130e921d344e38fcf07c605140a1912b05823a3c769801998da1fd2008ce551dae000476c80171c5e004c6c4803b003a004401790be8023007400b8e2f1b1200ec00a8e55020e000476c8ed7068e10c4033808f00260eac1c280111dba068c64780190db61b8c0e389c70ea20f8c1d487f50bf2338407580e51d9a37e41248aa0803b362400a8e551dae12842518edd035a14dc00e90850709007600b8e2f0076000476c8ed7068e10c4009816b1db603b403a86af0d72410439f8737220a0f8c2f6845a802b005c7178e55020e000476c8ed70862004c00e8edb00463b541ff8df908ba362440280151dba06b429c805d00921eb4017c74d0ea23f3c35c875320e9008e72a801d1db60fdc1e1887e803b0fdc0008ed907fa0fe46fc8ed500b21ca439181931d1e066c22280171c5e000476c8ed70862019c3758d89070a00ec03b401181923eb2000c0c9000237e4008843d0816008a008cedb1dae004c0088ed5005e362484e86b90e6e1abc82090e501da018401c80011bf206dc01f8e551d2e06bc00e8e8f011601040cf803c808310ac0088ed52156083c2f9826d1d92074476683f719fd00fe01c803f0026004476a802f1b1242743579069191e00f201fc0171c5e0414083822a8073004476a801300721abc84e802f1b1100e62508011009a3b52017c0f90003004476a80171c5e00bc25080011dae137476d800901d210043d4842b075a05fc0c090a31d1e1d9c2df8200800300bc04c8d8901ca362425080111daa005c71780131dae201400086af208241a43d680c1037e41d4112402f8022005c717803f1d1e060400484dd100a005c0088e2f007e3a3c0c0800909ba362476a8049002600bc1fb8038807f02240088ed5002e38bc00981af1caa041c0688edd034600fc59d82651dae06fc64784a30dc633843a880e501ce1eb46c48ecd075e03ec76f403f835e39540688edd002e38bc08380111daa004c76d8ed7075a10ac00acc8f09461b8c3a887ac8023005c7178013002a37e40088ed707da3b6c00480e903023a3c3758d89070a000435781af1caa064401ec0d11db9002600b8e2f00263b6c01f804502123a3c049803d00be010c6c480091d9a010476f83bf0c16051c4a18a2304661c541b789f68083002476680431b1200fc01e805f002615b41c28791046608e4113400980860e140218d89007e00f402f80171c5e011400481051db603a40208013005e1e4c1fb83fd21ca3b641a88af51eda076476e8ec9085a0ccc76981a5041d00f601f8053007a362400983850f2100f61198099019200f467d823c808b010c6c48edb01d2005c71780410132004c76b914d03e9010e375803f9db63b5436b86bf0daa428c00980171c5e010409380171c5e041c0848e551d1e06bc0798ed6807b362475680131d623b3200ac0c9081e2d5c04b8351001e3442008c4a1002600441d583cb07860f2476b8d891db63b7c3c9842b0d5e41042be83a68023004476d843d080e1702008c011007e3622008c4a106a23b5c01e80e90026005c717804100ea1ae439b842b0d5e41041d18015008639542588edd1dae10ac00980171c5e010407480750d5e019c04480451da609e400840458026005c717804101d201d435c873721ca0ccc766834f0a3205a2021c013115a3f3c21580171c5e03248958c8f1da63b741098f6d04fe0fdc69e8ecc807f0324043403d888a1bac1c24039802e38bc74781811b12004c0648ed50fb63b6c21e80238a7a11ba00dc13700b63f3200bc0c9002e1a146c4852d1dae00e401f8edb070a10ac07680231daa126c00d83f708b200f43b3401b80463b54076801b002e14b400980c916ae0e346fc83510f263b6435c83fd231900fe29e801680733b5c00b804b002e0eac06486851b1214b421580ed00463b541e48edf007a1d9c301845e8047006c00b852d002600e484e86830f39006e0e080178026000c1d5801b00c63b5401f801702fe008c1fb840b1bf2011401780fd1b1100be3c980e50fb1008e00d8043007d005e01f801b0192005c20580b2802f0324028801700060f3400d4017800637e400d803f087a005c011801d005e000c1d5801300c6006c01f843d019211bc02a83f708123b3468e823904663b240ff87e11d7d015600183ab0026006c01f843d019211bc1fb8d1d04661e2200bcedf002e37e2011c3ab1bf2004c3c986b121920324756846f07ee34740508233047a3b348db8a90802f000c1d580130f261ac437f80e500c6) (ReplayFast.packedGroup 6 0x245c2f7891480270044264801102520bc414a8a4513e6148409f80550025004652d8011001a00ec3e1879902b6013486781eb1b6a30fa008ca530022013452d80710fd21f0c396804b157e30fc09e80030bee2c3403f8c3c809b17bc52b401194a6012c008804d01ae2822026c1c10021012e0fc8a5a804f0bac10c83230cae009a009c9871ce5004600981890096004c0018011042a007426384c9025e01343c585f1135a30b410290088097012c5294055a0022942009c01314b5012e0098a5b0006012c8198b3d0be20d22025c003098e16cc178868b11261af426480770c3e1424340856f1faa2cdc1ea40138096004c008801d13b617746a0404b80aa0472009c04b0126004a02dc0050c2a2e52009c04b0022076c0098055857e086a025c1f90095004e0fc801300970214529401383f2004c31a803b0f86012c5aa89ab12e2024c86a404b82b618f4008809303b6433c0f580f0803716d403540138026000c008801b14ae17bc02584c3039d006e009808500761f0c00d8013002217bc067804a8037004480c804d187d004e009805b1869004e0fc866b002240ec6a08aef10420472008c01114a6006c0098a5a80370154042817305d60212009c0550cd6004400182f1031241ec263801b0aaa1994009405592720c4c504401180aa01e40fc81fb00f60c4c00889b280f700445ae407980f225441898a8680f30c4418a896c80ab24e403d8079053e07e402a82f1188101e604d807914b60a7c1788054813724e403dc31513b501e603d829f0cd6000c31e80e103f201c40fe81f702a241ec32f87c30eda17dc04d82fd00f224e418a8aa5155a1fe4466409b95760c544d64093a19e07ec44f90cf05d6436c1618093013618845d0829d000604dc25c80da8137433c0f982c3012600d417585cf013605cc06c82eb21b6433c14e841f01aa01f204dd0cf03e607ec5ec8129219e07ac17582c30b9e0a741038a6d0b6a00ec6a187c30d4610e43cc852100d63d4c10184668127433c0fd812903e60bac86d82c30b9e0a74087810d025a3e345ec80d9014e035403e86a30126026621c84cc8127423c19481c480a7258c029859f0cf9023e1a981ec811b0ddc20e408b839a21e2044c07f0005021e2f29088807b00f48354083807a406a03fc5af1cb101e609d854b03fd01de037889280e701cc50e40138fda004a023cadd03ca011c03d8d93107e1ffc448886f020637b2023c077092a011a03bc37d023207f40fb848b0cfe42842e64047825a04d45a68047148e038c2e640478b9a0df4023835a80eb3464539404986ba014201ec03d00923fdc31e803c80931f0c3d1804910021f0c3bf87c500ea000c446829f007a022c0478c6f192e21dc261889480eb215401e87c300ea1c64044808d03f2433c0f5883b062209142eb88a080eb00f40fc872d10aa01dc03a882880ef022c046831106060a6c42640758116023463840498bde207201ec049007a2092024c8250092000c1788215098e41ec090880d102635744044049809206242f888188093225442a80750092213203ac08b011a0a6c18e83050e621fac8848215110501b623585b480d714841028f52802b00340ad82c10c7a01b403585e10466155c03a90cf0006436c17582c3053a07ac87c81ff075612e42a18f99023e00040e389a3136e18642a38515002a129203ac00d11c601b600682330aae433c86d82eb058607ac87c8e4d1986048414e815b00da04bc2f0863d00763c9c7cc85430f860c4430c876d091a047c5a1406d825e17841198557001a056c32c90cf21b60bac16181eb21f2048405c81ff03ba01b42a183110fd23aa43e186190eda12342ca8b4280db056c09785e11e4d01ae0bf8085008605fc042815b062a17843cd84f70fd21f0c3cc8db514c101a619387d680c7310c38989be80c32b742da405f80de01f202ecbed09e2266202dc5ef186d016608e80710c6a1fa43e180590da2016c18a8f270bae25ea02dcaaf157101660ba85150a220f4452a8c0a802b09dc00a405583f60ada029ca7d001a2a02028cd450445013631b87b48097174c6a0401d803a00fc53c40498006065c094401d803a298c024889b1499012600184b9148201244fe8c8b0f823e2c52c801d14c63b443f3831d1425012600184b91482436c0ad812102aa2962023d0330221010631882cc803b0704462803d14f2250c00e8a41024a322c3e18799008229ac0238084803b29e400e8a6b010a00ec3e18799008f056c53a80459b6a010e0f590ce803b29e464581f913ca03bc0fb81fd0c6a250c41187c30f8a00745188503070600e4245803105663dec0bb83b08083250c27d81f900e22ee40c1828a807f0624009403d8992000a013c29d05c20b8c0eb802700d500ee0ad87e880730e0c2818a1d1145009e14f866b036a0b6416e8dcb12d1007618a801c8047008c26388c6804712e401189110c82009c01c892100e2079445a851509ee11ca01cc4b90046244432080270076197c3e1877f007200347c6815f227a245a01dc15b001900e625c80231222190401d89210072322201dc1e5007500e63cc803b004600340ad8929007236d201dc02311d2009c45a831300762484042815b0fbe2a7201dc02311d222d4189802709ee12e4488864100e2198407081fb022500e60f588f4804f008c261891c8047)) (q (ReplayFast.packedGroup 6 0x158a00cc0130ef20052009c00d002a238c00b85df02b600ec3e18799001e00140f58db50abe150465e815b002600644e2882b16d5006614e82eb0cae017c3194017802a003447180170b4a003401d87c30f32003c00281eb1b6a004c00c898f07f62cfa00cc00d001e005c2d2803b0f861e6402d4017801e00645f04015801a005486d812100761f0c3b68d2f0021005600a800f144d005600a800f053a0004147804b00761f0c3cc815b0382005c8678a3903d607cc6da855f0a8221d4600843908a62f944358010802b003c025803b0f861e640ad8635000a07ac6da801513061c3a00ac00f000a058c0ad803b0f861e640f58db50ce20052007c00d001e000c003865d0002007c867801b082e436a00dc36b000e17a40bd888f014a1f441758359004200cc14e807d0131003e006803b0f861e640ad8045001d0066006815b00761f0c3cc8044801f00340078013a19e0b0c013400f8006006423185010002001c006803b003e003c0098025015a00d414e85e90046106c7e38c9f0036048486d40238046433a00cc001001a007c0078003000e0062012c0010006001c006801f001e004c2f482930046082400cc011025e0a7401d87c321b6036400c4023800207ac01d87c30f32056c1ae80930ac5003e175800e803f000c00380010bd2024404b80950faa25f486d8cdf067a3e8200dc7c30eda0044697805d03ce005200cc1210eda34bc4598015968a26641fd8c008003003401d87c30f32056c0228019002a003401d87c30f32056c16085570cba433c86d82c305d607ac87c81ff1c9a33c400081dd01163c142da8657006229ec1948f5d109d006600a800d00761f0c3cc815b008636d45684015802a00342ab8003219e0cb417581c10986281a00bc0170cee006413182f5002e19dc00c825d2292098c054876b04661b1403e869d00ca09a41978723004a0d341f8906f21b245e42138082803319dc00b80a30cd60064149801f1ecd006617a82f6802f01bc03e832f0246009419b86c900ce08cc362826b21b2005c82c83f120de1b2c21382170c0e00f200bc6790cd602bc4188f19056a3012009c1f31759002e0f28002800f131c00d84c300320034005801700220ddc28184b90c7a008c4b880291fee1f0c3e0877f1f16001c2f4802b1fc6111420d83d71eee004c57e402b94161f1c58840078c7a3fdc3e087770f8a1f0c0a489710c6a004442080530e1e004c003905502cd008e26184b90a420064005801b06ee140c6c990330bca0a0c524865b03ee07f401c8a1d091605641ac8261056601641e986cf0c650066261800b002e004400d83770a0612e44de8295008e30cc01781c90032173c2f481c3005618dc687401988f608441eb841b088a14bc146878b16522c744b383fb15c1002e26181e50a060ddc099849f090611d4011801b097200640bf8017002214840148141180a02ac057848b11ea0764016800b005e00dc5828b1d15c22a0431b8311043900de0058037183e2d4c55b86370622087a01bc4eb027e1be43db8689051a38ac730885716e210bc22b8f74805f282c58b831f183100b60068c8b0f821f2c3bb8757195630443228b10805330cc0068170802f005c261813306ee00dc28186931e6e02bc06b40178986004400d84b9002e1794014800d0c7a01c44b88171009a197a015c69b0e1e1d843c5802d005640244b38645134d00ae2f78c4c805312e400b85e51a1e18dc4de85e90b9e00ac387802e802f140c02783772086005c24f8c55194a06c40ec8040802f00a414f8503009e12e461989bd0a4219ac00d8377116643fc00b803302ba343c02881b9011e3a9432d4051803643fc14a850310d200441bb84b90f4e3f341988e7902be014420d83cd1d4a01d2028c29f0cd60f5c43d84e30f021e0c3b08745022e30a43228b26802f04d42819043110a0aac00b404f808e00a600d84b90c7a003400880710cbe00a44b88171009b01c414f8063018e17bc60e40298a060ddc821866b003612e481980f70cb60a0c5248029053e07f443d8158805f1e2c0bc402b818617bc0404029826604b406980468037006c014846108ca0ddc25c90db026a04b486782eb0056364c1e6820a805707fc87c802b00d22a4a00dc02908c611941bb8503097217a4821829d00a2315409a812d15ba3eec26390cf05d6024c0f581f300fa01cc23583cd0a4229b42e6801b1ea6150c0b84029805217a40dc82f506ee00bc1ea84c700c100be01485e9037202b417a850306ee410c62a812d053a125457882eb00f900b60c68c4e805300b4281802f010e1c6c8a980cd0052015c0f280b0805317946c983770a06078c703812b005100be016804f098e0ddc28184b9005e454c1ea80dd0b6a0134018c29d0586433c17581d51f2500be01683770a06106c04686770cf600c40178503041a02440f0834a805f0ddc048802f1c6100c61bb804f098e16d41ea402d8d2643ec2408021006200b402784c706ee140c0dc80870cee01b41ea404f86ee140c027837705ea10748a991330d25013e0668fbb0fa2013c3ca404d909e053c241849e8097176411a401399822d3a008c003002213040098011032e131c2648a450096013461885ef185d01360978515009a1d843c68530809b145402680550be22c345f78c0d1fdd01565848ff517d5013677a80108097) (q (ReplayFast.packedGroup 3 0x322c3e58757195a0042000c003000200740028a5d03f227742ee8007001224ec13383151a81002600e8005000229740fc89dd0bba002c0978d4106220022003c9dd0bba001c0978d41062a0c4449d800981ae282a002c003097a000c2618071003a00142f78a4a800b1fa43e1876d052a00040028a3b0ff22272002c7e90f821ddc14a80050c8a0042002c7e90f861db414a800513de1fe40e0892c800b007404480088003005c2ef800d02b600ec3e18799001e006400281eb1b6a005400984810c6200040b1801b0ff620ac429401b85d608c200cc01b03d6006200dc017001a00ec00a80010f861e640ad85df0092) (ReplayFast.packedGroup 0 0x1f80010bde0072000ca770002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31439 : (runProg 6 (evenMask 217) (s31439,get4 s31439 0) p31439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h55 h63 h64 h76 h80 h84 h90 h94 h96 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4124 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5103 u20 20) u84 84),Z917,Z917⟩,⟨Z1937,(R (R Z5783 u117 117) u120 120),Z1937,Z1937⟩,⟨(R u55 Z2882 55),Z6976,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4607 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7273 u99 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4855 u76 76) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1470 u61 61),(R Z5477 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2388 126),Z6384,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,(R Z7647 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z657,(R Z4998 u117 117),Z657,Z657⟩,⟨Z1754,(R Z5668 u117 117),Z1754,Z1754⟩,⟨Z2623,Z6777,Z2623,Z2623⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1047,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1047,Z1047⟩,⟨Z1974,(R Z5807 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2955 121),(R Z7020 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,(R (R Z4711 u117 117) u120 120),Z270,Z270⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5265 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2189,Z6060,Z2189,Z2189⟩,⟨Z3326,(R Z7359 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z440,(R (R Z4891 u76 76) u120 120),Z440,Z440⟩,⟨(R Z1574 u32 32),(R Z5500 u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6472,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3550,Z7697,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z5022,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1777,Z5693,Z1777,Z1777⟩,⟨Z2672,Z6837,Z2672,Z2672⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4324,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1087,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1087,Z1087⟩,⟨(R u71 Z2018 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7150,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,Z5292,Z1341,Z1341⟩,⟨(R u108 Z2276 108),Z6172,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3376,(R Z7539 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z514,(R (R (R Z4917 u20 20) u84 84) u117 117),Z514,Z514⟩,⟨Z1659,(R Z5539 u120 120),Z1659,Z1659⟩,⟨Z2507,(R Z6560 u28 28),Z2507,Z2507⟩,⟨Z3632,(R Z7746 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z5044 u120 120),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z1839 u44 44),Z5719,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u55 Z2723 55),Z6861,(R u55 Z2723 55),(R u55 Z2723 55)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4492,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2057,(R Z5866 u120 120),Z2057,Z2057⟩,⟨(R (R Z3093 u28 28) u64 64),Z7235,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4814 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1389,Z5429,Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6248,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3428,Z7597,Z3428,Z3428⟩⟩,⟨⟨Z602,(R Z4958 u109 109),Z602,Z602⟩,⟨Z1724,(R Z5569 u120 120),Z1724,Z1724⟩,⟨Z2585,Z6713,Z2585,Z2585⟩,⟨Z3675,Z7784,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5068 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5747 u117 117) u120 120),Z1893,Z1893⟩,⟨(R u62 Z2790 62),Z6895,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4151 u20 20) u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z943,(R (R (R Z5107 u20 20) u84 84) u109 109),Z943,Z943⟩,⟨Z1953,(R Z5791 u109 109),Z1953,Z1953⟩,⟨Z2890,Z6987,Z2890,Z2890⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4636 u109 109) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5229,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2136,(R Z6004 u99 99),Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7285,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4866 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u94 94),(R Z5483 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2396 u109 109),(R Z6412 u28 28),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3503,(R Z7660 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z682 80),Z5003,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1758,Z5673,Z1758,Z1758⟩,⟨Z2648,(R Z6808 u28 28),Z2648,Z2648⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4195,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1070,Z1070⟩,⟨(R u7 Z1981 7),(R Z5812 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z7047,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R (R (R Z4733 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R u121 Z1277 121),(R Z5274 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2214 u44 44),Z6080,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3337,Z7383,Z3337,Z3337⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u96 Z1585 96),(R Z5506 u120 120),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2452 u127 127),Z6500,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3579,Z7710,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5029 u109 109),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1791,(R Z5698 u117 117),Z1791,Z1791⟩,⟨Z2680,(R Z6842 u28 28),Z2680,Z2680⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4344,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5159 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2033,(R Z5843 u117 117),Z2033,Z2033⟩,⟨(R u57 Z3032 57),Z7176,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4769 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R Z5300 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2285 108),Z6192,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3385,(R Z7568 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨(R u1 Z1674 1),Z5549,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z7754 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5051 u117 117) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1858 108),(R (R Z5728 u109 109) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u55 Z2732 55),Z6876,(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4520,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2077 u120 120),Z5902,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3119 u122 122),(R Z7248 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4823 u76 76) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨Z3439,Z7610,Z3439,Z3439⟩⟩,⟨⟨Z620,Z4967,Z620,Z620⟩,⟨Z1735,Z5575,Z1735,Z1735⟩,⟨Z2598,Z6723,Z2598,Z2598⟩,⟨Z3696,Z7810,Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R Z5088 u20 20) u84 84),Z859,Z859⟩,⟨Z1898,(R Z5761 u109 109),Z1898,Z1898⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4162 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,Z5796,Z1963,Z1963⟩,⟨(R u57 Z2936 57),(R Z6996 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4644 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5233,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R Z2162 u44 44),Z6024,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3318,Z7326,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4873 u76 76) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1509 62),Z5488,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2404 63),Z6428,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3519,(R Z7667 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u80 Z691 80),(R Z5009 u120 120),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1762,(R Z5680 u109 109),Z1762,Z1762⟩,⟨(R Z2663 u99 99),Z6813,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5145 u20 20) u84 84) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R (R Z5820 u109 109) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7101,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,(R Z4740 u76 76),Z294,Z294⟩,⟨(R u90 Z1317 90),Z5279,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2222 108),Z6120,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,(R Z7502 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z484,(R (R Z4909 u20 20) u84 84),Z484,Z484⟩,⟨(R u96 Z1639 96),(R Z5524 u109 109),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6524,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3596,Z7725,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5033 u109 109) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5703 u117 117),Z1822,Z1822⟩,⟨Z2700,Z6848,Z2700,Z2700⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4402,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1112,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1112,Z1112⟩,⟨Z2042,(R Z5853 u117 117),Z2042,Z2042⟩,⟨(R u121 Z3047 121),Z7185,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4780 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5307 u117 117) u120 120),Z1375,Z1375⟩,⟨(R u108 (R Z2293 u76 76) 108),(R Z6208 u99 99),(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3412,Z7582,Z3412,Z3412⟩⟩,⟨⟨(R Z543 u76 76),(R Z4929 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5555 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6612,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,(R Z7761 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5059 u20 20) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1863,(R Z5734 u117 117),Z1863,Z1863⟩,⟨(R u62 Z2774 62),Z6887,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3868⟩⟩,⟨⟨⟨Z156,(R Z4560 u109 109),Z156,Z156⟩,⟨(R u7 Z1143 7),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u120 120),Z5942,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3193 62),(R Z7252 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4841 u76 76) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5456 u109 109),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u62 Z2358 62),Z6284,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3446,Z7620,Z3446,Z3446⟩⟩,⟨⟨Z628,Z4974,Z628,Z628⟩,⟨Z1743,(R Z5584 u120 120),Z1743,Z1743⟩,⟨(R Z2607 u122 122),Z6729,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3712,(R Z7830 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R (R Z5093 u20 20) u84 84),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5766 u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2830 55) 63),Z6926,(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4171 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5128 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1969,Z5800,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7011,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4678 u117 117),Z247,Z247⟩,⟨Z1235,Z5259,Z1235,Z1235⟩,⟨(R u108 Z2175 108),Z6040,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3322,(R Z7343 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4881 u76 76) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5495 u117 117),Z1553,Z1553⟩,⟨(R u63 Z2411 63),(R Z6456 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3528,Z7676,Z3528,Z3528⟩⟩,⟨⟨Z705,(R Z5017 u117 117),Z705,Z705⟩,⟨Z1768,(R Z5685 u109 109),Z1768,Z1768⟩,⟨Z2667,Z6827,Z2667,Z2667⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R (R Z5150 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z5826 u109 109),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z298,(R (R (R Z4754 u20 20) u76 76) u84 84),Z298,Z298⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5285 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2270 108),(R Z6144 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩,⟨⟨Z493,(R (R (R Z4913 u20 20) u84 84) u109 109),Z493,Z493⟩,⟨(R u96 Z1650 96),Z5530,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u80 Z2489 80),(R Z6548 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3610,(R (R Z7741 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R Z5038 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨(R Z2716 u84 84),Z6854,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4416,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1121,Z1121⟩,⟨Z2052,(R Z5858 u117 117),Z2052,Z2052⟩,⟨(R u121 Z3060 121),Z7221,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4804 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1384,(R Z5423 u109 109),Z1384,Z1384⟩,⟨Z2308,Z6224,Z2308,Z2308⟩,⟨Z3422,(R Z7591 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4934 u120 120),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,(R Z6644 u99 99),Z2566,Z2566⟩,⟨Z3665,Z7773,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5064 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5740 u120 120),Z1876,Z1876⟩,⟨(R u62 Z2783 62),(R Z6891 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3876⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4580 u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u55 (R u7 Z1149 7) 55),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨(R u57 Z2089 57),Z5968,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z7262,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4846 u76 76) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1459,(R Z5470 u120 120),Z1459,Z1459⟩,⟨(R u62 Z2365 62),Z6368,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3456,Z7641,Z3456,Z3456⟩⟩,⟨⟨(R Z649 u109 109),Z4991,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1750,Z5657,Z1750,Z1750⟩,⟨(R Z2612 u122 122),(R Z6757 u99 99),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3719⟩,⟨⟨(R u90 Z907 90),(R (R Z5097 u20 20) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1925,(R Z5776 u120 120),Z1925,Z1925⟩,⟨(R u55 Z2838 55),(R Z6961 u28 28),(R u55 Z2838 55),(R u55 Z2838 55)⟩,(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4131 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),(R (R Z5104 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1945,(R Z5784 u117 117),Z1945,Z1945⟩,⟨(R u55 Z2884 55),Z6980,(R u55 Z2884 55),(R u55 Z2884 55)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4611 u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),Z5224,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5992 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u55 Z3228 55) 63),(R Z7276 u99 99),(R u63 (R u55 Z3228 55) 63),(R u63 (R u55 Z3228 55) 63)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4856 u76 76) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1472 u61 61),(R Z5478 u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2391 126),Z6392,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R Z7649 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z675 u16 16),(R Z4999 u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1755,(R Z5669 u120 120),Z1755,Z1755⟩,⟨(R u55 Z2630 55),Z6794,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1049,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1049,Z1049⟩,⟨Z1975,(R Z5808 u120 120),Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z7022,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,(R (R Z4712 u117 117) u120 120),Z287,Z287⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5266,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2207,(R Z6064 u28 28),Z2207,Z2207⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨Z441,(R Z4892 u76 76),Z441,Z441⟩,⟨(R u96 Z1580 96),Z5501,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2449 u109 109),Z6476,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3551,Z7699,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),Z5024,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5694 u117 117),Z1787,Z1787⟩,⟨Z2674,(R Z6839 u28 28),Z2674,Z2674⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4328,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,(R (R Z5155 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2024 u99 99) u119 119),(R Z5839 u117 117),(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u57 Z3022 57),(R Z7152 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1353,(R Z5294 u117 117),Z1353,Z1353⟩,⟨(R u108 Z2279 108),Z6180,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3378,Z7544,Z3378,Z3378⟩⟩,⟨⟨Z515,(R (R (R Z4918 u20 20) u84 84) u120 120),Z515,Z515⟩,⟨(R u1 Z1663 1),Z5546,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R Z6564 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R (R Z7749 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z5045,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u108 Z1855 108),(R Z5721 u117 117),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2725,(R Z6864 u99 99),Z2725,Z2725⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4500 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R (R (R Z5175 u20 20) u84 84) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2067,(R (R Z5869 u117 117) u120 120),Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7238 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4818 u76 76) u109 109),Z334,Z334⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z6252,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3430,Z7599,Z3430,Z3430⟩⟩,⟨⟨Z606,Z4960,Z606,Z606⟩,⟨Z1726,Z5570,Z1726,Z1726⟩,⟨Z2586,Z6717,Z2586,Z2586⟩,⟨Z3689,Z7789,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨(R u62 Z2792 62),Z6896,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4152 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z956,(R (R Z5108 u20 20) u84 84),Z956,Z956⟩,⟨Z1954,(R (R Z5792 u109 109) u117 117),Z1954,Z1954⟩,⟨Z2897,Z6990,Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4638 u109 109) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),Z5230,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2157 u44 44),Z6008,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7314,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4868 u76 76) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u94 94),(R (R Z5484 u109 109) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3505,Z7661,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z5004 u109 109),Z683,Z683⟩,⟨Z1759,Z5674,Z1759,Z1759⟩,⟨(R (R Z2660 u99 99) u119 119),Z6810,(R (R Z2660 u99 99) u119 119),(R (R Z2660 u99 99) u119 119)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4196,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),(R (R Z5141 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),(R Z5817 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z7050,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z291,(R Z4734 u76 76),Z291,Z291⟩,⟨(R u121 Z1279 121),Z5275,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 Z2216 108),Z6084,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3339,Z7385,Z3339,Z3339⟩⟩,⟨⟨Z473,(R (R Z4904 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1605 u127 127),Z5521,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6508 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3589,(R Z7712 u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5030 u109 109),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1818,(R Z5699 u120 120),Z1818,Z1818⟩,⟨Z2683,(R Z6843 u28 28),Z2683,Z2683⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4356 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1106,Z1106⟩,⟨Z2036,(R (R Z5847 u117 117) u120 120),Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R Z7178 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4772 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,Z5301,Z1369,Z1369⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z6193 u28 28),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3386,Z7572,Z3386,Z3386⟩⟩,⟨⟨Z535,Z4926,Z535,Z535⟩,⟨(R u1 Z1675 1),(R Z5551 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z6584,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7756 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z817 1),(R Z5052 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1859 108),(R (R Z5729 u109 109) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u55 Z2735 55),Z6881,(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4528,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2078,Z5906,Z2078,Z2078⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7249 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4824 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5450 u117 117),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u62 Z2351 62),(R Z6268 u99 99),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,(R Z7613 u99 99),Z3441,Z3441⟩⟩,⟨⟨Z621,Z4969,Z621,Z621⟩,⟨Z1739,(R Z5577 u117 117),Z1739,Z1739⟩,⟨Z2599,(R Z6724 u99 99),Z2599,Z2599⟩,⟨Z3707,(R Z7818 u99 99),Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z5090 u20 20) u84 84),Z864,Z864⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5763 u109 109),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6911,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4163 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1965,Z5797,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z6998 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1210 96),Z5252,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u108 Z2164 108),Z6029,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3319,(R Z7333 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4876 u76 76) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1510 62),(R Z5490 u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2405,Z6432,Z2405,Z2405⟩,⟨Z3521,(R Z7668 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z693 80),Z5010,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1763,(R Z5681 u109 109),Z1763,Z1763⟩,⟨(R (R Z2664 u99 99) u119 119),Z6818,(R (R Z2664 u99 99) u119 119),(R (R Z2664 u99 99) u119 119)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5146 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5821 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7108 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z295,(R (R Z4743 u76 76) u109 109),Z295,Z295⟩,⟨(R u90 Z1322 90),(R Z5281 u117 117),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2225 108),Z6124,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4910 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5526,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6536 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3603,(R Z7735 u28 28),Z3603,Z3603⟩⟩,⟨⟨(R u71 Z746 71),(R Z5034 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R Z5705 u120 120),Z1824,Z1824⟩,⟨Z2706,(R Z6849 u99 99),Z2706,Z2706⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4408 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1114,Z1114⟩,⟨Z2044,(R Z5854 u120 120),Z2044,Z2044⟩,⟨(R u121 Z3048 121),Z7209,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4781 u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z5308 u117 117),Z1376,Z1376⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6209,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z544 u76 76),Z4931,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1694 65),Z5557,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,(R Z7766 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5061 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1864 108),(R Z5735 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u62 Z2777 62),Z6888,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3873⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4564,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R (R Z5185 u20 20) u84 84),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨(R Z2082 u120 120),Z5956,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7254 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4842 u76 76),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1447,(R Z5460 u117 117),Z1447,Z1447⟩,⟨(R u62 Z2360 62),Z6352,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z7625,Z3447,Z3447⟩⟩,⟨⟨Z631,(R Z4975 u117 117),Z631,Z631⟩,⟨Z1744,Z5653,Z1744,Z1744⟩,⟨(R Z2608 u122 122),Z6742,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3713,Z7834,Z3713,Z3713⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5770 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u55 Z2832 55),Z6953,(R u55 Z2832 55),(R u55 Z2832 55)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1032,Z1032⟩,⟨Z1971,(R Z5803 u117 117),Z1971,Z1971⟩,⟨(R u57 Z2947 57),Z7014,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z267,(R Z4680 u117 117),Z267,Z267⟩,⟨(R u57 Z1248 57),(R Z5260 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2177 108),Z6048,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,Z7347,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4885 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z5496 u120 120),Z1564,Z1564⟩,⟨(R u63 Z2413 63),Z6460,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3545,(R Z7689 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),(R Z5018 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨Z2668,(R Z6829 u28 28),Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4243 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1080,(R (R Z5151 u20 20) u84 84),Z1080,Z1080⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5828 u109 109) u117 117),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨Z3018,(R Z7131 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5287 u109 109),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2271 108),Z6148,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3372,Z7520,Z3372,Z3372⟩⟩,⟨⟨Z499,(R (R Z4914 u20 20) u84 84),Z499,Z499⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5534 u109 109),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6549 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3611,(R Z7742 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z5039 u120 120),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1831,(R Z5713 u117 117),Z1831,Z1831⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6856 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4472,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5170 u20 20) u84 84) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,(R Z5860 u120 120),Z2053,Z2053⟩,⟨(R Z3069 u127 127),Z7225,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4805 u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,Z5426,Z1386,Z1386⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨Z3424,(R Z7592 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4935,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R Z1706 u99 99),(R (R Z5563 u109 109) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2576,Z6656,Z2576,Z2576⟩,⟨Z3666,Z7774,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u62 Z2786 62),Z6892,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3877⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4584,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1158 71),Z5210,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),(R Z7265 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4847 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z5471,Z1461,Z1461⟩,⟨(R u62 Z2367 62),Z6372,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3458,(R Z7643 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z650 u109 109),Z4992,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1751,(R Z5659 u117 117),Z1751,Z1751⟩,⟨Z2613,Z6758,Z2613,Z2613⟩,Z3722⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1927,Z5777,Z1927,Z1927⟩,⟨(R u63 (R u55 Z2839 55) 63),Z6963,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4132 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),(R (R Z5105 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1949,(R Z5786 u120 120),Z1949,Z1949⟩,⟨(R u55 Z2885 55),(R Z6982 u28 28),(R u55 Z2885 55),(R u55 Z2885 55)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4624 u109 109),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1172 71),Z5225,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),Z5996,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u55 Z3229 55) 63),Z7278,(R u63 (R u55 Z3229 55) 63),(R u63 (R u55 Z3229 55) 63)⟩⟩,⟨⟨Z387,(R Z4857 u76 76),Z387,Z387⟩,⟨(R Z1473 u61 61),Z5479,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R Z7650 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z679 80),Z5000,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1756,Z5670,Z1756,Z1756⟩,⟨(R u55 Z2632 55),Z6795,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4183 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1051,(R (R Z5136 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1976,Z5809,Z1976,Z1976⟩,⟨(R u121 Z2957 121),Z7029,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z288,(R Z4716 u117 117),Z288,Z288⟩,⟨(R u121 Z1274 121),(R Z5269 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u44 44),Z6068,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z7367,Z3333,Z3333⟩⟩,⟨⟨Z453,(R (R Z4894 u76 76) u117 117),Z453,Z453⟩,⟨(R u96 Z1582 96),(R (R Z5503 u117 117) u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6484,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3572,(R Z7705 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z725 7),(R Z5026 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z5695 u120 120),Z1788,Z1788⟩,⟨Z2677,(R Z6840 u28 28),Z2677,Z2677⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4332,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1101,Z1101⟩,⟨Z2030,(R Z5840 u120 120),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7156 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R Z5295 u120 120),Z1358,Z1358⟩,⟨(R u108 Z2280 108),Z6184,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3382,(R Z7547 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z517,(R (R Z4919 u20 20) u84 84),Z517,Z517⟩,⟨(R u1 Z1666 1),(R Z5547 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R (R Z7751 u28 28) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5047 u117 117),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1856,Z5723,Z1856,Z1856⟩,⟨Z2726,(R Z6867 u99 99),Z2726,Z2726⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4504 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5176 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2069,Z5878,Z2069,Z2069⟩,⟨(R u108 Z3105 108),Z7240,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4819 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,Z5444,Z1391,Z1391⟩,⟨(R Z2320 u61 61),(R Z6256 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3434,(R Z7605 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z609,(R Z4963 u120 120),Z609,Z609⟩,⟨Z1729,(R Z5573 u117 117),Z1729,Z1729⟩,⟨Z2587,Z6719,Z2587,Z2587⟩,⟨Z3690,(R Z7798 u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5757 u117 117),Z1895,Z1895⟩,⟨(R u126 Z2815 126),Z6898,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4155 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R Z5109 u20 20) u84 84),Z958,Z958⟩,⟨Z1956,(R (R Z5793 u109 109) u120 120),Z1956,Z1956⟩,⟨(R Z2904 u64 64),(R Z6993 u28 28),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4639 u109 109) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u32 32),(R Z5231 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2159 u44 44),Z6012,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7320,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4869 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u94 94),(R (R Z5485 u109 109) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2402,Z6420,Z2402,Z2402⟩,⟨Z3506,Z7662,Z3506,Z3506⟩⟩,⟨⟨Z685,Z5006,Z685,Z685⟩,⟨Z1760,(R Z5676 u117 117),Z1760,Z1760⟩,⟨(R Z2661 u119 119),(R Z6811 u99 99),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4197,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1073 u117 117),(R (R Z5142 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),(R Z5818 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4736 u76 76),Z292,Z292⟩,⟨(R u121 Z1280 121),(R Z5277 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 Z2219 108),Z6092,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,(R Z7491 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4906 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u96 Z1637 96),Z5522,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3591,(R Z7713 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5031 u109 109),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1819,Z5700,Z1819,Z1819⟩,⟨Z2694,(R Z6845 u28 28),Z2694,Z2694⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4359 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1108,Z1108⟩,⟨Z2038,(R Z5848 u117 117),Z2038,Z2038⟩,⟨(R u57 Z3034 57),Z7179,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4776 u76 76) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R Z5303 u117 117),Z1372,Z1372⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6196 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3388,(R Z7578 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),Z4927,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1677 1),Z5552,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2541 121),Z6592,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z7757 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),(R Z5054 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u108 Z1861 108),(R Z5730 u109 109),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2744 u61 61),Z6884,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4540 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R (R Z5181 u20 20) u84 84),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨(R Z2079 u120 120),Z5918,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3191 62),(R (R Z7250 u28 28) u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4838 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1424 90),(R Z5451 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),Z6272,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3443,(R Z7615 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4971 u109 109),Z625,Z625⟩,⟨Z1740,(R Z5578 u120 120),Z1740,Z1740⟩,⟨Z2602,Z6725,Z2602,Z2602⟩,⟨Z3708,(R Z7820 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5091 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1919 u109 109),(R (R Z5764 u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2826 55),Z6920,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4164 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R (R Z5113 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1966,(R Z5798 u117 117),Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z7003,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4663 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1222 96),(R Z5254 u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u108 Z2166 108),Z6032,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3320,Z7334,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),(R Z5491 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2407 63),Z6440,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3522,Z7673,Z3522,Z3522⟩⟩,⟨⟨Z696,(R Z5013 u109 109),Z696,Z696⟩,⟨Z1764,(R (R Z5683 u109 109) u117 117),Z1764,Z1764⟩,⟨(R (R Z2665 u99 99) u119 119),Z6823,(R (R Z2665 u99 99) u119 119),(R (R Z2665 u99 99) u119 119)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4224 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5148 u20 20) u84 84),Z1077,Z1077⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z5824 u109 109) u117 117),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7112,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4748 u76 76) u120 120),Z296,Z296⟩,⟨(R u90 Z1328 90),(R Z5282 u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2241 u99 99),Z6128,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,Z7507,Z3355,Z3355⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4911 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R Z5528 u117 117),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u108 Z2485 108),(R (R Z6541 u28 28) u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3608,(R Z7736 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),Z5036,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5709 u109 109),Z1825,Z1825⟩,⟨(R (R Z2714 u84 84) u120 120),Z6850,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4411 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1115,Z1115⟩,⟨Z2047,Z5855,Z2047,Z2047⟩,⟨(R u121 Z3058 121),(R Z7217 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4801 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R Z5310 u120 120),Z1378,Z1378⟩,⟨Z2299,Z6212,Z2299,Z2299⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z545,Z4932,Z545,Z545⟩,⟨(R u65 Z1695 65),(R Z5560 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z6632 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3661,(R Z7769 u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5062 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1867 u99 99),Z5736,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2780 62),Z6889,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3874⟩⟩,⟨⟨⟨Z163,(R Z4576 u117 117),Z163,Z163⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u126 Z3195 126),(R Z7255 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4843 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1450,Z5462,Z1450,Z1450⟩,⟨(R u62 Z2362 62),Z6356,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3451,Z7630,Z3451,Z3451⟩⟩,⟨⟨Z646,(R Z4976 u120 120),Z646,Z646⟩,⟨Z1746,Z5654,Z1746,Z1746⟩,⟨(R Z2610 u122 122),(R Z6754 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3715,Z7846,Z3715,Z3715⟩⟩,⟨⟨Z897,(R (R Z5095 u20 20) u84 84),Z897,Z897⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5771 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z6954,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5132 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1972,(R Z5804 u120 120),Z1972,Z1972⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7016 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z268,(R Z4683 u120 120),Z268,Z268⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5262,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2180,Z6052,Z2180,Z2180⟩,⟨Z3324,(R Z7356 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4886 u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),Z5497,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2415 63),Z6464,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3546,(R Z7691 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R Z5689 u117 117),Z1773,Z1773⟩,⟨Z2669,Z6833,Z2669,Z2669⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4244 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R Z5152 u20 20) u84 84),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z5829 u109 109) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7132 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5288 u109 109) u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u108 Z2273 108),Z6152,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3373,(R Z7525 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z500,(R (R Z4915 u20 20) u84 84),Z500,Z500⟩,⟨(R u96 (R u80 Z1652 80) 96),Z5537,(R u96 (R u80 Z1652 80) 96),(R u96 (R u80 Z1652 80) 96)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6552 u28 28),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3613,(R Z7743 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5040,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1834,(R Z5714 u120 120),Z1834,Z1834⟩,⟨(R (R Z2718 u84 84) u120 120),Z6858,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4476,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u94 94),(R (R Z5172 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,(R (R Z5863 u117 117) u120 120),Z2054,Z2054⟩,⟨Z3071,(R Z7228 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4809 u76 76) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,(R Z5427 u117 117),Z1387,Z1387⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3425,(R Z7594 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4954,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1712,(R Z5564 u109 109),Z1712,Z1712⟩,⟨Z2581,Z6664,Z2581,Z2581⟩,⟨Z3670,(R Z7776 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5066 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5743 u117 117),Z1885,Z1885⟩,⟨(R u62 Z2787 62),Z6893,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4592 u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z5980,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3202 126),Z7267,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4851 u76 76) u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1464,Z5475,Z1464,Z1464⟩,⟨(R u62 Z2368 62),(R Z6376 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3488,(R (R Z7645 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R Z651 u109 109),(R Z4994 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1752,(R Z5664 u109 109),Z1752,Z1752⟩,⟨(R u55 Z2619 55),Z6759,(R u55 Z2619 55),(R u55 Z2619 55)⟩,Z3733⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1928,(R Z5779 u117 117),Z1928,Z1928⟩,⟨(R u63 (R u55 Z2842 55) 63),Z6965,(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R Z4112 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4136 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R (R Z5106 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,(R Z5790 u109 109),Z1951,Z1951⟩,⟨(R u55 Z2888 55),Z6986,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4635 u109 109) u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1182,(R Z5227 u109 109),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6000,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u55 Z3231 55) 63),Z7280,(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4864 u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z5482 u109 109),Z1487,Z1487⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7654,Z3501,Z3501⟩⟩,⟨⟨(R u80 Z680 80),Z5002,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1757,(R Z5672 u109 109),Z1757,Z1757⟩,⟨Z2643,Z6804,Z2643,Z2643⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4184 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1054,(R (R Z5138 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1977,(R (R Z5811 u117 117) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z7037,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R Z4724 u120 120),Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5273 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z6076 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,(R Z7377 u99 99),Z3335,Z3335⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4895 u76 76) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1584 96),(R Z5504 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6496 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3575,Z7707,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5027,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨Z2678,(R (R Z6841 u28 28) u99 99),Z2678,Z2678⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4340 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5158 u20 20) u84 84),Z1103,Z1103⟩,⟨Z2031,Z5841,Z2031,Z2031⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7165,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5299 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2282 108),Z6188,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3384,Z7559,Z3384,Z3384⟩⟩,⟨⟨Z518,Z4922,Z518,Z518⟩,⟨(R u1 Z1672 1),(R Z5548 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R Z6576 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3642,(R (R Z7752 u28 28) u99 99),Z3642,Z3642⟩⟩,⟨⟨Z811,(R Z5048 u120 120),Z811,Z811⟩,⟨Z1857,(R Z5725 u109 109),Z1857,Z1857⟩,⟨(R u55 Z2731 55),Z6872,(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4516,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5178 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2071,Z5898,Z2071,Z2071⟩,⟨(R u108 Z3117 108),Z7242,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4822 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1392,(R Z5446 u109 109),Z1392,Z1392⟩,⟨(R Z2321 u61 61),Z6260,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,Z7607,Z3437,Z3437⟩⟩,⟨⟨Z615,Z4964,Z615,Z615⟩,⟨Z1734,(R Z5574 u120 120),Z1734,Z1734⟩,⟨Z2590,Z6720,Z2590,Z2590⟩,⟨Z3691,(R Z7801 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5071 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5759,Z1897,Z1897⟩,⟨(R u126 Z2816 126),Z6899,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R (R Z5110 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5794 u109 109),Z1957,Z1957⟩,⟨(R u57 Z2933 57),(R Z6995 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4640 u109 109) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5232 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2161,Z6020,Z2161,Z2161⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4872 u76 76) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u94 94),(R Z5486 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2403,(R Z6424 u99 99),Z2403,Z2403⟩,⟨Z3517,Z7665,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z689 80),(R Z5008 u117 117),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1761,(R Z5677 u120 120),Z1761,Z1761⟩,⟨(R (R Z2662 u99 99) u119 119),Z6812,(R (R Z2662 u99 99) u119 119),(R (R Z2662 u99 99) u119 119)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4212,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5819 u109 109) u117 117),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2962 121),(R Z7097 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4739 u76 76),Z293,Z293⟩,⟨(R u90 Z1316 90),Z5278,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 Z2221 108),Z6104,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3351,Z7495,Z3351,Z3351⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4907 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5523,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6516,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3595,(R Z7716 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5032 u109 109) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R (R Z5702 u117 117) u120 120),Z1821,Z1821⟩,⟨Z2695,(R Z6846 u28 28),Z2695,Z2695⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1109,(R (R Z5163 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2041,(R Z5850 u120 120),Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z7182,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4778 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R Z5304 u120 120),Z1373,Z1373⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6200,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3390,Z7580,Z3390,Z3390⟩⟩,⟨⟨(R Z541 u76 76),Z4928,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1678 1),Z5553,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2542 121),(R Z6604 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7760 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5058 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1862 108),Z5732,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2772,Z6885,Z2772,Z2772⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨(R u7 Z1141 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2080 u120 120),Z5930,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3192 62),(R Z7251 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z1427 96),Z5452,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2356 62),Z6276,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3445,Z7618,Z3445,Z3445⟩⟩,⟨⟨Z626,Z4973,Z626,Z626⟩,⟨Z1741,(R (R Z5581 u117 117) u120 120),Z1741,Z1741⟩,⟨Z2605,Z6726,Z2605,Z2605⟩,⟨Z3710,(R Z7825 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5092 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1920 u117 117),(R (R Z5765 u109 109) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u63 (R u55 Z2827 55) 63),(R Z6922 u28 28),(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4168 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R Z5127 u20 20) u84 84),Z969,Z969⟩,⟨Z1968,(R Z5799 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7010,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5255 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 Z2173 108),Z6036,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3321,Z7337,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1521 u26 26) u32 32),Z5492,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2408,Z6452,Z2408,Z2408⟩,⟨Z3524,Z7675,Z3524,Z3524⟩⟩,⟨⟨(R Z703 u94 94),Z5015,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1766,(R (R Z5684 u109 109) u120 120),Z1766,Z1766⟩,⟨Z2666,Z6824,Z2666,Z2666⟩,Z3775⟩⟩,⟨⟨⟨Z35,Z4228,Z35,Z35⟩,⟨Z1078,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1078,Z1078⟩,⟨(R u7 Z1995 7),(R (R Z5825 u109 109) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7122,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z297,(R (R (R Z4751 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5283,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u108 Z2269 108),Z6136,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3357,Z7510,Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4912 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5529 u120 120),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u108 (R u80 Z2487 80) 108),(R (R Z6544 u28 28) u99 99),(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3609,(R Z7738 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),Z5037,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,Z5710,Z1828,Z1828⟩,⟨(R (R Z2715 u84 84) u120 120),Z6851,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4413,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1118,Z1118⟩,⟨Z2050,(R (R Z5857 u117 117) u120 120),Z2050,Z2050⟩,⟨(R u121 Z3059 121),Z7219,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4802 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,Z5419,Z1379,Z1379⟩,⟨Z2304,Z6216,Z2304,Z2304⟩,⟨Z3417,(R (R Z7590 u28 28) u99 99),Z3417,Z3417⟩⟩,⟨⟨Z548,(R Z4933 u117 117),Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z5561 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z6636 u99 99),Z2560,Z2560⟩,⟨Z3663,Z7771,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5063 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨(R u62 Z2781 62),Z6890,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3875⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4579 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u55 (R u7 Z1148 7) 55),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨(R u57 Z2086 57),Z5964,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),Z7259,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4845 u76 76) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1455,(R Z5469 u117 117),Z1455,Z1455⟩,⟨(R u62 Z2364 62),Z6360,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3454,Z7637,Z3454,Z3454⟩⟩,⟨⟨(R Z647 u109 109),Z4977,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1749,(R Z5655 u109 109),Z1749,Z1749⟩,⟨(R Z2611 u122 122),Z6756,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3716⟩,⟨⟨(R u90 Z899 90),(R (R Z5096 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1924,(R Z5775 u117 117),Z1924,Z1924⟩,⟨(R u63 (R u55 Z2836 55) 63),Z6957,(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z5133 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1973,Z5805,Z1973,Z1973⟩,⟨(R u121 Z2954 121),(R Z7017 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,(R Z4684 u120 120),Z269,Z269⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5264 u117 117),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2187 u122 122),Z6056,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3325,(R Z7357 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z436,(R (R Z4890 u76 76) u117 117),Z436,Z436⟩,⟨(R u63 Z1569 63),(R Z5499 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2417 63),(R Z6468 u99 99),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),(R Z5021 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1776,(R Z5690 u120 120),Z1776,Z1776⟩,⟨Z2671,Z6834,Z2671,Z2671⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1086,Z1086⟩,⟨(R u71 Z2012 71),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7139,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5289 u109 109) u120 120),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2274 108),Z6160,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3375,Z7533,Z3375,Z3375⟩⟩,⟨⟨Z503,(R (R Z4916 u20 20) u84 84),Z503,Z503⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5538 u117 117),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6557 u28 28),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3620,(R Z7745 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z5043 u117 117),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1837,Z5715,Z1837,Z1837⟩,⟨(R u55 Z2722 55),Z6860,(R u55 Z2722 55),(R u55 Z2722 55)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4484 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R (R Z5173 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,(R Z5864 u117 117),Z2055,Z2055⟩,⟨(R (R Z3092 u44 44) u64 64),Z7232,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4811 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1388,(R Z5428 u120 120),Z1388,Z1388⟩,⟨(R Z2316 u61 61),Z6245,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3427,(R Z7595 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨Z1723,(R Z5568 u117 117),Z1723,Z1723⟩,⟨Z2582,Z6680,Z2582,Z2582⟩,⟨Z3671,(R Z7780 u99 99),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5067 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5744 u120 120),Z1888,Z1888⟩,⟨(R u62 Z2789 62),(R Z6894 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3879⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4603,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1163 71),(R Z5219 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z5984,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3207 126),Z7270,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4852 u76 76),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1469 u61 61),Z5476,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2386 126),Z6380,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,(R Z7646 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z652,Z4996,Z652,Z652⟩,⟨Z1753,Z5666,Z1753,Z1753⟩,⟨(R u55 Z2620 55),Z6773,(R u55 Z2620 55),(R u55 Z2620 55)⟩,Z3735⟩,⟨⟨(R Z913 u84 84),(R (R Z5100 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,(R Z5780 u120 120),Z1931,Z1931⟩,⟨(R u55 Z2848 55),(R Z6972 u28 28),(R u55 Z2848 55),(R u55 Z2848 55)⟩,Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31439 ok31439)
