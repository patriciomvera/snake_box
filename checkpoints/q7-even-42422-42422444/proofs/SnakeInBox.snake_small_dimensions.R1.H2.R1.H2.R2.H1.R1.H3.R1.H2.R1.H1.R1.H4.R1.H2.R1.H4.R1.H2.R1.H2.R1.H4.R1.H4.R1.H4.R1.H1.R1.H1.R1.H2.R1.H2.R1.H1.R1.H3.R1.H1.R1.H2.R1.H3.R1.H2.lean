import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s17388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117004865827602486) (lf 57349) (lf 57349)) (node (lf 1396180759362289702) (lf 1044917586854330388) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 6510338081) (lf 3375485)) (node (node (lf 1663115) (lf 8265123239698251857992) (lf 1663115) (lf 1663115)) (node (lf 5436416069) (lf 6493992588950267789338) (lf 5436416069) (lf 5436416069)) (lf 1117024664621465800) (lf 136348770959414)) (node (node (lf 10134634630) (lf 9150639029324633423974) (lf 10134634630) (lf 10134634630)) (node (lf 14027448519) (lf 1044943976341749798) (lf 14027448519) (lf 14027448519)) (lf 974947) (lf 117653515976728)) (node (node (lf 6778298403) (lf 7305793433487435923464) (lf 6778298403) (lf 6778298403)) (lf 991319) (lf 3522857) (lf 9150503880653881835548))) (node (node (node (lf 1597587) (lf 963880277192015930) (lf 1597587) (lf 1597587)) (node (lf 12416589985) (lf 828755799856988180) (lf 12416589985) (lf 12416589985)) (lf 7181492323) (lf 9328459800)) (node (node (lf 1695889) (lf 8855473093253559795784) (lf 1695889) (lf 1695889)) (node (lf 8560226109437932765320) (lf 7453232291282698944544) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1062978719843958954) (lf 1008918475777507404)) (node (node (lf 85231410240267290920763402) (lf 5682263782215928414216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 62127843418185) (lf 891813893100847152) (lf 62127843418185) (lf 62127843418185)) (lf 25233924214) (lf 1117004865827602456)) (node (node (lf 26940786663433) (lf 6272559594774731063308) (lf 26940786663433) (lf 26940786663433)) (lf 8120770585) (lf 3227975) (lf 126450682740776))) (node (node (node (lf 10000375941) (lf 1053959967663112250) (lf 10000375941) (lf 10000375941)) (node (lf 5167980613) (lf 1044919786011836438) (lf 5167980613) (lf 5167980613)) (lf 130307766132901) (lf 85771235426332)) (node (node (lf 11879456905) (lf 8486529206778466173004) (lf 11879456905) (lf 11879456905)) (node (lf 129207314768067) (lf 1044926384021225508) (lf 129207314768067) (lf 129207314768067)) (lf 16175177957) (lf 1035951068658057312)) (node (node (lf 990879889489084564) (lf 7674521149379438624776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8265082710607389065360) (lf 999907981276201030) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3318163) (lf 1117019159478976536)) (node (node (lf 2885984269) (lf 7305631306099873546252) (lf 2885984269) (lf 2885984269)) (lf 6510321755) (lf 3391845) (lf 1008918473160097832))) (node (node (node (lf 79790579942186610048679940) (lf 1117021358502264890) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56630151012419) (lf 1044931880639922198) (lf 56630151012419) (lf 56630151012419)) (lf 1071984270166999206) (lf 123154362794024)) (node (node (lf 12013756563) (lf 8634085152666482901082) (lf 12013756563) (lf 12013756563)) (node (lf 114912724033677) (lf 8781559996377811468324) (lf 114912724033677) (lf 114912724033677)) (lf 16040911055) (lf 85765531074584)) (node (node (lf 15100813469) (lf 6272640657369000624136) (lf 15100813469) (lf 15100813469)) (lf 761925) (lf 3195157) (lf 1026906483658801180)) (node (node (lf 16174686353) (lf 882806691430170636) (lf 16174686353) (lf 16174686353)) (lf 1008927827197264028) (lf 3408241) (lf 1117021358502264872)))) (node (node (node (node (lf 1106053) (lf 1008926169741606966) (lf 1106053) (lf 1106053)) (node (lf 33539064487963) (lf 7305604288900155785236) (lf 33539064487963) (lf 33539064487963)) (lf 123710025212113) (lf 3473789)) (node (node (lf 5167489029) (lf 8855419050058031251528) (lf 5167489029) (lf 5167489029)) (node (lf 114912455614661) (lf 1044926383350136858) (lf 114912455614661) (lf 114912455614661)) (lf 61030076604459) (lf 123154362794042)) (node (node (lf 13745439023113) (lf 747685507328426016) (lf 13745439023113) (lf 13745439023113)) (node (lf 14966972619) (lf 7231916403891613597738) (lf 14966972619) (lf 14966972619)) (lf 811091) (lf 117653516009496)) (node (node (lf 15369281699) (lf 1044942874816839688) (lf 15369281699) (lf 15369281699)) (lf 8120885321) (lf 3522861) (lf 8855419025868775440412))) (node (node (node (lf 872488965) (lf 1035937872303685690) (lf 872488965) (lf 872488965)) (node (lf 5033746499) (lf 909828289731313684) (lf 5033746499) (lf 5033746499)) (lf 15772475619) (lf 109960223064088)) (node (node (lf 1187857) (lf 9150666034429723279432) (lf 1187857) (lf 1187857)) (node (lf 1663051) (lf 7305703374689027883040) (lf 1663051) (lf 1663051)) (lf 7315742821) (lf 1117004867103031372)) (node (node (lf 981870491076804746) (lf 6493920521460625080328) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 123709085573321) (lf 7453367408067613327408) (lf 123709085573321) (lf 123709085573321)) (lf 1007723) (lf 1035945568885194776)) (node (node (lf 1400875) (lf 5682272791614206427148) (lf 1400875) (lf 1400875)) (lf 104576584825608357357961290) (lf 3244369) (lf 117653516009512))) (node (node (node (lf 13221666949) (lf 1026940568519524410) (lf 13221666949) (lf 13221666949)) (node (lf 125907571876035) (lf 1044923084546768918) (lf 125907571876035) (lf 125907571876035)) (lf 1062977070778040484) (lf 981870490002604060)) (node (node (lf 14027202705) (lf 9150621000632472748108) (lf 14027202705) (lf 14027202705)) (node (lf 8634058123378647646346) (lf 8781415881189735350308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1957999) (lf 1117015861950873696)) (node (node (lf 2214846491) (lf 6272586614173472079880) (lf 2214846491) (lf 2214846491)) (node (lf 8855446076609772716176) (lf 1071967774337515594) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3227913) (lf 85765799608348)) (node (node (lf 11068532865974057385996) (lf 7453223273088327909388) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 794717) (lf 3539301) (lf 1117004865827602472))) (node (node (node (lf 900799099506311300) (lf 8265060189303468556360) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127007083520195) (lf 1044942875756363798) (lf 127007083520195) (lf 127007083520195)) (lf 132506789404901) (lf 136348502523944)) (node (node (lf 1946361877) (lf 9150639022727563657306) (lf 1946361877) (lf 1946361877)) (node (lf 8707800064226900869260) (lf 1044928583178731558) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657386792662171728) (lf 1035913683047514136)) (node (node (lf 2886000675) (lf 1044926382142177288) (lf 2886000675) (lf 2886000675)) (lf 6376054807) (lf 3326231) (lf 1116978477548388380)) (node (node (lf 3959840803) (lf 7453367388276404027404) (lf 3959840803) (lf 3959840803)) (lf 12913153249393488019486) (lf 3359091) (lf 123151745237046)))) (node (node (node (node (lf 1597573) (lf 1080987063388209206) (lf 1597573) (lf 1597573)) (node (lf 11585104750433446281242) (lf 7305631310497920057364) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 123709958095008) (lf 85771235328007)) (node (node (lf 702640716170477700) (lf 8634085142770878251080) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 114912455614601) (lf 7453277323980437848090) (lf 114912455614601) (lf 114912455614601)) (lf 109412288167125515646877738) (lf 918844284475113544)) (node (node (lf 1677910025) (lf 999913474740699216) (lf 1677910025) (lf 1677910025)) (node (lf 16040845519) (lf 936849888971980842) (lf 16040845519) (lf 16040845519)) (lf 1859763) (lf 126450682773528)) (node (node (lf 56628540153895) (lf 1044943974328483848) (lf 56628540153895) (lf 56628540153895)) (lf 991329) (lf 3424567) (lf 9150611967044938924060))) (node (node (node (lf 1409392645) (lf 981896874993221690) (lf 1409392645) (lf 1409392645)) (node (lf 13624729795) (lf 8191246162823429537812) (lf 13624729795) (lf 13624729795)) (lf 15772442787) (lf 123154631229464)) (node (node (lf 5435957257) (lf 8486484170782192386124) (lf 5435957257) (lf 5435957257)) (node (lf 58829040083011) (lf 909828290536620064) (lf 58829040083011) (lf 58829040083011)) (lf 7584194637) (lf 1008926172358901850)) (node (node (lf 18143888236557) (lf 7453151213295266594824) (lf 18143888236557) (lf 18143888236557)) (node (lf 132506252353741) (lf 7674755358550294872112) (lf 132506252353741) (lf 132506252353741)) (lf 1941725) (lf 1008926169741606936)) (node (node (lf 11476942986) (lf 6051225687487578062860) (lf 11476942986) (lf 11476942986)) (lf 122610245066955) (lf 3391835) (lf 128649974464552))) (node (node (node (lf 188423) (lf 1026943867054456890) (lf 188423) (lf 188423)) (node (lf 918844288368394372) (lf 1044925283570057238) (lf 918844288368394372) (lf 918844288368394372)) (lf 1892455) (lf 1035913685531148316)) (node (node (lf 1812111379) (lf 9150566962934502342742) (lf 1812111379) (lf 1812111379)) (node (lf 44535388921869) (lf 882806693040783396) (lf 44535388921869) (lf 44535388921869)) (lf 13503516619794991923246) (lf 1080989263955099748)) (node (node (lf 6375596055) (lf 7231844327605877866504) (lf 6375596055) (lf 6375596055)) (node (lf 6107619411) (lf 1044946177378304068) (lf 6107619411) (lf 6107619411)) (lf 3244301) (lf 1008892084880736284)) (node (node (lf 3154468903) (lf 1044926382410612748) (lf 3154468903) (lf 3154468903)) (lf 761885) (lf 3457383) (lf 1117010363385823272))) (node (node (node (lf 1138699) (lf 8855355999663247949896) (lf 1138699) (lf 1138699)) (node (lf 127008023044291) (lf 1044943975268007958) (lf 127008023044291) (lf 127008023044291)) (lf 132506789404873) (lf 117656804573238)) (node (node (lf 10537312389) (lf 8634112177562782056544) (lf 10537312389) (lf 10537312389)) (node (lf 1695823) (lf 1044931881713664038) (lf 1695823) (lf 1695823)) (lf 132507057856721) (lf 3892641816)) (node (node (lf 15235063971) (lf 7305703361494888349704) (lf 15235063971) (lf 15235063971)) (lf 118211661586583) (lf 3178785) (lf 8412616103305648078876)) (node (node (lf 12416606373) (lf 8191246158425383026700) (lf 12416606373) (lf 12416606373)) (lf 15101321431) (lf 3252619) (lf 981894675969933366)))) (node (node (node (node (lf 1204363) (lf 1117019159478976566) (lf 1204363) (lf 1204363)) (node (lf 499741) (lf 1044925283435839508) (lf 499741) (lf 499741)) (lf 1859683) (lf 123154362793995)) (node (node (lf 918820095354028164) (lf 8634103157169387765832) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 128106595131529) (lf 7674755346455666966554) (lf 128106595131529) (lf 128106595131529)) (lf 131407411765419) (lf 1026930675532202056)) (node (node (lf 2214797321) (lf 7231754255613330292744) (lf 2214797321) (lf 2214797321)) (node (lf 62127843434573) (lf 1044942877098541098) (lf 62127843434573) (lf 62127843434573)) (lf 8121147479) (lf 1008916274136809496)) (node (node (lf 126455045701766) (lf 8191291192222633558024) (lf 126455045701766) (lf 126455045701766)) (lf 991257) (lf 3506491) (lf 3892756520))) (node (node (node (lf 9463472261) (lf 1117004865827602490) (lf 9463472261) (lf 9463472261)) (node (lf 15235375299) (lf 5903651740395191353366) (lf 15235375299) (lf 15235375299)) (lf 13134568224772871192612) (lf 131950455947288)) (node (node (lf 10805715085) (lf 8412724216084984234060) (lf 10805715085) (lf 10805715085)) (node (lf 120410416455883) (lf 8781559994178788212768) (lf 120410416455883) (lf 120410416455883)) (lf 893005) (lf 1080983766665396314)) (node (node (lf 85837127663781805736280076) (lf 828744803935240200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 123709085524113) (lf 909834889216999492) (lf 123709085524113) (lf 123709085524113)) (lf 3162371) (lf 1053965465221333016)) (node (node (lf 4094042155) (lf 7305604284502109274124) (lf 4094042155) (lf 4094042155)) (lf 999920078253801626) (lf 3318163) (lf 1026930672914726952))) (node (node (node (lf 1237127) (lf 1117018059967332410) (lf 1237127) (lf 1237127)) (node (lf 1026932878649892996) (lf 7453250300183650320406) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 13208400242012120989734) (lf 9328574504)) (node (node (lf 12013707411) (lf 9150639020528540401750) (lf 12013707411) (lf 12013707411)) (node (lf 114912724082885) (lf 7674728330355460833316) (lf 114912724082885) (lf 114912724082885)) (lf 132507192058063) (lf 1080992562758418538)) (node (node (lf 87046200935750735069642768) (lf 6272631650169745866760) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698569923) (lf 8191291226307494019142) (lf 14698569923) (lf 14698569923)) (lf 3244303) (lf 963856087936057372)) (node (node (lf 62125695688745) (lf 1044928581433901068) (lf 62125695688745) (lf 62125695688745)) (lf 14832853149) (lf 3457387) (lf 1053965465221333032))) (node (node (node (lf 614411) (lf 8412679177889687191624) (lf 614411) (lf 614411)) (node (lf 1646665) (lf 828750302701420570) (lf 1646665) (lf 1646665)) (lf 9150666052579048063176) (lf 125353654517814)) (node (node (lf 30238650343447) (lf 9150621013826612281444) (lf 30238650343447) (lf 30238650343447)) (node (lf 5302214727) (lf 7305793449980110340134) (lf 5302214727) (lf 5302214727)) (lf 1085498367919587504) (lf 125351036780568)) (node (node (lf 12013887651) (lf 891813890416492552) (lf 12013887651) (lf 12013887651)) (lf 122060220711062) (lf 3293473) (lf 8043699236229295472668)) (node (node (lf 12349489316) (lf 6124994653782087483412) (lf 12349489316) (lf 12349489316)) (lf 14967038159) (lf 3449251) (lf 1080973869248479286))))) (node (node (node (node (node (lf 155653) (lf 981902372551442486) (lf 155653) (lf 155653)) (node (lf 1396180759362289686) (lf 5903651739295679725588) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 53332689952801) (lf 3391869)) (node (node (lf 1946296333) (lf 8412697192288196706376) (lf 1946296333) (lf 1946296333)) (node (lf 44535120437257) (lf 7453223280784909303834) (lf 44535120437257) (lf 44535120437257)) (lf 1117024664621449416) (lf 109960491499578)) (node (node (lf 117657878806662) (lf 9150666050922397696102) (lf 117657878806662) (lf 117657878806662)) (node (lf 14966989007) (lf 7674755353052736733222) (lf 14966989007) (lf 14966989007)) (lf 974931) (lf 123151745204248)) (node (node (lf 6778331173) (lf 7453367386077380771848) (lf 6778331173) (lf 6778331173)) (lf 712729) (lf 3162411) (lf 9150548916650155622428))) (node (node (node (lf 1597603) (lf 981894675969933370) (lf 1597603) (lf 1597603)) (node (lf 12349472928) (lf 7453250299084138692628) (lf 12349472928) (lf 12349472928)) (lf 15504023779) (lf 9060139032)) (node (node (lf 1695883) (lf 9150620998433449492552) (lf 1695883) (lf 1695883)) (node (lf 1044945627757707400) (lf 1044926383752790048) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1071985919098699946) (lf 1008918476045942860)) (node (node (lf 85232590831888008332066826) (lf 5903624711100845686792) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 62128917192781) (lf 909828291610361904) (lf 62128917192781) (lf 62128917192781)) (lf 2040040) (lf 981902372551442456)) (node (node (lf 26940786647049) (lf 828743704692031500) (lf 26940786647049) (lf 26940786647049)) (lf 51133398278219) (lf 3260743) (lf 136347495350312))) (node (node (node (lf 11074117765) (lf 1080981565829988410) (lf 11074117765) (lf 11074117765)) (node (lf 55530505183301) (lf 828750302432985110) (lf 55530505183301) (lf 55530505183301)) (lf 128108474179749) (lf 85771235541020)) (node (node (lf 14026940553) (lf 8634103159368411021388) (lf 14026940553) (lf 14026940553)) (node (lf 8043708269824413548682) (lf 6494019616045590200356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175177933) (lf 1053965467167572064)) (node (node (lf 990879889489084556) (lf 1044917586049024008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8855378520966094717072) (lf 127556637884486) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3482023) (lf 1117021358502264856)) (node (node (lf 4094042149) (lf 7453205258689818394636) (lf 4094042149) (lf 4094042149)) (lf 761947) (lf 3424613) (lf 1026932871938015272))) (node (node (node (lf 79791760533807327459983364) (lf 1117024657037197370) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56630687883331) (lf 891813891356016662) (lf 56630687883331) (lf 56630687883331)) (lf 1044962122311188646) (lf 123154631229480)) (node (node (lf 14161240211) (lf 9150593986731289870426) (lf 14161240211) (lf 14161240211)) (node (lf 121510062301325) (lf 6494019617145101828134) (lf 121510062301325) (lf 121510062301325)) (lf 1080995317913796814) (lf 900805692213133336)) (node (node (lf 15100813457) (lf 7231871349203642138632) (lf 15100813457) (lf 15100813457)) (lf 565269) (lf 3162391) (lf 1035913683047759900)) (node (node (lf 16107577488) (lf 909828289194442764) (lf 16107577488) (lf 16107577488)) (lf 1826911) (lf 3441009) (lf 1117024657037197352)))) (node (node (node (node (lf 1138821) (lf 1117012562409111606) (lf 1138821) (lf 1138821)) (node (lf 33539064422427) (lf 7453178241490100633620) (lf 33539064422427) (lf 33539064422427)) (lf 123710025113761) (lf 3506557)) (node (node (lf 5167620109) (lf 9150566955237920948296) (lf 5167620109) (lf 5167620109)) (node (lf 128106595147973) (lf 6494019610548032061466) (lf 128106595147973) (lf 128106595147973)) (lf 109412288176133265261609034) (lf 123154631229498)) (node (node (lf 1677910037) (lf 936836691678330912) (lf 1677910037) (lf 1677910037)) (node (lf 16040714443) (lf 7453277332776530870314) (lf 16040714443) (lf 16040714443)) (lf 811059) (lf 119852807700504)) (node (node (lf 15369281669) (lf 7453376393276635529224) (lf 15369281669) (lf 15369281669)) (lf 5839069209) (lf 3309873) (lf 9150566931048665137180))) (node (node (node (lf 1409359877) (lf 1053952271081603130) (lf 1409359877) (lf 1409359877)) (node (lf 13356277955) (lf 7305793440084505690132) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 117656804573208)) (node (node (lf 2214731789) (lf 9150548943038434689100) (lf 2214731789) (lf 2214731789)) (node (lf 50033081294923) (lf 7453277327278972731424) (lf 50033081294923) (lf 50033081294923)) (lf 7315742797) (lf 1008923973335646294)) (node (node (lf 119857170497674) (lf 828743704423596040) (lf 119857170497674) (lf 119857170497674)) (node (lf 132505178595529) (lf 7453376415266868084784) (lf 132505178595529) (lf 132505178595529)) (lf 1007707) (lf 1053959967663112216)) (node (node (lf 3959775267) (lf 7305586270103599759372) (lf 3959775267) (lf 3959775267)) (lf 104576584825608357357961242) (lf 3473749) (lf 119852807700520))) (node (node (node (lf 13221798021) (lf 1053962166686400570) (lf 13221798021) (lf 13221798021)) (node (lf 125907840344261) (lf 6272631657866327261206) (lf 125907840344261) (lf 125907840344261)) (lf 1044961022799544484) (lf 1008892087498440732)) (node (node (lf 7674638256168252833928) (lf 8855491109851092566092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8634058124478159274122) (lf 7305703376888051138596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856929895) (lf 1117015862219309152)) (node (node (lf 2214846487) (lf 7305604282303086018568) (lf 2214846487) (lf 2214846487)) (node (lf 1728595) (lf 8191246189211708604484) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 900805692213231644)) (node (node (lf 11068532865973654683660) (lf 1044925282898968588) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 6510321741) (lf 3359079) (lf 981902372551442472))) (node (node (node (lf 900799099506311300) (lf 8412634141893413404744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 118211393167559) (lf 7453376400973216923670) (lf 118211393167559) (lf 118211393167559)) (lf 136904835916005) (lf 136348770959400)) (node (node (lf 1946329093) (lf 9150666044325327929434) (lf 1946329093) (lf 1946329093)) (node (lf 8707854109071898132620) (lf 828759099599880230) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657386792662171696) (lf 1053928081825431576)) (node (node (lf 11208532131) (lf 6494019600652427411464) (lf 11208532131) (lf 11208532131)) (lf 5839052823) (lf 3162395) (lf 7527172387765978988572)) (node (node (lf 3959840787) (lf 1044942875085275148) (lf 3959840787) (lf 3959840787)) (lf 123710025195735) (lf 3391859) (lf 136347495383094)))) (node (node (node (node (lf 1204359) (lf 1117015860944044086) (lf 1204359) (lf 1204359)) (node (lf 94905178115550791936065562) (lf 7453205263087864905748) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1013431976714698912) (lf 85770966892555)) (node (node (lf 7526974222789667537028) (lf 8855446071655795523656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128106595147913) (lf 909828290133966874) (lf 128106595147913) (lf 128106595147913)) (lf 131407546245323) (lf 963880280480464968)) (node (node (lf 18143619751945) (lf 5460866824533992112136) (lf 18143619751945) (lf 18143619751945)) (node (lf 1712209) (lf 127555698245674) (lf 1712209) (lf 1712209)) (lf 1728691) (lf 128649974464536)) (node (node (lf 88858040197222780681601030) (lf 7674755336560062316552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 794649) (lf 3359035) (lf 9150620974244193681436))) (node (node (node (lf 2483134469) (lf 1008918473160097850) (lf 2483134469) (lf 2483134469)) (node (lf 14161600707) (lf 1044943975133790228) (lf 14161600707) (lf 14161600707)) (lf 8634112179769926238370) (lf 126452897726488)) (node (node (lf 3288604689) (lf 8634058123372137234508) (lf 3288604689) (lf 3288604689)) (node (lf 58829979623499) (lf 1044942876427452448) (lf 58829979623499) (lf 58829979623499)) (lf 925805) (lf 1008926172627337306)) (node (node (lf 15944730714125) (lf 7674512142180183867400) (lf 15944730714125) (lf 15944730714125)) (node (lf 123709085556881) (lf 8191264192615101841456) (lf 123709085556881) (lf 123709085556881)) (lf 1933532) (lf 1117012562409111576)) (node (node (lf 15704875146) (lf 6272586616372495335436) (lf 15704875146) (lf 15704875146)) (lf 122610245066907) (lf 3440987) (lf 136347495383080))) (node (node (node (lf 319495) (lf 1035951066443415610) (lf 319495) (lf 319495)) (node (lf 8412634141899923931268) (lf 7305658333195195957270) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 65428391780423) (lf 1053928084040663068)) (node (node (lf 1812127763) (lf 9150593984532266614870) (lf 1812127763) (lf 1812127763)) (node (lf 42336231399437) (lf 909828290805055524) (lf 42336231399437) (lf 42336231399437)) (lf 132507192090855) (lf 1117018061242564708)) (node (node (lf 1318945) (lf 7305631303900850290696) (lf 1318945) (lf 1318945)) (node (lf 14698602707) (lf 1044949475913236548) (lf 14698602707) (lf 14698602707)) (lf 3260685) (lf 1116978477548240924)) (node (node (lf 7449468971) (lf 828755799320117260) (lf 7449468971) (lf 7449468971)) (lf 6241755165) (lf 3359083) (lf 1008926169741606952))) (node (node (node (lf 106507) (lf 9150503904843137646664) (lf 106507) (lf 106507)) (node (lf 7896134315035445444742) (lf 1044957169407737878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 136904835915977) (lf 119856096297014)) (node (node (lf 85771907383428) (lf 9150621011627589025888) (lf 85771907383428) (lf 85771907383428)) (node (lf 5436465223) (lf 891813892429758502) (lf 5436465223) (lf 5436465223)) (lf 132507057660081) (lf 112155286634520)) (node (node (lf 11476983971) (lf 7453277314084833198088) (lf 11476983971) (lf 11476983971)) (lf 122060220809414) (lf 3211553) (lf 8486403079600620503068)) (node (node (lf 12416606357) (lf 1044943974596919308) (lf 12416606357) (lf 12416606357)) (lf 15101321423) (lf 3375481) (lf 1008916274136809526)))) (node (node (node (node (lf 1335435) (lf 1117021358502264886) (lf 1335435) (lf 1335435)) (node (lf 1515697) (lf 7305658332095684329492) (lf 1515697) (lf 1515697)) (lf 6913040483) (lf 85770966892568)) (node (node (lf 81605370723245044590002182) (lf 8855464086054305038408) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128107132035209) (lf 6272631663363885400096) (lf 128107132035209) (lf 128107132035209)) (lf 1071986469458690250) (lf 1117002667811340360)) (node (node (lf 1269787) (lf 7305541231908302716936) (lf 1269787) (lf 1269787)) (node (lf 53331750412361) (lf 7453376411968333201450) (lf 53331750412361) (lf 53331750412361)) (lf 8121147447) (lf 1035937872303685656)) (node (node (lf 15436406918) (lf 1044949471886704648) (lf 15436406918) (lf 15436406918)) (lf 8120967241) (lf 3522875) (lf 109955995058216))) (node (node (node (lf 10000343173) (lf 981902372551442490) (lf 10000343173) (lf 10000343173)) (node (lf 8338874188302428700867) (lf 6051225692985136201750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603340847750348836) (lf 136348502523928)) (node (node (lf 11879456909) (lf 8486511192379956658252) (lf 11879456909) (lf 11879456909)) (node (lf 129206375243971) (lf 6272640672762163413028) (lf 129206375243971) (lf 129206375243971)) (lf 16175177963) (lf 1117012563684425818)) (node (node (lf 85837127663780156267462668) (lf 7231799291609604079624) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 132505178546321) (lf 936856486981271620) (lf 132505178546321) (lf 132505178546321)) (lf 3195139) (lf 1080987063388209176)) (node (node (lf 3288686605) (lf 7453178237092054122508) (lf 3288686605) (lf 3288686605)) (lf 990912328639266970) (lf 3342687) (lf 1080973869248479272))) (node (node (node (lf 1368199) (lf 1080990361923141690) (lf 1368199) (lf 1368199)) (node (lf 1630279) (lf 1044928582104989718) (lf 1630279) (lf 1630279)) (lf 131407277777123) (lf 112159514787880)) (node (node (lf 14161191059) (lf 9150666042126304673878) (lf 14161191059) (lf 14161191059)) (node (lf 130306155323595) (lf 7674737337554715590692) (lf 130306155323595) (lf 130306155323595)) (lf 16175194319) (lf 1117021359777448042)) (node (node (lf 10625756950164884652048) (lf 7231862342004387381256) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14698569875) (lf 1044957172628963398) (lf 14698569875) (lf 14698569875)) (lf 3260687) (lf 1008892084880850972)) (node (node (lf 7583703081) (lf 7305703363693911605260) (lf 7583703081) (lf 7583703081)) (lf 15101305037) (lf 3162479) (lf 1117015860944044072))) (node (node (node (lf 1155211) (lf 8486466154184659615816) (lf 1155211) (lf 1155211)) (node (lf 4899528773) (lf 7305631313796454940698) (lf 4899528773) (lf 4899528773)) (lf 1117024664621465828) (lf 128652189450294)) (node (node (lf 47832447000599) (lf 8855491123045232099428) (lf 47832447000599) (lf 47832447000599)) (node (lf 6375989323) (lf 7453367402570055188518) (lf 6375989323) (lf 6375989323)) (lf 1085498367919390896) (lf 128649974317080)) (node (node (lf 15235113123) (lf 909828288926007304) (lf 15235113123) (lf 15235113123)) (lf 999917328870719638) (lf 3162407) (lf 8265060165114212745244)) (node (node (lf 12349489300) (lf 828744804740546580) (lf 12349489300) (lf 12349489300)) (lf 1008928926708973774) (lf 3473785) (lf 1117002666804314166))))) (node (node (node (node (node (lf 548869) (lf 1035945568885194806) (lf 548869) (lf 548869)) (node (lf 11437512780695877238806) (lf 6272586620770541846548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 53332555735073) (lf 3416479)) (node (node (lf 5167521805) (lf 8486484168583169130568) (lf 5167521805) (lf 5167521805)) (node (lf 4899512329) (lf 6272640667264605274138) (lf 4899512329) (lf 4899512329)) (lf 1925227) (lf 112159514787898)) (node (node (lf 14362534022) (lf 9150666053121420951658) (lf 14362534022) (lf 14362534022)) (node (lf 16040730831) (lf 1044946175365038118) (lf 16040730831) (lf 16040730831)) (lf 974899) (lf 136347495350296)) (node (node (lf 55528088969221) (lf 7674728314962298044424) (lf 55528088969221) (lf 55528088969221)) (lf 6510272585) (lf 3260715) (lf 8265123215508996046876))) (node (node (node (lf 7158066364012550996100) (lf 1008916274136809530) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1597507) (lf 7305703368091958116372) (lf 1597507) (lf 1597507)) (lf 15772459235) (lf 9060171800)) (node (node (lf 1695879) (lf 8855491107652069310536) (lf 1695879) (lf 1695879)) (node (lf 1044949476249747592) (lf 6494019613846566944800) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1941613) (lf 1026932874555457612)) (node (node (lf 85772310036618) (lf 6051198663690790535176) (lf 85772310036618) (lf 85772310036618)) (node (lf 62128917192777) (lf 127555698294832) (lf 62128917192777) (lf 62128917192777)) (lf 16712007864) (lf 1008923970718318616)) (node (node (lf 1333091880732508196) (lf 7305577262904345001996) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 52232909840411) (lf 3293511) (lf 109955995090984))) (node (node (node (lf 13221601413) (lf 1117010363385823290) (lf 13221601413) (lf 13221601413)) (node (lf 6778593349) (lf 7305631311597431685142) (lf 6778593349) (lf 6778593349)) (lf 130307497435301) (lf 85771235573788)) (node (node (lf 11879587985) (lf 8855464088253328293964) (lf 11879587985) (lf 11879587985)) (node (lf 8634004080183119200394) (lf 7453250307880231714852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15906676941) (lf 1053965467436007520)) (node (node (lf 990878240020267148) (lf 5903651732698609958920) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8855446076609906966672) (lf 936859785516154954) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3178761) (lf 1117024657037197336)) (node (node (lf 3288637453) (lf 6272631652368769122316) (lf 3288637453) (lf 3288637453)) (lf 6241869901) (lf 3457381) (lf 1053954470104891432))) (node (node (node (lf 79791760605869320014209030) (lf 7896125307828606435400) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 98530627489893313900199942) (lf 909828289865531414) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1071984270166769830) (lf 125353654517800)) (node (node (lf 1220629) (lf 9150612001129799385178) (lf 1220629) (lf 1220629)) (node (lf 130306155323533) (lf 7231889380094826070054) (lf 130306155323533) (lf 130306155323533)) (lf 1974385) (lf 1008892084880637976)) (node (node (lf 123156108116112) (lf 7305658325498614562824) (lf 123156108116112) (lf 123156108116112)) (lf 1531274456344330260) (lf 3227927) (lf 1053928081825677340)) (node (node (lf 1466419) (lf 936849886958714892) (lf 1466419) (lf 1466419)) (lf 53332690034775) (lf 3457393) (lf 109955995090998)))) (node (node (node (node (lf 1204357) (lf 1035951066443415606) (lf 1204357) (lf 1204357)) (node (lf 32439015923739) (lf 6272613642368306118676) (lf 32439015923739) (lf 32439015923739)) (lf 123709890896033) (lf 3539325)) (node (node (lf 81000833945388945089052676) (lf 8412724213885960978504) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 110514274869385) (lf 7453250302382673575962) (lf 110514274869385) (lf 110514274869385)) (lf 109412288176133265261609002) (lf 128652189450298)) (node (node (lf 18143619768329) (lf 909817292937314340) (lf 18143619768329) (lf 18143619768329)) (node (lf 14966972615) (lf 1044931881982099498) (lf 14966972615) (lf 14966972615)) (lf 13651140118577370775602) (lf 123151745237016)) (node (node (lf 125355399856260) (lf 7674737322161552801800) (lf 125355399856260) (lf 125355399856260)) (lf 8120885273) (lf 3359031) (lf 8855446047466539712540))) (node (node (node (lf 2483101701) (lf 1080973869248479290) (lf 2483101701) (lf 2483101701)) (node (lf 13624713411) (lf 1044942875622146068) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 119855827861528)) (node (node (lf 2214731785) (lf 8265123241897275113548) (lf 2214731785) (lf 2214731785)) (node (lf 58829174317131) (lf 1044931881311010848) (lf 58829174317131) (lf 58829174317131)) (lf 893035) (lf 1117010364392734806)) (node (node (lf 1286173) (lf 7231790284410349322248) (lf 1286173) (lf 1286173)) (node (lf 123709085556937) (lf 7674737344151785357360) (lf 123709085556937) (lf 123709085556937)) (lf 1007675) (lf 1080981565829988376)) (node (node (lf 7181131819) (lf 7453160222693544607756) (lf 7181131819) (lf 7181131819)) (lf 104576584816600607743361050) (lf 3490133) (lf 123151745237032))) (node (node (node (lf 1105927) (lf 1080983764853276730) (lf 1105927) (lf 1105927)) (node (lf 125907571875973) (lf 7305649325995941199894) (lf 125907571875973) (lf 125907571875973)) (lf 1062975421309026468) (lf 1008892087766876188)) (node (node (lf 1204243) (lf 9150639015030982262860) (lf 1204243) (lf 1204243)) (node (lf 1679437) (lf 7453277329477995986980) (lf 1679437) (lf 1679437)) (lf 62129856929839) (lf 1053967666190827620)) (node (node (lf 6375612447) (lf 7453178234893030866952) (lf 6375612447) (lf 6375612447)) (node (lf 712787) (lf 1044943978355015748) (lf 712787) (lf 712787)) (lf 3178765) (lf 918820090991149084)) (node (node (lf 3288719403) (lf 7305658327697637818380) (lf 3288719403) (lf 3288719403)) (lf 6510321693) (lf 3408231) (lf 1035945568885194792))) (node (node (node (lf 109960357789828) (lf 8486421118188385828936) (lf 109960357789828) (lf 109960357789828)) (node (lf 127007486189767) (lf 7674737329858134196246) (lf 127007486189767) (lf 127007486189767)) (lf 128108608659657) (lf 9328607286)) (node (node (lf 10182728842672787832836) (lf 8634103170363527299168) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8707854107422429315212) (lf 7305703377987562766374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510795824) (lf 1080949679992307736)) (node (node (lf 11476967587) (lf 7453250292487068925960) (lf 11476967587) (lf 11476967587)) (lf 52232641372183) (lf 3277083) (lf 8043681221830785957916)) (node (node (lf 1466531) (lf 7453376395475658784780) (lf 1466531) (lf 1466531)) (lf 15101321435) (lf 3424627) (lf 918844280247222326)))) (node (node (node (node (lf 1335431) (lf 1035953265466703926) (lf 1335431) (lf 1335431)) (node (lf 499771) (lf 1044923084412551188) (lf 499771) (lf 499771)) (lf 123709957996704) (lf 9328459783)) (node (node (lf 918813498284261508) (lf 9150593976835685220424) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 128107132035269) (lf 7305793443383040573466) (lf 128107132035269) (lf 128107132035269)) (lf 130307900137643) (lf 981894679258415176)) (node (node (lf 2214797333) (lf 5682227753418909384712) (lf 2214797333) (lf 2214797333)) (node (lf 44535523156041) (lf 7305793452179133595690) (lf 44535523156041) (lf 44535523156041)) (lf 15168323762) (lf 136347495383064)) (node (node (lf 88859811084653856798556166) (lf 8191264170624869285896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 991305) (lf 3440955) (lf 9150638988642703196188))) (node (node (node (lf 4630618117) (lf 1053954470104891450) (lf 4630618117) (lf 4630618117)) (node (lf 15235342531) (lf 7674755343157132083220) (lf 15235342531) (lf 15235342531)) (lf 1603340847750594628) (lf 128651921014808)) (node (node (lf 5436219409) (lf 8855419052257054507084) (lf 5436219409) (lf 5436219409)) (node (lf 58829979607107) (lf 7674755349754201849888) (lf 58829979607107) (lf 58829979607107)) (lf 7315693645) (lf 1026940571136852058)) (node (node (lf 18143888187405) (lf 8191020976244990836744) (lf 18143888187405) (lf 18143888187405)) (node (lf 132505178579089) (lf 1044946176036126768) (lf 132505178579089) (lf 132505178579089)) (lf 1958111) (lf 1026943867054456856)) (node (node (lf 128654337392778) (lf 6493947545257412608012) (lf 128654337392778) (lf 128654337392778)) (lf 999920078253867210) (lf 3473755) (lf 918844280247222312))) (node (node (node (lf 581639) (lf 1053965465221333050) (lf 581639) (lf 581639)) (node (lf 1026930679425286276) (lf 7453232285785140805654) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13208400242012121219110) (lf 1080949681804935196)) (node (node (lf 10134659219) (lf 9150611998930776129622) (lf 10134659219) (lf 10134659219)) (node (lf 44535388872717) (lf 127555698196516) (lf 44535388872717) (lf 44535388872717)) (lf 16175194347) (lf 1117019160754192486)) (node (node (lf 53328528777241) (lf 7453205256490795139080) (lf 53328528777241) (lf 53328528777241)) (node (lf 14430134467) (lf 1044957172494745668) (lf 14430134467) (lf 14430134467)) (lf 3162383) (lf 85765799723036)) (node (node (lf 7449468967) (lf 7231889365801174908940) (lf 7449468967) (lf 7449468967)) (lf 15101305051) (lf 3391851) (lf 1117012562409111592))) (node (node (node (lf 221195) (lf 8043744296414825070664) (lf 221195) (lf 221195)) (node (lf 8486430125394151096454) (lf 6272613645666841002010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132506789388489) (lf 123154362794038)) (node (node (lf 1237015) (lf 9150639026026098540640) (lf 1237015) (lf 1237015)) (node (lf 6376005711) (lf 909828290939273254) (lf 6376005711) (lf 6376005711)) (lf 132506789224625) (lf 119852807553048)) (node (node (lf 12013854883) (lf 1044931879700398088) (lf 12013854883) (lf 12013854883)) (lf 122060220809366) (lf 3244321) (lf 8855337961075482624028)) (node (node (lf 12013838485) (lf 7674755338759085572108) (lf 12013838485) (lf 12013838485)) (lf 14967070935) (lf 3408249) (lf 1026930672914726966)))) (node (node (node (node (lf 1597579) (lf 1117024657037197366) (lf 1597579) (lf 1597579)) (node (lf 1515681) (lf 7453232284685629177876) (lf 1515681) (lf 1515681)) (lf 7181475939) (lf 85771235328024)) (node (node (lf 1187979) (lf 9150611991234194735176) (lf 1187979) (lf 1187979)) (node (lf 1044949476249747652) (lf 7453223284083444187168) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1071986469458690218) (lf 1117002668079775816)) (node (node (lf 32437673631771) (lf 7453115184498247565320) (lf 32437673631771) (lf 32437673631771)) (node (lf 62127843434569) (lf 7674755355251759988778) (lf 62127843434569) (lf 62127843434569)) (lf 7986798679) (lf 1117002666804314136)) (node (node (lf 26940786663461) (lf 1044957168468213768) (lf 26940786663461) (lf 26940786663461)) (lf 6510157849) (lf 3350935) (lf 117653515976744))) (node (node (node (lf 11074084997) (lf 1008923970718318650) (lf 11074084997) (lf 11074084997)) (node (lf 1613893) (lf 6272586621870053474326) (lf 1613893) (lf 1613893)) (lf 128108474425509) (lf 136348770959384)) (node (node (lf 14026940557) (lf 8855446073854818779212) (lf 14026940557) (lf 14026940557)) (node (lf 129207314784459) (lf 7305658340891777351716) (lf 129207314784459) (lf 129207314784459)) (lf 15906726117) (lf 1026943869403299936)) (node (node (lf 88521223348365) (lf 7305586267904576503816) (lf 88521223348365) (lf 88521223348365)) (node (lf 132506252353681) (lf 909835988728627270) (lf 132506252353681) (lf 132506252353681)) (lf 3227907) (lf 1117015860944044056)) (node (node (lf 7315267627) (lf 6272613637970259607564) (lf 7315267627) (lf 7315267627)) (lf 999919527894007962) (lf 3514795) (lf 963882476215304232))) (node (node (node (lf 1630343) (lf 1117019159478976570) (lf 1630343) (lf 1630343)) (node (lf 43435608825923) (lf 7305703369191469744150) (lf 43435608825923) (lf 43435608825923)) (lf 131407277777095) (lf 117656804573224)) (node (node (lf 10403111059) (lf 8412724223781565628506) (lf 10403111059) (lf 10403111059)) (node (lf 121510062301381) (lf 7674755351953225105444) (lf 121510062301381) (lf 121510062301381)) (lf 16040943847) (lf 1117024658312331376)) (node (node (lf 10625756950164884619280) (lf 7453223270889304653832) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 981902380672499858) (lf 3293455) (lf 1116978477548355612)) (node (node (lf 62125695639569) (lf 7453277316283856453644) (lf 62125695639569) (lf 62125695639569)) (lf 15101304989) (lf 3285391) (lf 1117018059967332392))) (node (node (node (lf 1269899) (lf 8634040106774604464200) (lf 1269899) (lf 1269899)) (node (lf 5436416071) (lf 7453205266386399789082) (lf 5436416071) (lf 5436416071)) (lf 1080992019110461640) (lf 131950724382774)) (node (node (lf 84022336846697872777953286) (lf 9150639028225121796196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449731147) (lf 7453376409769309945894) (lf 7449731147) (lf 7449731147)) (lf 1085498367650955440) (lf 136347495235608)) (node (node (lf 1351717) (lf 936849886690279432) (lf 1351717) (lf 1351717)) (lf 794711) (lf 3309863) (lf 8412634117704157593628)) (node (node (lf 11946721428) (lf 7305586274501646270484) (lf 11946721428) (lf 11946721428)) (lf 1843297) (lf 3187075) (lf 981896874993221686))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117010363385823286) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2039993) (lf 828747003763834900) (lf 2039993) (lf 2039993)) (lf 6510223393) (lf 3441021)) (node (node (lf 1946263557) (lf 8634058121173113978952) (lf 1946263557) (lf 1946263557)) (node (lf 5436416009) (lf 7453232287984164061210) (lf 5436416009) (lf 5436416009)) (lf 61030076801099) (lf 119856096297018)) (node (node (lf 18143619768341) (lf 909811795379175450) (lf 18143619768341) (lf 18143619768341)) (node (lf 13893198023) (lf 1044949473899970598) (lf 13893198023) (lf 13893198023)) (lf 1007715) (lf 109955995090968)) (node (node (lf 6778298373) (lf 8191237149027105013768) (lf 6778298373) (lf 6778298373)) (lf 6510272537) (lf 3457325) (lf 8412697168098940895260))) (node (node (node (lf 1089541) (lf 1026930672914726970) (lf 1089541) (lf 1089541)) (node (lf 4765294659) (lf 7453277320681902964756) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 9328607256)) (node (node (lf 113259362467974) (lf 9150639012831959007304) (lf 113259362467974) (lf 113259362467974)) (node (lf 1044949476249731208) (lf 7453250305681208459296) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7584194667) (lf 1053954472319729740)) (node (node (lf 119857237680266) (lf 6124985639985762959368) (lf 119857237680266) (lf 119857237680266)) (node (lf 101553310987325458780586000) (lf 7305793455477668479024) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2039992) (lf 1026938369496236056)) (node (node (lf 1333091880732491784) (lf 7453151215494289850380) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 50033349713947) (lf 3490125) (lf 112155286781992))) (node (node (node (lf 11074183301) (lf 1008926169741606970) (lf 11074183301) (lf 11074183301)) (node (lf 6778626117) (lf 7453205264187376533526) (lf 6778626117) (lf 6778626117)) (lf 1062977070778040516) (lf 918820095219302428)) (node (node (lf 14027071633) (lf 9150611993433217990732) (lf 14027071633) (lf 14027071633)) (node (lf 8634058124478226456714) (lf 1044928583044513828) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1080994218402152652) (lf 1080987064931844192)) (node (node (lf 990879889489035404) (lf 6051225685288554807304) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8855446076609906933904) (lf 127556906319946) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3211529) (lf 85765531172892)) (node (node (lf 11068532865974057386020) (lf 6493992581253686394892) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 6241869853) (lf 3506533) (lf 1080976068271767592))) (node (node (node (lf 79174032212100) (lf 8043699260418551283784) (lf 79174032212100) (lf 79174032212100)) (node (lf 98531217785703672605851654) (lf 7305793441184017317910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071983720075411622) (lf 128652189450280)) (node (node (lf 1946329107) (lf 9150621008329054142554) (lf 1946329107) (lf 1946329107)) (node (lf 8117504253868195217548) (lf 7453250308979743342630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129856716849) (lf 1026906483658555416)) (node (node (lf 2617548835) (lf 7453232278088559411208) (lf 2617548835) (lf 2617548835)) (lf 1761367) (lf 3277079) (lf 1080949679992553500)) (node (node (lf 3959873587) (lf 7305793435686459179020) (lf 3959873587) (lf 3959873587)) (lf 52232909938767) (lf 3482023) (lf 117653516009526)))) (node (node (node (node (lf 1335429) (lf 1053965465221333046) (lf 1335429) (lf 1335429)) (node (lf 11585104750433446281258) (lf 828750302298767380) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 123709958095056) (lf 3383707)) (node (node (lf 112710479126669) (lf 8486511190180933402696) (lf 112710479126669) (lf 112710479126669)) (node (lf 128107132035271) (lf 8781415875692177211418) (lf 128107132035271) (lf 128107132035271)) (lf 109412288176133265261412394) (lf 136348770959418)) (node (node (lf 2214797335) (lf 114361558327376) (lf 2214797335) (lf 2214797335)) (node (lf 16040714439) (lf 909828291207708714) (lf 16040714439) (lf 16040714439)) (lf 1859795) (lf 125351036928024)) (node (node (lf 30239321546787) (lf 8191246156226359771144) (lf 30239321546787) (lf 30239321546787)) (lf 794697) (lf 3408183) (lf 9150593952646429409308))) (node (node (node (lf 4630585349) (lf 1117002666804314170) (lf 4630585349) (lf 4630585349)) (node (lf 14161584323) (lf 7674737328758622568468) (lf 14161584323) (lf 14161584323)) (lf 15772442819) (lf 123154362794008)) (node (node (lf 3288473609) (lf 8412697194487219961932) (lf 3288473609) (lf 3288473609)) (node (lf 50032947060803) (lf 891813892027105312) (lf 50032947060803) (lf 50032947060803)) (lf 7584194661) (lf 1117010364661170262)) (node (node (lf 18143888236565) (lf 7305577260705321746440) (lf 18143888236565) (lf 18143888236565)) (node (lf 132505178579145) (lf 1044943977012838448) (lf 132505178579145) (lf 132505178579145)) (lf 1711434935858593852) (lf 1117010363385823256)) (node (node (lf 90068884532267569981440010) (lf 1044917586317459468) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 122610379350219) (lf 3359067) (lf 126450682773544))) (node (node (node (lf 73735) (lf 1117012562409111610) (lf 73735) (lf 73735)) (node (lf 1026932878649893058) (lf 7453223278585886048278) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1062977070777794724) (lf 1026906486276390940)) (node (node (lf 1543675923) (lf 9150666036628746534988) (lf 1543675923) (lf 1543675923)) (node (lf 44535388921925) (lf 1044931881579446308) (lf 44535388921925) (lf 44535388921925)) (lf 13503521126143666798638) (lf 1053967666459263076)) (node (node (lf 2080595991) (lf 828750301493461000) (lf 2080595991) (lf 2080595991)) (node (lf 745555) (lf 7674755369545411149892) (lf 745555) (lf 745555)) (lf 3195149) (lf 963856087935942684)) (node (node (lf 3288719399) (lf 7453232280287582666764) (lf 3288719399) (lf 3288719399)) (lf 761933) (lf 3424615) (lf 1053959967663112232))) (node (node (node (lf 109960827576454) (lf 8633995070778330677320) (lf 109960827576454) (lf 109960827576454)) (node (lf 127008023060679) (lf 8191246163922941165590) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803303) (lf 112159514787894)) (node (node (lf 10537312403) (lf 9150612004428334268512) (lf 10537312403) (lf 10537312403)) (node (lf 8707854109071898083468) (lf 7453277330577507614758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657386792527724592) (lf 1116978477548142616)) (node (node (lf 12013838499) (lf 7231916385199915925512) (lf 12013838499) (lf 12013838499)) (lf 122609976631495) (lf 3522845) (lf 8265042150715703230492)) (node (node (lf 1466515) (lf 7674737324360576057356) (lf 1466515) (lf 1466515)) (lf 123710025162959) (lf 3473779) (lf 963880277192015926)))) (node (node (node (node (lf 1597575) (lf 1117018059967332406) (lf 1597575) (lf 1597575)) (node (lf 4094124061) (lf 7453223277486374420500) (lf 4094124061) (lf 4094124061)) (lf 123709823778976) (lf 9328574471)) (node (node (lf 918820095555379338) (lf 8486529204579442917448) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 114912455598217) (lf 1044942876024799258) (lf 114912455598217) (lf 114912455598217)) (lf 131407411962059) (lf 1008916276754251848)) (node (node (lf 1677893641) (lf 5903588682303826657288) (lf 1677893641) (lf 1677893641)) (node (lf 53331750412365) (lf 7453367404769078444074) (lf 53331750412365) (lf 53331750412365)) (lf 8121147495) (lf 963880277192015896)) (node (node (lf 11208507526) (lf 8781559980984648679432) (lf 11208507526) (lf 11208507526)) (lf 598041) (lf 3473723) (lf 9150666010240467468316))) (node (node (node (lf 4630683653) (lf 1080976068271767610) (lf 4630683653) (lf 4630683653)) (node (lf 14161633475) (lf 1044946174157078548) (lf 14161633475) (lf 14161633475)) (lf 1603340847750594596) (lf 128652189450264)) (node (node (lf 9731940489) (lf 9150566957436944203852) (lf 9731940489) (lf 9731940489)) (node (lf 113813212455107) (lf 8191264183819008819232) (lf 113813212455107) (lf 113813212455107)) (lf 893029) (lf 1053962168901124186)) (node (node (lf 51129505521685) (lf 1044916486537379848) (lf 51129505521685) (lf 51129505521685)) (node (lf 132506252353737) (lf 8781560002974881234992) (lf 132506252353737) (lf 132506252353737)) (lf 1949918) (lf 1035951066443415576)) (node (node (lf 3288686629) (lf 828747003226963980) (lf 3288686629) (lf 3288686629)) (lf 999920078253867162) (lf 3490139) (lf 981894675969933352))) (node (node (node (lf 1122439) (lf 1117015860944044090) (lf 1122439) (lf 1122439)) (node (lf 1026932878448541828) (lf 8191102048734865047574) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13208400238163494748198) (lf 1116978478823964700)) (node (node (lf 10403094675) (lf 9150621006130030886998) (lf 10403094675) (lf 10403094675)) (node (lf 100344827939109294114947140) (lf 7453367401470543560740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175194343) (lf 1080992562489983082)) (node (node (lf 10625473221738958618640) (lf 1044923083607244808) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430134419) (lf 1071984267817238596) (lf 14430134419) (lf 14430134419)) (lf 3211535) (lf 918820090991263772)) (node (node (lf 1450033) (lf 7453250294686092181516) (lf 1450033) (lf 1450033)) (lf 14832853197) (lf 3441003) (lf 1026943867054456872))) (node (node (node (lf 352267) (lf 8265105225299742343240) (lf 352267) (lf 352267)) (node (lf 8486466157489704943750) (lf 6493974574551758274586) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 136905372803273) (lf 123154631229494)) (node (node (lf 30238247673875) (lf 9150666047623862812768) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449747535) (lf 127555698212902) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587536) (lf 123151745089560)) (node (node (lf 15235080355) (lf 882806691161735176) (lf 15235080355) (lf 15235080355)) (lf 118211594469526) (lf 3277089) (lf 9150485866255372320796)) (node (node (lf 12416491669) (lf 1044946173620207628) (lf 12416491669) (lf 12416491669)) (lf 14967070927) (lf 3424633) (lf 1053952271081603126)))) (node (node (node (node (lf 1335443) (lf 918844280247222330) (lf 1335443) (lf 1335443)) (node (lf 1450145) (lf 1044926382947483668) (lf 1450145) (lf 1450145)) (lf 6778806339) (lf 9060024344)) (node (node (lf 1187975) (lf 8634112164368642523208) (lf 1187975) (lf 1187975)) (node (lf 936859236700815496) (lf 7305658338692754096160) (lf 936859236700815496) (lf 936859236700815496)) (lf 1071986469458493610) (lf 981896878281670732)) (node (node (lf 50031738724379) (lf 5534689829625983565832) (lf 50031738724379) (lf 50031738724379)) (node (lf 53331750395977) (lf 1044946175633473578) (lf 53331750395977) (lf 53331750395977)) (lf 7986798647) (lf 1008918473160097816)) (node (node (lf 22542605918217) (lf 1071984263790706696) (lf 22542605918217) (lf 22542605918217)) (lf 8120967193) (lf 3547567) (lf 123151745204264))) (node (node (node (lf 13221568645) (lf 1035945568885194810) (lf 13221568645) (lf 13221568645)) (node (lf 4899512387) (lf 7305604289999667413014) (lf 4899512387) (lf 4899512387)) (lf 130307766132933) (lf 85770966990876)) (node (node (lf 10805715081) (lf 9150593979034708475980) (lf 10805715081) (lf 10805715081)) (node (lf 129206509461699) (lf 7453232293481722200100) (lf 129206509461699) (lf 129206509461699)) (lf 15906726093) (lf 1026943869671735392)) (node (node (lf 720662262378037388) (lf 7453160220494521352200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8855446076609906966728) (lf 936857586492899398) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3260675) (lf 1117018059967332376)) (node (node (lf 4093992997) (lf 828750301761896460) (lf 4093992997) (lf 4093992997)) (lf 1810525) (lf 3375461) (lf 981896874993221672))) (node (node (node (lf 1122313) (lf 1080992560946430010) (lf 1122313) (lf 1122313)) (node (lf 47834057990211) (lf 7453277321781414592534) (lf 47834057990211) (lf 47834057990211)) (lf 1071984270166999238) (lf 119856096297000)) (node (node (lf 12013723795) (lf 8486511200076538052698) (lf 12013723795) (lf 12013723795)) (node (lf 130306155323589) (lf 8191264186018032074788) (lf 130306155323589) (lf 130306155323589)) (lf 16040943823) (lf 85764591550488)) (node (node (lf 10805813393) (lf 1044925282630533128) (lf 10805813393) (lf 10805813393)) (lf 6241804357) (lf 3178773) (lf 1008892084880883740)) (node (node (lf 11216124826914795094032) (lf 1044931879968833548) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 14832738461) (lf 3309935) (lf 1117019159478976552))) (node (node (node (lf 1400971) (lf 9150548940839411433544) (lf 1400971) (lf 1400971)) (node (lf 4899528713) (lf 6272631660065350516762) (lf 4899528713) (lf 4899528713)) (lf 1117020816129425608) (lf 136348502523958)) (node (node (lf 84023517438318590189256710) (lf 9150666049822886068324) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14027448523) (lf 7674737338654227218470) (lf 14027448523) (lf 14027448523)) (lf 1085497268139327664) (lf 3892756504)) (node (node (lf 55528088969251) (lf 127555697967112) (lf 55528088969251) (lf 55528088969251)) (lf 712777) (lf 3457321) (lf 8855355975473992138780)) (node (node (lf 12349374612) (lf 7453160227091591118868) (lf 12349374612) (lf 12349374612)) (lf 6510338129) (lf 3219847) (lf 1008918473160097846))))))
set_option maxRecDepth 524288 in
private def p17388 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x183250ec44304a9183657a8abf17ca183455f455f8abe03b2307c5af0329183602185df04f20a1413f82870c1a2bea2a9c1490aa615dc0ab46098bfe2a84302860912cd182e50e810d17862952304caf50c12182c50e460d96062bf422182e10456094a305c1b717cd0576069810d029215145ec815d024518260a4812f022600ac5fd460587ca1612301c37f011917fe10e8af48bfb0fc429b45618ac2018205fc0bf0bf300ec5c145f183ee2a722f6c5a70c0d026e05a809a809f013c5e7457d80a615f22a6c0ab0a99179e0a58ba68bbf03445e0449187be099207ec14b01f9019e0608066891f052c5e64061809e0182031c04f00c501960278064891b14a4247448b8a5212421d4c5290919099e294848a832b14ac1d4412180ea04820c9c0530325048e03a812280ab015413340ff80a60652046c05101fd01ce039808c8bbb0c8c5ae41af80ee06ba107c52d041d0eb629583ac875714ac1d542138a5a084a108c52d0421176e2fc85ec8b9f17e42e745918bf216422e1c5f90b85176630286028a7b17c429e45bd8bfa2f2a29cc5fd0a71167e2fe85da8b37167c2cd45898b3e16222c0c59f0b0115be2cf856e8b5b16f42d645a78b7a169a2e9c5e70bb117462f385d08b8b179c2e2453f8c1e14fa2e5c60f0ba516ee30785ca8b3b16742dd45b98b72177a2bbc5dd0aed14ee2ff853a8a5f183429746078c1614ba301c6030a5d1806300852e8bdf182429745e98c0e14ba286c5ef0a1914fe2f4850c800f14fc003453d8a7a001a29dc53b000d14e629c800697f702b40278bfa852301741484b81818e2e02161c0810585026603d8098812b01ec04a42c581020b12164c0810591066602d81988337016c0cd41b180fe06c20d9c07f036505ce03f8172836b01fc0da427580ba09d2082c059020901be02b806e812701ec049409780f6025a081c059020501ae02b806a824b01f4092412980fa04a2139c05d04e5162e061858a975f05245d74bfb977a01825fcc1f713912fde0dd89a697eb06ec48e4bed815e00ac0688bec979f101c1438bce97e707dc5624bf185c20d0a5d7c0af022604bc5de8bae97df02bc5f6c561175d161e2f3858697d706dc0fb8a8297d302bc5d74b73831a15ae26285328ac702e4048c07b0121155609f86de8a931524098812f134d15264e181331425100e0dd81b713910f9601c80b717050576069814f015e01d42a285490bfa17c42b1856b0aea2f340908159041606f41f283c116e5026e04d84030aaa17f42b8815c97cf07dc55f4be583ee28725f1c1f7144d0986112826106ce11441788be1965609de02e827697bf26ec0dd8a8c8b0b06ec4e7456d8b0a15b25eec1bb13592f6e59181a112f5168e01e85a297b317f42b540fd819e041c07e409b816a0bd404d4bd780722e122adc55b01352f5601e8b8497a703245e8c303014d0b1e04082c6859702041654bcf80ca2ecc0ae4bcd809e043407f4bcb8aaa026a2bec57d032917ae30285eb0a192f26027819f005a01825cecb9d00c92f1e0968158978b089c1798ba5800e026c5d2853a9787035408045578aae026a5e0c02b009e02b409780630ac315840764bbf825a055a5decbb302ad2eee5d885508b0b17742c24bad80f602ec5d64bb98a4214bc2fa86050c0515fe2f3857e8b6318142d845f78bf217da2aec55d013520d61918834976f088c09ec0b9027915862b085ff0a8d2ed618280a68203016408045838bfa160a5d9c575176317c42a44baf80a606845d745938c1e164a5d7c02b00c1153e2ff854e96e314342978b710bd12e7e2868b9f0b7d2eb60218090975705841114b9b80a62e6a2a6c1490262026c04685550bfa15322acc559013516862f885a0973705a40ca458b807a0a6a2b2c5f10ac915062a0858a827b01ec09e8b9a975317f42b14ba780a200b4056810d00c22e7604d8b9d0a89065e02d81968af717f42bd4ba58bfe155a093c07d024d2e8e0768573174317fc2b04b9f8c1e17a2033c03900cd175630285d48afb15f404d85410ab904ae03e80dd02552e762fe85549737010404845e580b605ac0cb406d80ae01b22a1c5430bc901a601f806882ef01f4095417582ea05dc28a415f87be057a5ccc4730a452e5e0b780248b1b183c2c64b9587ae14ca2f6c5ed0a192e4e19a84fa8b6f031c11145998b6e16f42cc45af8c1e16ba5c8c46f0a452e3e23b852286930d2428a4b8d83c2029a1a4c01f004210ca0afc15f011e050a19fc33f01420d225bfc00d004209422d1c0570182019a132c3db02c900161188b7e800702840b24001800a000c00082f304fa0dac13280ff0b46159e2ee8566971712bc21d81718a5e170c2fc860682df05bc0b885149713036c1ae4b878a1e0dd25c2c0bf1707015c033429b80ae0a6c0354b8188160c0c1a34b7f81020c1c161440d881a14ca5bec4090a650a5e040822d16f90a26180805d051208ac13a406980ae030c14b806896fb0b6417f82c285230c04148827296f70d541ab851303f22de60c5818900492dde1ef853296eb0ea45b9c52f0b5e2dc6307860082e705cc0d84b6f8a5612ac159848e96db148421b8b6b8bea170630285c096d3071c5b3c52f0b0e179c3044b6587b614ca5b1c52b078a0acc1d64b6186520ce40534b5f8a1e065c23143e5878214ac1f2835107512d7625883cb05ad) (ReplayFast.packedGroup 6 0x44eb896d006e009c01a8b1700da0a6458f40378002275c4b680b3006e06745628b1f007a162c58e813100da0a642a98b1705aa01ca01bc00113ae04c40a989d70dbe04fc0e28bf2800300040dd810f135a2f0c08a89a6800305a40e7805300d206740668001035e06ec01389f7135a2f0c03689a7053200dc4f4400180a6073c0b4819d019a2fd40dd8027029227dc4e4858b13ea01b4149800113d903360a48075016606ec48e89f7139200f42c589f5037a26b4080806d019a05720dec58b13ea00f40a4807501a601b40aec299052627a45e289ec80d301a40ae41af923a24fc0188bc3126105760ae8bc317b905760a985490aa901a6034802717ea05740618b8282bb05740fb840282bb052403a80b302a6073c0298549027e2fdc018803713ea27a4203800102b227b42b8828d0b7a1d2c18e81de80d306ec48e819302ba269c034836313d1064e0db8bf882bb034c0a480b302a615240dd89f5134e101c2ae415b81362f7c08e821d154d04de08b8a22816b2a1c2c28ae6813701ec1f2809b15de2a44585897300a605a40e88075043a2aac0a480ad029e02d459880bd02b6067c5668b35026e057452f80591786289c068812f0abe15e42de415d81a6053c056814900ea03b40ae80630a8a2ea42de8539011a0bc4112836704be09cc595415d80ea0524069814f01da2b3405681f7144e04bc2af8ba90b7a14e4046822506ce057412e8b2a82bb0c04139415b817a053c056814900ea0744029807b02ba01842a285bd05e2056c52f8059014d056e03a80d302b5057605e8027005e2ca4170809482b707440b4805300c215145d4857b0b7a14e404682611735053e089810d144e2f0c52f40b5815a052405a8a5f1786289c14385de816b01d40e8816900a6034c05a819f159a2cd414380ff026f00ac5f140ff80c615145d485bd0a72023417882f305ee08941b38b2b166e117413b40b581a601d405a802d00562f8c56640b583a205a402980610a8a2ea42bd85bd0a7202345cd82f105e608941b380b481db0a3c14a8b2b16520dac113808d000f159c00340b588a22f82054c4f10a65026e1f2809b15ce2a344b681cf00ea068405780a914462f0c52c814f01a604f45538bf3021a014c0b38bc9005a179c2a285470a760bc45d4857b044a023407f836704c6114413b8b1a81532a34068802b043a2a9c097811317dd026e1f28609013602d40ce81a112ba158c0fb895d008602f405440b5813602f430483e512ce02d407641218b26180205ac09b12ce18242a080b502322f0c02080bd036e024404a812d05c2270c0db8149016605a40e680d3024214b409b802f02ba018209bc1f715ad02d608c8153017a262c02180a98122025417181408137182402983e5016a02a405c809b033a06844ae894d1326255409b81f7126104de0a4812f022a073403b81570ae218342de409b816a02e430483e5121a026c483894d153226540548169039a044c5f485450a9615ec2c1857703262e6c0d7851f037206f40f382110b2a164c2c886010406101409b814b02b5026e05a80b9121a18242a083171786285c18b81b7063205240548053039a01dc04d81f715be14d42678ae0863306dc0fb8adc862f17c408c81490152014c0e68077131610c436f808f0de60c640ac8317063e2e7218cc0a900a6073403b857103be0c642de4431808604b40978099146e1bec25f84a1086210f40c6490d823a29f2032c287080e01942a580910aee2f1a2f8cbaf146902d63048053039a01dc1f2807b121a06740d0895d129a264c021811d029202d42f885bd0ae20244096840702b505be0b7818c921b18241f28967121a03b64a680ed132b2fac50540ed82d20734089802b17d206dc2a28547150615ec2c18ba10086064c5cd81af0a3e06e40f38091042204b42ca80ed0b22033c101490d92ce18242a0890d001a010402181011316044c08689fe921b26545e1890d142f04340db89c383ee293a486c1f7036e02cc56e890d149e0244096815d050e01924cac11902a6270c4ca86de938704b4048498b836e2bf40978a1692cf047410e8a7c8c131614543457985e2029a2a0c11d0b0a15042bc80b70c1115e62c2811d0a8215e4304c1b7154117c617882f313160174053457980822e0a2aecba302b1133e17b84e70aba16e426745418be202dc05e8931132604bc08a80b30292014c0e6807702ae15c40ef85bd09ce0bd430441df839a15e42a081de8be306dc0a983e512ba010c4ca80908adb08ac13b4563843a2f5c5ed411d823a270c0dd811d043a278a08ec56312ce047408b8a1317860444523411d8ac6047455881b70be10486090856d035d04762b18967036e2a7402180af0b0a05a402981cd00ee284c0688be9005615142a38583174206bc076812d023a02442de80bd156a0bdc17a8ab90a6a2ada2b1c9670b0a158c10e813d145204243028a648ac708742b18b028c0b18140804563808604f42b18a29025a2fb2581c21d036e2b4a57ec1b717da285a550c1f712b92956180827692cf259c52a89c38376270a52acbf517aa100a4b3c96707ca25524cbc32f09fd265604a83df0281259e5eb821d12f5183617a82f70c11182e25f85328c13265429a89968c0b037c0fd45ff898a2dda2c2c5ff1542182430289670b0a044c30545858b0a18144b38b050346)) (q (ReplayFast.packedGroup 6 0x6340f189490ce61ad434f851b0d712526040807d07da0ee22c2c07f0b0a25240988133141925262c2807b00fe268409789bc928f01ec03f89c502622a6a35cc07b127e192435c865f0116076c0c189c6927f085429683c51771247603d807f00fa047c0458603136a06dc4d94609823e1822486c08b030626c2483c20f0dd716542fb85208aef15dc32946af80f601f435786e987ba05840a145738102002c03f801b0ae51abe1c8863d873218c22bcc08100fe12b425b85788bf3047c339455f8bbe1a3c2fc86eb0cae047c35d855f07aa1ba22afc68f0bbe17e43758657023e1aec2af86af070618f23a5c019001603ca375c6eb07ba1ba2375c07b00fa050c0b086e98c7a0e4c36546d9883a06b4159848a8c0701ec03f807d136229fc0dd8a808bf3180c32b801b032e17e2306c531028518260d682b3151917e603d807d0bf207dc10e813e8c070204005807f0036180c0fb818d00621b6c0d6821d0b09180e00d81970bf319ac04e807b001601fc03e863d170617e44d88a3b14fe251c0dd821b043a043453b45f9810201fc03e81830da600c436d81ad0be325240cf8a848bcf06b454245df8032040222dc45b0a2916f62f7854309d116ce29681210425164625681ad04260ea42e985968b1717bc2e284348b0b01ec03f807d136629d409a8a048b07174c1d4457b8bea14822a5c52d042a152a2bcc6a700621a922bbc11f0d6d153e040807d0a9d0476040807f023915ce01884a1031a14440fe4571895a12cc36c4567883a10da2b1c3910c9915861f884108abb020403f84ad096e157433d455f810201f41a983ba8abb00c433c455b87221b122aac4d509f5153e1a983f50779152e25681ad0c0215262c9820e82f305e40bd85148a8f03241a2454180f20bec2de43ff87fe0fa229cc16d0361143601080f2899f12bc18b448d88762dac29043e780b20f9a221c41d087106f60de83a8886313ac203c5430bf5100e25184bf05850f9e02e837886e30c3c29b4367856626ea18ec07f014d0c6e28983f106e90c660708176862f106c21b43158b7616fa178c41b0a7d0a661a983b6852b035c0924291897614ca12cc5c30bad093e127801104b10a3e2f7828d8a8613ba131c0bd01290986288844c84bf11d4223425d895a18042e5848c845f143c2248447009608bc1284235884a126a112c3d7057a0ed20efc3d50a6507461ed860a82bf0f0c0af41cd8626103a0dec5f70bad05a620e848a82bf0d3c1d6415787be057c053807b0285053e1eb83ba826f11542e8850c81ff031c5e840d18852126a066c3dd028d01a613f8285164d00de06e8124806b06340f681fa806312f401b4029824a049c07183b4800300040148031019a01a401a811112d9033601a813712d900d610f8aa702de00d2018c0ff006200a400080d117860334086821b14c9034608b8119142503161f8840e80eb08d41198514805300a40628001015a01d2066c21b156103160148001018a086c10f89e301562ac2062c3e5029d02d62ed85b3032901de26d8536805300a4000821b161d00a60668001006205a4014814900eb086c10f8ab080a70c3413b402983a201dc02980b501a2067c10d89e315a62d1c0148075014203140648ab1168a04c40de8b390096110c0c6802302ae15642a68bb1059a018c13c825282af0bdc1798b49167a1174145827480eb01dc03a855b0aee087c558813102ad01d6014821f156204c40ab857503c62ec427a8063168a0c6c18a807481a302d410f821b13c6019455840b5843e02d42a5857701a2067c10d8ad315622efc5d640d1816a152c2bb821b156207340688a28839b02ec0208bbf012102d605d8bc9043602d456941bd80520a0c16a8063177601ca0d7c4bf09410346068802b025e1582018c0310001064e26f853682df03042fc416984362a4a018c031029f086c4bd40318062086c0e0814e82bb002c5c1415b884a111a0a7c5a315a5048e25d811d89aa127a018c0310436278a08ac2e30a6503fe10f800081db13cc29940cd819a000205acbad008602d2066c21b15e902d60f180950167130c5bb406781e603640fc403180ae019a000c00100622c8a04dc059176901d60ac80730a9e15ca018c00100622c3a032c02902622fea01bc425094100c60dd8001152600044f1811d016a00041f2897b0232052401881a1016600dc0d0804100ca2d140488095025a0b8459c802f17f5019602080b300c9013e5d98158806f02f40278b4480632ebc5144001813600045778a911616277410e8aab03822b34018897317c607440b481310052053c05581c1159a052403a805301a22cd42af8ba90a7216f411282f1006e297c066806304f209741428b2b165209cc025844306e205ba066c0ab177900de1788225091e0d9c12f8b2b04e609e407680ff166100c64ee81c1159a07dc4ee8a91155604c405581c1144e04fc018811515de07440a4816901a22b3401e807500a6157c5d48bd90a7216f409186df006e023452f8101020a1bac03686e1003e06440c686e908da09bc26e8464806f08941b3825f07ce2cac5998291166214d417b8b36804f2ec42b2860300c5000604d80b502b62f7c000802713ae00dc089810d144601a65e18a58806f00a409881a102922fea013c1bb175e064c4d340018002009c0878a59178600d608a8a22804f) (ReplayFast.packedGroup 6 0x74005807f0646059436d80310da6095c1238b3a82cb06b458840838d521b2c051809d003a002c041869c827712ac36c4139832204da075c41b16e1039e27185368113020403e83d9077101960a48064810f078c11140838682094418f8241167501c60008681000f01ac29340018bbe0e4424380010c8619dc00381210ce5001e1e8855d0c2e0854296807b00e201fc03e811f069e14bc300856f0b5e172c0af83ab010619bc04582af136626a409d8139035603ac073800701f9020e17d811f07a2157430b821500f601c403f807d00320f6c33e81650cf606b415a89b3147a16cc041808702a2142c0f581e9075214ec266855680330f6c0c34001872201ac2438089051a00040d684ad03ce085403d8019001601fc1e885b313a604cc0798a2080030e44035848701120a3400086c505fa182c35142fd810201fc36280310d7e01ec00e800b059a022c24f400180020e6431b4085865a105a000c39100d6121c044828d07a2146c10a852d02ca0214040807f00fa128428783bb00010596040807f006201ec00e800b02c90a36035808100f60074005807f0c9a0a3432382fd0ca600c40b2c4bf02c90bf615883c312921922158c1e70a950a360f383cf051a152c329428d85fa085429683cf0bd2170c30385ad010201fc018864f048e14cc25d8655171610d40be850903fe03941b2411d89760472044c089072201ac243828d07b60f541df853103ce146c10a852d0002020403f82fd0c92194c1a784a108322dc2000c1e7042a14b403d807d00021a9c2bb82b08003146c040807b00fe006c03e80310942106421481990002156c25c808b0bd22dc44db85c3074e1ad412384348ab715e45b8834f0d3d0a361df853103ce146c10a852d010201fc326828d07ae1acc1a7811f0ab21b1401884a10d7e106425b8b708ab3079c10a84ad12990a36035864d0d46022c040807b003a002c03f807d13a626dc0d6828d00621afc24fc257048e2782243c1810c791016260853285fb020403f84ad096e194c018864e85db12e42bc42b1811626da156c42909ba128a14dc1ad1625071e5078a070262268a0c3c4c30d6d059617682eb065a0952035c2070abe01ac069c66d01a605940c0c07b00fa1ba2069c0d302cb0e44345415d8a361482069c6450a361d2c069868702430f544a440d381a614cc1ed86850116020403d85730c4e1a3407482b3134d034e1e3852b043202162528bb880d7081c2af86af010a0ab4090806b0c820874367406b810201fc018806b03ee08742c286430ca602260f383bf0a9501ae069801b032e0274005807f00fa29fc55d821b158606844ac8ac7170a01ac23a808881a7006c0cb807f02ba034c4b081a304362b8a069c07f0436034a0aec09d02b9048615680850bbe081c2af86af0036065c04e800b00fe01f40c6812103021994327829b1706059435a811f0be1060603f80810a62127c00d800b031a065c03d807100fa071c32086590c2a199c14d8187030218840b2865f023e26cc51e8a85151a020c07c80f7056a14f454781d505fa156214dc07f00fa29fc10e8946838f12dc03f80810a62127c00d8197042a0274005807d030629fc5628abb158e2b241468487086e17242c481c703ae06844ac8b85053613ec0444121855a0214103855f0d5e048400d800b031a065c10a807f00fa0ac40c18a7f1576086c10e89470112190c26b81910ca10ac633c851b03ce241a0b2c09d07aa1d2c0b285848243085429686590cca079c25b820f077e0482156c21b035a0214103855f00360854040800b00fe0ab44aa8603031a00c433d851b03ce1bac10842ad8d5e06b4298828d0e9615ca146c57707aa156a042c21d0109034e0cf819d12d502162ef82070abe1abc352861d0d7202140fb85850ac5021630e86b90bf2086c04285710d9e0854296807f0c86190432686550a36076c2908bb9154a17ec202828c811301fc56189470c82076c32a4085843618742fc86b90036065c040807b00e201fc29984c30982243449f865b1586251c56289c515762a6c52581cf0c8618443208647055a0ac404280890296034c0c78ba48cb701ec03f81830c82198c310865b02aa022c4de493f8c9e1b3e3a585848bf302742fc46b9813a06b436786b90bf30a440f185f88d7306b4367890c8bf3257414886b90a3617e432146b9810201fc01886b90c16191c08f869e8d7312e449f86b90d692576040807f00fa0eec1dc850f0a6a128a486c08100fa15dc1dd85130e9607f2367c081001601fc00d818d0062156a30ec09d0102002c03f801b00fa18740d686cf12aa180c0c681f700622e0c31b86530d8a055451c8a0302122512367c09d00f6002c00d807d03c614cc26184bb09821a9c3298667031a2434367461d80f601fc03e89b3147a187453f81c504362a2a30ec07f00fa29d40fb8585140a041c30e495580f601f40e081b7136925360d685b28d6f020403d833105d51a96103855f0d5e08542968533094a1d2c35b894d0b0a0f1c0d686a50cf6247628d8bb88d4b047c04e8081001601fc00d8031097612fc0c681e3123a180c32d81830d49253625286430a36253432984bf127e191a4a6c1e70a3608540d689068d6f081c2af86af0e9625344a486490d6e06b42c2494d840e157c3578533094a0274040800b00fe006c01884bb097e))) (q (q (ReplayFast.packedGroup 6 0x197200ac10f04f200542ad82da802b02a413c80a5013e017402b8009002a0d0c26689710a6612fc17281b5051a246a266c09f04f202941a1805704f6156c4b780570012005429984bf05ca06d448c828d96e614ea098c3690c55043e01983e307ce09e4052809f00ba016402b8131051a13344bc893904f603b44bb834704a61034087894e899b0f8c1f3805d00b209fc531836909990a3602e828d04ab09fc1438b3e826300cc1f18221082201e613c83e307ce0e2a019c07904fe00cc03c805d00b209540988287167e29b40fb81110aba2b6a12ac079050a04fc12a840904f201742788b4d0ab714cc129c0a5013e0b7c129834289e301e409f8255081202a403c8285027e09542048279013e0174278855b0ad7078c034455b80ba027c0528343002a14cc25f82e5036a279c0dd8b1489e3027c13c80a5068604fc03c825508120b7c29943a183ae06842ab425584f2029404f805d050a0a1c5a58b5b16b213c41d04079806609e402e805700f2156c4c6828104aa26022adc05704f209f413d898504ab005c0048254887f005c00483db04a10a3602e805712f209f44be4079827e10fc02e805900ae102c03c89791272253c1f8810e80f304fc21f8079013e09e40528343051a09e404f80a50686094c5be428d851a0b6e02e8057132209ec4c4428d881202a20b3c00904c501e609f8033087e156c0fb83310816102403c8b7d00ae017404f8015097e0b940f181b5123614ec4b8407984f2027c02d805900ae09ec4b1893b12a2256c4c48167029614cc16d84c505ca260c23e81e3123201e417c845112de02ac0ce828c8ab70b7c09f8b7d087d14ee0dd81c512b110fe13c805d00ae263c13e827b1332261c21f84f1802e002416e8250887f015c02e898f04f6261c4ce827d133209e4052809f074302a429982df06850b6e052809f09e20b6c1a1425584aa0944262857c852f005c00482550ad6094209fc39d0a120a5a098c05d00b614ec57f40338066017402b892f02620a1c517413180ae0174019892f146201644fe82790aee10fc0888285145604c41bf862a8263015c02e892f00b227f4088840b1422102400b800907d609441d082e1141204fc09889a4887f0e74019857700ae0174497805b143609e4052809f068e13d421f8a24806709fc019443f834219821d0c0a5013e004c09480cd01522fc2098c1310c3500ce284839d00ae24d42da8057125609f413d8933126e24b42d98033052f18bc1d086c88067015c13c804d002e00241f58597052e15c421f8251124624c449282cd05c2156c03c82f9122600cc49045b580ae24d413c838b00ae016448f8597021e248a2d9c05700b6249c0e7821b1251043e087836b0c55165e205827d1265153620e84a9086d00ce019854c8b0b143c1bb42fb85f625a22bec01300122ddc0794579883610d22bbc05d146515ce13f8b428ae3005c0048a1c8adf15bc53d8133138115be09a812f1371158e02e8059148a0424508455f87ae156a2aec19f0c3d0e76284839b073a18ea129c0170012130c26082528ab7004c5bb812881f303e449189130262248207cc0f9122e04cc4a240f9826a04bc48a40f781f203dc5d2443f802e002421f82548ab3081c292455780ba016c02b8965157a068c576453b80ba016c02b827d050e2592284c2070a4d0e2e284838b0d560e74349438b870e0e2c34b45098c5e18a41c2862a89e719d436081910cc10ad630f82b50c451336088862a893f043c49c4491820e24e2243c487021a044c4fd4487941e042452143b3814a027c1a384c306810bf604f80a5068e0d0424880a885f706744ba42ed821a044c50042eb80ba016c26b8464856b0644319426184c207e2157c05d00b60a8e21184628537017402b897903422c82146c1cf0af90926187827483d70ecc0bb41e982ea065a0d5c2390a29061e0b18333082505960638410829f174c2da40d38bea170421a40a3883a1084460409d89ae14da044c2a314aa0a9a03fc03b00d901ee20e843480e30f7420940458846022200ec3cb0bda177200dc4cb0842099a00cc249049a0092005c0450131001e0be84368003000400380d30d1d0006035852700160604038800100d6195c00d83db0032252435d401980321b7425982150302195c0f3811f078e07444a686da803701ec03e86a90116048435d811f136d002e0008007042a1b2c03881e70a5a0f24005801b003a1b74259807f0a961b6a044c46d088d020e28f842116e101fe040807f097e128420c842916e2147c36a401d8002001c00586cb079201c4040807b0986020c17583d707be1aec32b811f0ab20072041c32f071e1a7200dc08100fa0d2c1a7814f0d75002e000800700d6028c04e808302ca0d1400584750035002e000800700e20594051809d068a047436d81ad05da1aa436583c9042a079c296800b0112061c0eb8b68830f13e426086d3048e107410784390b861652044c1ad042a14b426481870396022c32b8535041e02242cb86bb0ba62dba005c0010016007608e86da80170004354806b00f60074005807f035a06ac26084f30da6095c1238b09038a27520d5c17d0036112428881f882cb01ac000800701061b2c040807f02ca1b7400d803108ea0a6c36d418787922d9a00dc66b0d520074005801b0da6095c0c6824703062b420b2c6a90102) (ReplayFast.packedGroup 6 0x17bc20e85828b4b108428f84cb08ab064422a40e787f6039a15cc3f705720ee2135c3f904d60de22cbc26b09c50b8e25682e28ae715cc43b83830e31164626483e30a6d162e1cc873a8afb0e4c3904407880e13ba2bbc3550a2915d62d783aa8ae70dfc1cb87248ae30f8c198456f849a112a0b5c16b08c5097e260825e8ad7136c19584f68ac709bc22f42e189820b820a2c141028a02e404a45538ac6154a2b2c391072a0e6438c41bd837a14822b1c393072e22521c7c813071e1fea2afc3c90786238a2aec34f11c5156e1ca87f28aa71cf41c7871c8aa300543144541858e0e2618483888a7b108426583a88a7702840f144f1895a13c227ac4ad09e9149625684b911990116262804489eb12cc48244f1896612e446544cd896612dc47d448f891e0f141e088be891f238c1e588b688ef010405d80908887110c3c083cb0f1d110e1e983cd117d10fe1e98750885b12dc2ec440d869e0d3446843b387a20eca205c3c3079e22ba204c5b90b49100e0cb846687ff0f0c1e488e087670f0c1e487848743060c5b6439d872222021c5c3c3079e0f244564389861614da1c2c5bb0be50d8e20d851716d90d1e28f853e868309bc1b943318a6e132413342ff8a2e148217ec043013106ae11b81aa85eb14942378477112d0b8e25b84b9118502f61e783c907a21dea049c0bd01250b86211846908910b7617f82c485b7091c02642d984620c1c162403f853a00fc15242cd802a1a5a14dc529083a12a414bc171086d0a3600a869a84ff16641094169895205a213ec31309d109ee29484210a2e17ac2bd427986ca16b42e3427387220e54449404584960112132c41b095e162a12ac5d50bc213a2129cb890a2909461ab8514821f09bc08742498bb6175c245423f88ce11842398272846b0cbc23a824b054107ae12c8436839f0e3c1c8889c831f0914246416782ce129c25486d082cf1b3425786d682b308542c8414d85ea0ffa0a5c4c3132d052625484428037129c00d40dd81ba04020a3c4bd046901c60b08070827f060c25b8316826305ac0cc412d884a12f4224411588061272089c0bd012d043e1a983f506e503f61fa8298815f0f0c05740d381a603f425884af118503f606988fb096a232a069c4a7095612a446240af87a20f3c3bc40ad8dc60e5437740ab848e09143da40a9848e232203cc0e303d501ce216802480d311741244061896a10d2026c5170836034c290402b87220e0435540278c5e0e44284863a802b009c00a827f00b2015c13c827d04f6250449d8253005604fa019c4c516c900b61f88378802b0054013810b06d6016402e862b06f20e3c1f8862e805710fc299402780f2005402c805d0056298c084802704f209542b982fd08160f9c0988b4080570874013c05d004e2abc015821b155100ae00a8079004e0174072805b153e06842b1861e804f01e402e8059004e0134019802b02960a1c536402b80f2005408980ad0056017402d805900c22bfc5368b2d019e2fa40d08545005a2ea41fe8069091d018603c8015022602b4015827900ba016c141839d02b215d45d88061021e01cc5f48af90ae22c02039c05d164e15c459740338066009c02e821b167d01360138015013e0174004812d026a00cc04889ee80670a1c03c4027804e052c02c805d029a29bc0a48a3f00f2005408980e5009a2df420480ab0066051c30d404d80b2017413c80a5013e0d041d9834714e2157c054402780f2005408980ad005609e4052809f00ba004c0578341068e0b34013811502ce0f7c1eb82dd025215bc30981cf047e01342a8807313e613d44ed81a10c7d013608980ad0056017402c804d176201845f480fd14e213d452e40fd8aca033c07e818f0a79073e02e89e7152a154c0394167859a017405480ed022600ac4f98b2f00e62eec5f44115814a027c13c83b3022a0d02013c0a5013e09e41a3834100f2017400a805b004e273417180a91601009e02c805d00b6294c06780a5013e0d041668113015a00ac03980270aa1043e1d0805d0aae067c56540af80f200540578575021e2ec408980ad0056017402d805902ce294c067802682cf044c5f48167013e017419882e10ad5043e03c80150226039406680ab0c3502be1fe8079002a044c05681590157017400a8079015604d40898279015e094c14289e6815f016402e89ab16fa27c41f38130815704b404f8009012101e600a837f00f101ce09a80ab00e501e602b805d04f2027c00b8009071e0d8c4c08251015e01e4132829680f3015c02e8059127a042c00980790c5618bc4a5837907d604a2057c279002e002402e805706c6260412883df052d01e602b805d00b224f40858953025e186a034c3850712013e28486c880670b940b3402d821a013c0304015802a09e400b8009005a0f6c1ee825100260024079805d00ae00cc4978285145500ce13f827b125900b603c8032802b00cc00a83e307ce09e4207838a802b005413f801504f2017402d802d050a156c57c402d8066043c00a829b00f209e4052809f00ba0164026806913fa297414280af0342073c5338a7104a602a40fb840d0686293452282d9005a04640a68a6b00c215042a24069821e005413c805d051a156c034428d802a068401983e307ce0a3214dc015021e017401983e307ce016c02c827f14c62bcc14d828d86d2)) (q (ReplayFast.packedGroup 6 0x76c2a685c90b8216042f081a7050e0bcc39d82fb09dd0766179873b05d61cd438f824703b2113c38c833f049e0be41908b53076e149c121873908d20cc422e853684871bdc39a84290a2a060c0f88242889f0edc0ec826f06621ce421484dd089d0cc60ec82eb0e6a1c7c123853100f616fc2e584690a6e0dec198846b80420402234c3e307ea04d4398444f84de0dbe0f484668663121438f82eb0e6a132427082e7058a0acc39883f50769076617587350e3e091c17d850f076e0d541a9873106de0be40ec8739083a0acc03d81350b7e0f8c2e5833083b309bc26e81d9083f119c0b9c17309450dbe175873505e61cec1db83530e620d54287871f048e2e6438c833f049e0c8437b841f0e721374118836f0306119c2f28242883f121415982c9169d0ede2b985b517321cf21d0c4dd08bd090e38f873b0e320cfc121832115b10c1e020809885e70bac39a8631002a0bcc18385670986091c38f42f397221cf417984290e720bac39a807b0b8a17ec290851b0e050c460c186f685e70bcc5c8873c85e70bcc18884bb0e72135c175873508e2117c13787250a3217c437b4311802a18c42b3847105e50c1e238846f05f10bee17584b70e690bae17d82eb0a461cf2175c2eb008a0bca175c3a105f60c4439e80150c620bac39d83070e3e12c4211870302ba17ec2a184eb099211840b9821b02122c3438681ad0e710e8617d83110e7a005431882eb0e760c1c38f84b108461c0c0ae85fb0a8613ac2648461064f065c2f281ed03f10c4617d8558860f005431882eb0e76076c37b42fb88da11ac17cc73d05e70e5438c42eb89ae11a4260866709ed08c626e853683870c4418480d08347137423041a183420bec4af41a1834606840cf8ace83472b040d18af0816f2f4c29b4039807202da09ac3c3069e107412380610566070a099c135026608c2174c4c5089d0b3606b80db076d0abe26980d0826b04d4118425591ae0e0c3a042358a3e013e0c8804e82cb05942074231937e04bc4db4133826629e2114c119093d089e0bc81b080ab08a417c80548423079c1084201860e08c413b4109897a04220eec3d507da0eda06ac0d50205076629b83f503af0c2416141b3842e17620cec25504cd06161fa864e82ff16641d5417b89621f120bac36f02f105c60ba8198811b05441b4808c828f06cc0d8817b09350426212849c820f135427c40a589aa127200ec4b10039027e02e805906f219c204ac49905890146189829e805705c403040178212041c4ab40158cc200ac00b86c9002a2e3c34b404f83ce080200bc04f0d82005434b802b002e11d435e841b0a2e12dc1d04017809e1b0428b857b0056170400a8697009e1b04052809f00ba016c02b8017001204fc35e84c1046a1a8404a84f313a2022c325853307b21ac41618b0505661b0c26a8146809f00ac00a869708e20baa015c04f0056148c364402b8cea005434b804f0d8e0abc35e84af0056132402e80570a3614842fd854309d613a418982a1047a18bc246805102fd013e02780150d2e11cc36483990c5d05fe0eb817d033a155a028c6c700561324257851b0a4217ec2a184e909d607742fa85d5002a013c228861905e6014411380550b4216a426e83270d860b3c173405183b2077428d85210be616342fa85c1095e123421a817f030a0674285841f00a20812157c04f055e11b416642af855e013e174804e8753142c100402b809e00ac174c6c10a2e14842f9858d0cea13cc10081e70d1100ae02d805d08ce017402c8585005502161ed808485cf12a431042b987ae0ae2141c4a9075101ee254807a81ef0f54243405180a203da041c5290105018e174853105cd00be141802f00c519be01e8b9689230f54248466d80922dfc079466b860a14da203c4070a41199e04e84d708d22f4c27c4665881e198e0638bb48cb7058c05344db89b6029a248c3ed08250e6e24e817308cd02de05b8094819b0584066438f87360e3a243c3eb053108b6243894f092224aa040c0810459097629681ad04b91876468861d11b108b61168024819f0e441ca8824811b033c046455b87221c3211bc23705850e6e2ad839b0cb5197e1868274839706b40e5465b8fe60e443fd46598caa145232bc22b0cab07b40f780248c9f0d4c32746538de20e7c3d6465192fe2c940d08af681b3036406d85148c9f0f641da464d81be0dda324c38107321c8a323c009002e015c02e8257053d19161ac82c48c870c34152464187020e64395437f86fe0e5c1c1887e8c7f1d141c188da8c7b0e541c0887c8c6f0d3c1e1857486ff1c741bf872e8c5323641c187428c4f04041bb403f854a00fc5c14621883a099a30ec2b31155185e1a687ca8c2b0f0c1e787fc8c270f0c1e788b28c230fc404e45758aea1802307c3dd0a65133e5cf84ce848b091c12288668373132c0dc414f829e2d8a301cb8d044510ae28a8073885601ca2fcc51b0be3107425483a08bdb146428d88028bbb0e6439a45c391de0e4c39f456789ae027427c8bd309ed06fe1fc8536837312dc0dc85d90c020a6c2f085cb09d606dc1d441b9837217842e085d50ace06fc1d445b9867613f22dac39907021c921bec37d0e5d13361c9870483d7091c12288708387183c2df41b9883a13ac0dc81c303d60ea2256c4ad09990ea620e83a88b6714a40b8807a8b07) (ReplayFast.packedGroup 6 0x14b40b386830a56208c294882b07ee029c02e818707aa05920b3c52d0a56208c1fa882107da209407fc3870e0d0176004852b0a5a208c294882b00ba20bc1fb868309aa12ec22b87e50f4a14dc41480a70322066c0f0890901fe13ea02ec52d0a56208c0b3805d0a5a14ac41183d5019d059e295852d1046033c04fc3ed05f101762b083811041016e23e852280af14ac5ba40278852107a004c009040e149c004401587da1042004c015001219a42f883e70cb9005600a80090b6a187a00ac6690013002414683990aa20026013863b00120052013c00900ae009a02cc2170a89015e2da800980120cdc02b83db0549015e0048337086a101432340098012188c33f838d013d013e2958bb88013002402b81b307ce18e431d862b02ba146c2fa85fb0be617442a1858d00b20fb4316835102ce132402d804f0c65016e02e805b08ce1064269862482cf05742f9858d0bf6174428d81670b5218d425381c583b610c20b3c633056a0ea40d2405987ce18ac31c805b00b216cc29b84c902ce18cc15a8a5706d611620b3c5a908da08740b3827d082906ce1f383e305f218e431d861b0c56057428d85f50bf617cc2e8858d0a6e13240e285a9043a18d42088625094e0efc0d941c58c660ad40d284590a160db4102404f809e189202bc38307ce0e64356401381d227e2004c00907ce1862004c05900ae004c004863b022e07140b080f28c330e641c0862a802b0e4c00a45f1871a187a2dac39f00290a9602e8057054a11d4323409f813e19c2015c4b5083600aa04fc3f1013d16ce02e805916b60dac53943e787e20f9a2d4c05d00b610a426e846688c7144428981e908c500d60258034864b089c250431f863e207c191882c863f0c7c1928836828b08643aa40e381c60512173c07b04b20b9a1d8c8ed035a2142097cab3152e04bc516422987620c2411b41bb837608a21acc35b06b200922d0c6650821014628b8050887f0f2c21f44e792ea139c4cd45738ae61dfc1e688bc812b0c2c04a421184222e1a2cfc35306e916661e883cf0f01165e04589ae8b17160c38283810e01160e1c18399100d16063cf83910f4515fe288846085af12dc25c88c6839b0f8c0e682d681a3137406842118cbe16120bfc3d1023e0d3c0bf8210838f145c0e3457590ae0f343b4457387960f4c3c6456f942a005c524456d81c20d240924567872220ca2b2c7c3095e1f1a2b0c35307ea03f401b83748ab31354190437187f20dc206fc0df0205045626e8114877704941dd4173885205ca1dec5170779068e21481a2811b042c04640a5897602920c3c3db030d056e25e815a855f12ec15744e980ae19ba0dcc52903710dfe274837e8aaf0f6c20b45538682165c1b941bd83c2130423a81bc8a930a9c2b682a488ab12c422a4545878e047c2ba44318862148217cc3dd05f114f620d81a489e70fb429b416582ca0d0c20743f787ee064a0b9c4dd02e513be125825e89d30e541cc83810e2d13862608448893b047c108428b897a0a2a0d4c1a90939134e29681e70bd5127e1fa8353044912362f185cf0349122e1f982ef89c214da174c24b05d1090602e8656815702ac12087c2801f003c00f80f2848302ac12087b880e703c40778072817302e404b41b38a5a06ca165c2ef07ae0b2c0314487835a0702239c3ef082a0c06180837881270104049446f86b60d645bc418f895e063a234c0230361115e237856680db007c006818c807b00f40364455864613a221ac4c316c90df6254858280c3091c030430f884611b42b741a98352083a151c26f054506ee1cc830e836f06ec4ef89cb036e2762187c3830726234a114c22906fa1cf208bc30f13f6045c49c430f8222042c4954229872216d20e2c22908690706253853c837706ec58681c1159d06ee0e281bb158d0a2e212844c845708ac145417982f206d213bc30f04ed0a2e1458068876f14a41db444f8aca154a21dc6e507221bba21bc04701e5071e17f8385077904ce09981c6886b253c0888a42877b106c22b43b78a5614b442543a18e860e4c47a40a9815223e203bc3f300ed067e56a8af7033e25fa070c0e102490d8621483a086630d4c1de432187ea14da188c73d06461c8217dc02f0e6d0be60b0841085ef2e7c21a42f38bfa0314331856085d712a42d9424387f201da11ec39107321cda0ecc3910b1507561cc8726837b0cec27f41a788c2119c1378482834b147c22a40518842132c0de402f805e081c028402f8e060bcc39d82eb0e6a1bdc17d84510e7a146c01740b18c9a189a017c1db030605742f885f50b8210ec21b85010a4217ec2bf8543034e069427584ef016200bc0ea82f70a8a167c2684185877a00dc1bd405180a2149c39e40518e0601440c2873909ba034415485370a660f8c1d7873103b217d40ae41d9877e16c41a78194830b061410a870c830b0bac39a818506220a6a0c2c36105d61cd417d85b305d61cd403d85bf0b96107417d870d035a122c15483d10dca0f0c3988185076d0146028870c80bf15242df405183b212fc39c81ad042a014411e82eb0e6a01ec2df8593041e079c381405185d61cd4179873b04861cf40ec84bf0e720bec1ca87190dee060c0ed85f10a9a14642e485c10e4a16042f0826f034e017c02884ee8487076425f873905e61cec17587350a4611cc37b87190306)))) (q (q (q (ReplayFast.packedGroup 6 0x1e6210807880b7135425d853700b6051c0c9822680f3079c28f85db016a175c2b8407580ea208a02dc12301fe0292013c01d002a009c4338873103e21ac1e1834f019e016c04e807907c621bc3f6841d0a3602d403ec41d002a176c2ca80b709120854107405b869e21cc436807d10de016c3f640cf83ce1fb205bc0150bb6175c0d6828280fb11fc02e407989ae02da013c01d004e01e403e84d7013a034c0678887111609143f8841d03ce146c25a801507220bdc440834d0c2221d208ec1e70a36176a069c4bb08520abc0e1800501a60b0a03ec00900fa1a544458381072221d44408243014e0fc419e811b82c6105203ec07900fa046c02b88a682370d3c02b8247096a005444f841b0a2e0bdc0f387f680fb12d400a8247069e01f445187fb011b106c0f3851f05ed01f626a834f011a091c25a80150836145c1c082f70722079c3f985fd0fdd01e6441807d1132046c44b84d700f1046e1a7889d0842145c08d84c900f1046e15984ab002a099c2eb85db03ce1fd2069c0230805033e04e83e3026a229c1c888910c2218f205bc429055e00140c9836e80bb002425d84d509ee017408e80b6811b0e441c0888f0bfa21ea03ec4d500f322740e7807880f70e4403cc381111a17f443c4027803a209c411882f004e01d602b882a804f1354067401d8a120074013886710e6207c437886b069e10743f6851b09a615ea02dc1e704f5015e159824700b5009e00e802700ae0f3c0698015042a17bc2f485c50bee091c03d8061114e1404290405b85ce164409a4057879e034c00a889d042a17a42fb815d0fe9009e4158827104620bc159824705ce1324067401d803a009c02d8231085201e418c8514804f059c01340558c6e0f8c1184027803a046c013886710e6207c4358055072221a41ee812680ab21c42578015042a18dc1c881d2804f0074013815308f204ac08d824f002a0f3c02b824714d201f40468885114601d403085010722223c1ee80550ee501f6095824714d2002403e808d11460e44447838105e621ea046c247023615e42e285fb00ea0bfc44540758b8e16b42df85af079e0d3c0af83ab06ca0aac1b48151011a15a42ce83e9029a0ff419f8b5280af009c0f582bc804f054c413882f05b620a200ec01d0a1e144c02b8193039a08c426e8173055a009c0d8807502ea0c3411f41cd80b6015e02b816789060342067c0cf070217f441040d186c2068c002817280af005402b886710e6207c438886b10da145c1e184af03ae00243488391039a21a41c085a107e2219202bc01d08f2054c02b850f049e034429881eb048e064c11c849b111214d40b34193846e08a40c941eb879e054c00a81ea81a30f3c00e847902a6015c1a5824f057a091c00a80d11152228428b841b05ee079c3fc40d181a2228c1cc871a81a3082454b4057849e209c411882f048e0e0417c83911042059c412823709be17f200ec01d0a62034402d801d0a62015c068c42909ba0344002836e80af00741df801500ae21cc40f887110d621b428b84af03af2ee410b876b07ba075a02bc01d02a611e41df824f002a082c154800500ae091c54b820d10460994444420d851a0d3c1238225023e08341df820880af054c1df8883104e22741a782a50702015c43c83e306e50a9644e82170ee20f740d9420b82a611e4127820b048e2a5c11c8889051b20b4454811f0eea0e441ee88928473091c1df80150472208c132c88b110a09941c8821711020f743b64239848e2a5c1df834f02ce0be408f8209041b1dcc1ee833f111e0c8c5a94209802a106c2bc82650b7e0054104853f0a2e147c3fd420b82a60efc00a882703d7227444b851703660f743b88055842e2ee200ec055000a00741c482c30472016c26e836e803b0154154801d10ce21cc40f887110d612bc10a834f07860e4402b81d3839a21a41f184df02c907361c88869070217f4432401d80aa001400e848306c1007602a8005049e005423c801d1046220c444888b110a09141e78381152e099443a83910416220458c84990bf900760e9847902a6093c00a834f003a20b445488a1113607ac28b841b152e2c6410682f6803b0d3c0e983c508f2054c154824f002a0af41238a9716320894105801d056a223c30380570b4e0732112c82f05f20e041b9882083a712542994055844e0ab402d8227055a005402a886710e6207c438886d09660f0c1464055855a093c00a82a502a611e415e8485002a0d3c1238b1902ce2a5c5a882ab05f2083429a84a316ae106421781d305ee197c5a68453044a015217cc82f07220e0441283f110410af60048699113a0e041c8887905e6223215ac01504c90a9641188831112221412283cf042a0992146c51704fb08545dc422588121342102c41b05ed075e1c8886883670e44446416796aa2d441d28a9682a712c425a889a82430f5400483ed02421684279410787ea167a07fc42f03ad017625d8106802b01740a9852b0a5a208c07f882507aa005207fc52d0a5220ac0b3852b1046156407f41678a5a14a4415852b1046059c25f8b9482cf14b4295882302ce0fd407fc0ff1041059e296831f07fa0cfc02e8401122101762968529105614ac411805d02ce06cc4128225067e0c7c102821d121d08961eb82bd097e08941dc8b7706b60492102c52d067e0c7c48541b38012) (ReplayFast.packedGroup 6 0x29a408883950df9024e1c38435070e0df4049831b83fa07bc080831a8233184423f4093871e093c0c98387043a065c0d080ab073614c420b8093052a04621cdc24f0326065c10e838f034202ac1c3853309fe0f54049820902332acc4c4811900c90e3e1be820708fe18441c343898a2208445e181fc866b0cd40bc4387840e113a065c0cb02f10dfe5598989021a29a200bc01712850dce37e83730f4506ce0d988cc80a306b4028418f975a2eda0b5c6ed0dce1bbc370851b031d0126024828280cb2acc54b89eb00ca2622033c06703fd012e024804b03fd021e287816a80ff139c4cf403d80fe00f40ff40038142000c043423b8a2208ea1bec50906fd0dce07d87d086df03ec40b436d8f920acc3ea436987a20f0c3c5434581360da2063c0c70689026e28486db06d60db42fe83f10136154c20a8357020209ae135815e86db14241d0436b8a1218a21b4c5090e860e5c453433f867e07fa1b3c48d08a90af615e88b1078222ea1b0c4b317710d6e1c887e886b30e4442a4355870221021a8c52d17710a8e23682a285330f541f58298869b0f241e188dc8297052c1f041c78322071a05bc3dd016d08462118210839f130c0e74051894e01420cec4a703390956294837c848b091412a433f8092019a197c219042a1d9207ec38107321c2206ec3d706a60fd406e80fc8657144c07081dc84af012412b4329882e06ea107c3ff035a083a0a1c21504321d22071c16107ba033406b814281b314c428a80d901c50c9e10a82190ec10c7e10c82150ecd0c760c481928547065c15143198bca064a13dc3c304f508ce011823301fd0c3e0c5830e861b118c1348152855f0fc410e8414855b0abc1e982ac86070e041cc872c85d70e4417542ff8722204204dc32901360bda0bdc4a702f50be6181866a85ef138c2fe409b867209bc1f885fd01360de20f4c51303d215fa17ac51b0a2e20520acc42102b10ba6045811f06cd0b2e29685290f61052e260832f05d2092c277814b175a109c16542f3826a13f20b6c16d03250bbe03b815182be0542162c51705890bae1cc870284bf14440f681ef0032097a173c219042a1d8a16cc391101908fe1cc823e85330d4c14c83b5006e0b641bc42db81c20a540fd42d580420d5431340b18a2602c2167c2cf079a0f4c3ff42d3887e1f041e6874c85a307e40fd806d086d082e11484fd043604d4193820a832707b40c9416b82d603fa167c75707961d6a132c26d07f5044e0898264839b079c0e642c58a32146c40242bd878a0f2c46f42b5856a1dfc1e28788856b0f4c1e388b4855f1e1c1e2877c855b0f1c45742ab898a2e52154c35702450a9e296852910bd0a961f88187830e029a14dc1e703850a36084803109be0b0a141c0d901e509fe1f8841284f70f3c45a426784ce0a8213bc1b30f6909ce2a385b7068900fe01f827709ed099e10080628423109c10841d587020752132c00b00720a9a122c39907021ca211fc3910e6908e60118011031908de1e183cf0f7d08a6195833b014d0896008850c841f0f0c1e48846841b14c427c420b89b209b4232420981ae04a20ebc52d03ad059e1aa816683d7035c07941d7842a10b20e9c29906a6037606e8374838706b40e141cf83c22e4a0e6c1ad0491053e08f8351029d070e1598351023e09fc1d6414f829e04ea0d9c1b303860b4416789e083872ce416a89e2836727945a282d3167506961fc82ee806b07c401a4193801e07f20bcc243014d025e05d8096801300241ac4175801211ba0b3c009085501ce004807282cb002432c415f8012196a0abc00909b50206004808082a7002432a41518012180a00cc00900310536004831c828f00240ab413580122e32091c00916f104860048b7a814f0024053411d80122d82012c009004903fe0048b5e81a71734067c5c1027d03162ea85cc816f002417940b58bfa0fc4062830502c9023e16c82c508d60dea046c24705d501f61f681dd0c8a0ee203dc41b0a3a133a00ac509002900a601483b8802b0054090844e80f3002424580a680eb130c5ca40158a12005200ec51103da06c40524015889e005421a801c80ab10a41cd4027811e05dc06b80cc802b142400e802700f601544458215115212bc1e180150ff6079c297854b0b36229c25f8b77093a1dda02ac01d004e01f403d801500aa22241a787f903ce146c1398b65097e229420e853f0b7e15340c187ba80ab01543f88079097e221c2fc87b680ab002400a84af078617a41a7800100ea04741c8841d00aa14c425f889105e618f202acb7716ca015203ac3c300ea12fc3fb829b03061e6a02ac015095e0f0c2f4834f03ce146c08e80eb07221074447876f1122047c02a407d803a085403dc82f00121a0c1c8882507020f6c1798820804f00744418827113a226c01384a516ca06ca013c2150786009c264807a80f32d941ce407596ca0e3a013c015072216f4446838106260f6c0628878803b0074013805b00ea21bc433881f10d61fb41e1834f00f22e444364079819e12a400a80790a3e01f203ac027003a016c2a0824f016a01d405b8887083a1edc12384b5002a1fc45c88885011a06442bc834b0b7e05c42dd8afb034a12240bc8ae4816f091c25a80570fee0d3c00a808d1722227a05ac3cf002a220c4138899069e12ac15980b500f21fd205ac20705e9)) (q (ReplayFast.packedGroup 6 0x1cf4265842106cd0086000803103fa05d40dd82ab000a0fb41ea81df03ba0ed42208445097a0804092802105ba12445ea82a0806307f40188169014a04c40dd401380261cca098c06d020604c421a805b029a0da4025824482ff1f5440588e7109e23a40c881ad15d105a605281bb058a05f421a805b076e0b8c2c581d5048a192407e864103ce107418b8215035a16fc2c985cb0a7e084c1d38168829710840e640a5800a06f40c584c1080a11d45c1856b02fe02940a5417f800a130423a856b066e1522018c1bb000a07f4018847b02fe0f6c1968329081e2f54131409390c623ac3cb809304a7047c520417f83fa00c40368103026205f4057819f0232162c0a7824500961c54397873f081a094a025c013069e0e0c46a87831156106c074817e806307f40988033006204140cf812f068a08b413b80130b060e0c12287830096211213bc6ef0e821c54382804b0e65070e04588c8835704bc28281c30a3a147c403419f815e0b1407d814e806300cc0fe8539051a06ac01840fb8966067c13e80fc80271f5440588e711a21e2c0c880fb002509d60d88108814b109429c80a483a70f640e9407b8e821d1403d872e841f0894007820e8097079c08f804a84e310341b242638c8615220e1c1c310b9098642e879311ae239c40c829b1191094e0f3807a84a3231c47e88590f22205c472829b11a9070e3c988d711ce070c464424f8a721282120c357069108ee1ee832904c602b20a4c4390292106c480422f86de2352116c905119e207446d8797056a23ac14d886284570474194421f8a5a14a44304211897212cc467420f8866094a103c5bb0c01078e1e183cf116106fe1c087e6836f0d3c1238204835f0e041c8883c8347145c28d82d8833f14ac296870b071a20ea0c7c3990ab505fe123827900c105de13780b0829f0c0c31f4093829e1d1200bc093002e24da0b5c2450b16147c17841678a2608ea0adc15b02ce23fa06bc42f08d2035a0b3c4af096a233a0b2c859102e23f40f3854b10b1020614584bd01020c920adc4b1095e231a0acc41b052d053e40e80fb11b504460a98469022105363a186ef0e5e1ccc38a873f029e1c82031c0a705f20adc031413d87021cb2064c023014e06c426f82bf019104ce26f81be80130fd4190800906620b0424b8164823314ac296884e8223144406b815281f314ac296884881ef0e4445e40ed8f0222dc0bf883881af0aec0d740c9885e128a061c741072623ca055c323051d01be25984b709722312034c745072623da01ec34d041e05a41ff40258a22137c29b8309094500161be8005004a00f403780c3055d00961c3803d000b00141be80f9004a06045d580ab07ba05840f180c904fd019647887d90322203a025c4cb02b1001607c802506fa001402580010446058c0bc404b81da001200ac1ef0201001607c802506fa0004002822302c6032c00a81fb0a260ddc1b880a6802b009407c80050446032c0b1800100960df429381f5008e063c2f282d10066044424080f30cda008406b815b01ee0b241808527090219441408276800b0004032853b004a07ec0f785110a26012c29c80f906fa2eb40be852701c2087c0f180f7019217f41f882a504fe0404298822d06f6001425084e304e2048c00a813302d50196025800101f200941be81f5008e14ec16880330222149c240866d02b60bda025c02503f207b4288851303fe03e41be85270002019411181b1178604f41bb804b00d2112c0a6848080d3120c0db4065800200940fc85110a2607fc07c837d0a7611dc16d821f03c603242fe83f1054a2f0c13f828300920dec298801100d2098408c8064825f085410c8768823307e40cf81ed032d03e60128527089d012e025824081db07841be800102f1032e5e18604815b05dc30640ab87ba03b40568070804b0df4012806b016e0e1a032c0ab06fe0192012c21b004902b61f78134805b0db43f04025843a0094103802d0066113a049c2ed0add00b60168025012607dc103837d070e2d9400a806d07b6105c20882df05ca0fac056402d86fa01ac04981f1005a10f405ac5150aee0aa2016c20709060094261853308fe024c0f8837d005a13ec05a845d0a6a0d5c0808378805b081c241802500d60cd41be4025843a0df41c382af070e024c016837d03e2062c0358189004a032c08c80f90bfa0c1417b4119884a12f4117851481970df4035809303e200b40c58189013200941c382070902032c24080f9867a05e2016c387012601b417e802d023207dc1be82070532093c00a80ad82ee02b2016c11901260df41c385e500da08e40808473034609d401640ad872e02b4097828501f104661c3837d040e04642414111831200962118024816b14c422d84fa804b09440b3802481270e1c049803301260e1c1be8111042207f428884e1016a1122108c37d012604445e182110cda112a0a6c45d0bf90446049820706fa0444240814d03fa02c422e83870bfa0df20a6c38706fa024c08882070902108c336844d016b14c405a411185c213041c4844d0cda07f4058822b051213ea049c387040e024c0888b6506fa08741ed84830822105c1f7833305ca05340db4111870e0df418d82070126064c0884281850e0a14140899a850f26241438b5286032e0418083428223093c24181971786068405580151312) (ReplayFast.packedGroup 6 0x50c025407987221f4a00cc005097a109429983e106a614540f681ef01c2002400c818b051501de000806f800a0fc408e82af0242032c1ba406b842e0042033c4b10ac901660ed80aa80a717a42fb81a30a41011e5dc8501008e0bd2025c91d0b01000e00180050002012c26b847104150146187846d0619012e0dd800300960004002811d00b2014c02883450002122c0af812f00b2162c20a855707c605bc0a680ed0706015c46840598922058c03c405380060004245800500a2014c29b83e302be01641df822a80b3012c25683b700ce0c7c07d85030a32146c2f687e700b21d62033c04b095a0edc031c5d90bea05742c5405380a6000a030c51b0389014e000805280a3000c000805100a7001408e848b0a6a057c20a4051800a11b42118461063a065a025c003004606ea021c4dd0852010a011c4dd046210a4002848b07da012c01182690805012e21481150362089c00f835c80931074023c183052d010e1368309083d01063eb839f0df100ee1cf86f0806b0e043e7401b803603142d2403382ba0e142d2402b87021e72012c34f0c2d00764308863094e0072010c85d10c2215c43188390836052a00ec21f10ba21842ba8863040e1692009c81910020046123802a801f0e043d4400b9026147c4794003837600040028003001e144c0f781ed0656002c0e8832d086a11ec008801d002607d40c68035047213a40218266803b07bc094810308f6024c02481ed036a07cc0f8836b01aa09dc0c18a5102162862009c00503fe019c19f80410076099a008c00b086a0744028400b8016000400781ed0a2605c400881b50006004c177832b08f605fc1a7812f045a04c40b78369023207941a2841d0356025c2c585eb029d004e007832b00160044098800302de046416b851302e207bc0f281f30206004c1a780a902d616fa008c00b0002001400781ed0a260cac0018171003a06c423d80250022029c0af8339044603042a4401188f60da408c81ef025200140f281f30206004c024834f048a044c0b4804b030601ea005c00f0656000400280030a2605c4019802100ee0cdc163815103da06d400281ef025207c4005864103aa03f42c58245035a0702005c06b0072002c05c8099053e1054008805280430b14007832b00060082019c2c5001e0cac001801d004301bc0578021006600c4173803f83060d8a019c06f064e03e45dc4021815e01bc0a180308007003c0f781ed000a000412f8019007e062c091800300660aac08880e701420244031400380420184023803f05fa003c00081f101be07bc09181f5000a07b400c825f0a26000c27182730a6e0fec040853108820eec100829c810300142888533088e0ebc0b38293022e02940d9402180c2003c002800104be011c278802080c3011c0078001007e07c406f81f5000a097c2898171065601840978599026208b41a2809704ee162c08b819103b6168c57540618002003c002832b04be067a023c03f001e000429c81ef0246001428884bd049e03240848533058214d41f08001023a046a01fc1bb001e07bc00281ed00020064288844d098a00fc12f851302e2079419583b70206011c0f9819f015e026c0978131045a004c0d58097069e132c21081370322162a023c00f03de00fc002800104be0cac28981ed0032144422684c502e207fc11282c900c100fe0f781ed0a22144c00e812d051602041268480804302f416281af0a5a09f2007c1bb0042003c1684021801e00840fc804703d603cc01f80db03b900fe0108005001e07e40c480330bca089404a82c9007e0186278819f025e1664098822d068a06ac0304095884a12f413a824f012a0a32007c00f037501260ba873e805308840cd81a0801f012401081f701ca00140148435024a0c1c1048225001e02bc0cc805b05c60b240da81c3029a04c40b781490b5617140544149870609c412388aa8153060c05481488387162c0ea824501fa19040d6806b0383060c0c88aba80d70e0403541878f16022c45b416f825e0ab4128408984b204ea035c7cb0e9e1f3c3de82e90f5100a6010804900d600a404481d1041d053e2e685a481ab0dcc3d981ad14b501460a7824501fa01443204089804201240358029041211ec00280d5060e089400782570332067c04981690b16091404481db032205bc57840a9827e02a2014c3ed07aa0b3401441758f22239442c822f04a505a61b987c90b2e1d4a024c0490375052e2658366812f04bc130407d83b6132c27585e10bc617542e784870b4a1faa024c02103ee00cc0028225009201f401fc4c1037a0cdc23a803e80fb003c0cc8225000a13c414a807d015e0b240cf812f013608b40d5813100c3025c2068277076e076c0308383048a201c30e814a82af161c2e981c90382070a098c12f026101f61f683d500fa0ee418584f280931094024828a82631f543a983c70faa1f843a987d10f461ecc14d87c8812f04643c587810f061da43c9875d0f2a0d3c159851d0295018642e87eb109e20e443081910566022c5778097139d00c62908bb90bea14ac283852d01f217040308830804307ec0188021000a06ec092c3ed07aa0cdc10e841280db055c09a820c8043000401881fd004201b40dd802987da077c01484c7024a0ae40c340298052124c279402987aa0fb401440a58e421d1437e87410e0a))) (q (q (ReplayFast.packedGroup 6 0x3641ae4011803e00440008025006600a410a84f107160202014c001006613c4012802910b500ce00281bd080a130423a856b00d900a628b838b10be20dc426842105660d3c29085f50b6217542b88194804b0edc1c584e509e20094014803509ca13c41ad81db0a2e00cc203883510a900a63d887af0f4e1eb43d584210075007e0088005003e063c01484b3097203da01ac39110a500a61c5852d004b08540294021899206a200fc47500b90046001860f097a130400881e30c2a09ec11b80330c250046001800100de183c25e83b7058a129413e800100de183c25284bd0022007c1c0883e803f06fc30784bd09820d54019838110850046007801107021f32008c02b004a079c10a80830069003641c884f10b2015c430400988420d3c159851f0399001e47a80490fb5000e0038003048600241a983f50a9e156404e800502f201d40de856d011e0cc2004c003000e090c00484d7000200140bc813508e216e2004c001000a001c0018179009606f40f0833b008200240e784c9001a030c2e1804f027e16fc2dd853d004100360068011042e007c11f82eb096e060c11e8317062a14f200fc0110766007c11f81ad04a900661cc86f680230044005c3990e190026003800302f20784002833b008206f4025819b04860b1c1718009001604bc04880c30b86106c05481830b7e17242c48019076e00841a781e7068d006647481870395002e001804b001a0e4400180070096066c0028179037a078419d804104860b1c01f80090052096c1db8127006e0064022851b03ce08f4023841b027e0d2c5cf400980120044005875e808312ec2aa403f82da06d2004c83910ba1ecc3f58769109e2184004885880530b8c1db8127042e00fc1e686010b9600a4020839f0df61bcc09d86f4807f006401b803f0089011e05882410c4d01163ff88090c12203a01fc21703ce060c01f81ad00be153201fc06511e2034c1de40379172237447682b3023e0ec4546402980520b3c02340298a362ee415e81c7055900663e087d30c121f62008c39f0e1e1bc437f85f90e25002e42987ad1066211c42887e910aa002604582b30322060c4e782fd157d001e0018005001209bc008800701ba0ecc02280290a5a006403485c3095e002c1a2812f0092013a014c003000a00241378011002a00660018005001209bc008800701ba011400582eb095a0edc1d9851b17720864006400b84de137425f80548013000c000804b006e000c000804b0336001c0338127001211ec014818f001a00fc257823e8013000c000804b000e019c00483b700320d1400a82770186132c21083930042013c005855d03ce04e200cc3b7076600640d1800d042e0d82033c49f00f500fe29683b3042e014a014c3b3023200fc06185c3083600a43c587530eba0d3c28f84d30b1e08d2014c029009f1f6c1c986fc8053008410b84af083606445448af7023e238c399815501d20a5c5518a1f02fa00a201fc85d0f661fac3b488570e2a06440aa80e915ee287c55181f7005302fc014403783b201a200fc6fb07261f6200cc01905d608f4019865280330e643894009800a001c12580030002109414580d70316054c05a4007800a000c004810f000e00640018005001209bc0088015017a069416a82c3003a026c00f80370f16015c3c84037842e02342e1401f8afa22fa00ec42909ba05cc0d3401590ae0e4c38a40078012000c002826f002207640018009000a09bc00a801d000e0fd41a0401d81fe021c0c94015800a000c004826f000e0d4c1fa832106f6005422d400780060014004826f002202f400c83e10a66129400382eb0a36003410b8030801b0e6421d4007800a09bc00883e10a6612941ad800d0a3605742fa85fb0be617042a1858d0ace05dc00e801f01ea2f0c10181fd0a16001a00fc00504de16142338319032d007622884c908aa0e6417d401187e2012c2ef8378801b1c3c1cf88508013000c000804b001a01a400180010096006423d819b001a007c00e8009024e030c0088021899a204a008c1e70a5a056c221851f03222a24008878b0f2206dc3c040118a5a085c08f88b70022239200fc4430fbe1ecc3a987dd0f9214b4035401d90ba1fac3b488571072216438a819102aa0c8c0108b07154604cc063400d8006000402581d90006000400e800980f6041c01b8101003e0034004401d80060064000804b07c214cc252801d047e00fc11e401d80020074025c00507e204741578415019609aa01dc4cb05660c8c0ce401d80ce00743d087990e8e145c10b804a803b019c28d801d0076194c10b839f0dbd00ee3a882170f590076169801d0076012e1698350803b013c3e94019800a000c03b831d05460664000801900f606d41f081270a6612940258091003a240c48288eb103a218c3cb8191023e179a00ec091003a025640c807d10350076048812f003a006c097821f0886024c03e81db035a1e4c0ab85ee81270164466401b91ea23cc45f88e30566006a048c21f0fbe1e8c3d987e10faa00b428f8421069e0732025c003000a0c74151800100ee006403d83e10a6612940258573063e020617f82a71239012e00180770002006403d83e1009614cc252808105ce0cbc0198215028902061db80bd00a501ee1a983f50642138c1b8830b0309012e001807700020064165817b017a) (ReplayFast.packedGroup 5 0x5e1d081ad002e0acc00d881711f2079c210851f069e092200dc0890151005e399839311c5001e027800d00d2123c08c82150a4a0094003804901250026000800b003a00cc034800500160074000801100660024211846d00521324292848f0232005c0ed8015042a006c2ec85e109da0e4c188401b842a123c45f88e311ea0acc12e4017891e1ecc01687e1042a0972004c5250122002404a881c8013149404885250232004c10a8027002e24144818009119d005e292848f0232006c04981db00fa02ac464401390c6217403e88608023016c00e800b000a005c0088211091e04640094017803a002c108848f0232013c01180171002204c00f881c802f002c00e80690016046400e848f009e008c10a821103ce109400b853103b617bc30085430b2600842754027891e23ac45b805911c5008e005801d0029005e00e800b091e04642998291094a12f400b80138046005440b82150025005e29984bd052200740028011802e0042011c04f091e046400a8023004a079c10a8183069e009c12380c30a3e0812013c1591191009647788ff003e231a011c48f11d622dc471801f8646076c10a828e803b000c0b083dd000a060405b822a8017000c0058005003e0074175401f803e000c00583df0c160edc2ff80b3095a008c01280270bf2146c1ff827c804f00942fc8358804b146c29085f50ca6009420e84d30baa075c03c83a3007900961ff81d68047000c005801d0009007e001800b0bfe001411f801d82c2021200cc147004e029a007c4d708e200a40f4822900e613f410d81fa80170e44007800b073200ba00bc00504de069400e82d505850046118804307f5002e00782eb0722004400b800f0bba08f40058235019e163a00bc00f07220062007c011000a000c3078181016e003c08e848b0046131c26b847105e5003e0018005030202dc1ee8161001e0cdc194400f80060044007860f030202dc0b0847b002e03bc078823a802f0f740b080cd028200e409580170279003e00884e508f6000c0c080b70c1e1294007852d003e185410a8062803f007c162815d0bea170410a803103c604fc205401f858a08540158521006217d40f1840b083601341af84d2801f060405b81bf030202dc0078181016e0b14252816103b6071420384c9062601c408283f3003e0f940cd80a701762bc45308aad00fe06440868710803f058407180ac802300140018011084611b418780010066014428a8233003e07640028011084611b4001830f0002014428a8233003e00a426480d1006613c4012806105d500a629b856304ca117a012c38b076e194c13e851b0b01007e28a860f00de)) (q (ReplayFast.packedGroup 2 0x17fc08c801d0abe001c004800f0022046400640118fc606e43ef400f89ea240440d88e903ce147c1a7821501d5003610a8048801313d400987b2800f13d43ee88f911fa01f447f400580120044001801d0002002c0028007001e149408c8091001a0e8400b88c9100222dc46380a3027e147c0f3834f173d) (q (ReplayFast.packedGroup 1 0x60058003000a02cc1ef85ff0c16000400380090abe13d408c8165002a0e8400682b10f4500260b0848b0031001e0058003000a0f7c30580b309ea) (ReplayFast.packedGroup 0 0x2848001000600141fa81d2800b000c000809f0375))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17388 : (runProg 6 (evenMask 217) (s17388,get4 s17388 0) p17388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h123 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s17388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5462 u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z7051 u52 52),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,(R u44 Z2461 44),Z3873⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5680,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u44 Z1829 44),Z7309,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2717 u84 84),(R Z4364 u91 91)⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),Z5864,(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨(R u71 Z2010 71),(R Z7616 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57),(R (R Z4804 u76 76) u91 91)⟩,⟨⟨(R u22 Z871 22),Z6856,(R u22 Z871 22),(R u22 Z871 22)⟩,(R u44 (R u42 Z2245 42) 44),Z3515,Z5010⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5523 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1649 96),(R Z7108 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u57 Z2518 57),(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u71 Z322 71),Z5699,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1867,Z7417,Z1867,Z1867⟩,(R Z2770 u125 125),Z4526⟩,⟨⟨Z620,Z6732,Z620,Z620⟩,⟨Z2042,(R Z7690 u28 28),Z2042,Z2042⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4857 u76 76)⟩,⟨⟨Z976,Z6889,Z976,Z976⟩,(R u44 Z2262 44),Z3645,(R (R Z5097 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5555 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u42 Z1723 42),(R Z7186 u52 52),(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2599,(R Z4052 u84 84)⟩,⟨⟨(R u71 Z366 71),Z5738,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1914,(R Z7499 u52 52),Z1914,Z1914⟩,(R u126 Z2809 126),Z4654⟩,⟨⟨(R Z701 u94 94),Z6759,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z2078,(R Z7751 u28 28),Z2078,Z2078⟩,Z3326,(R Z4896 u76 76)⟩,⟨⟨(R u22 Z1082 22),Z6939,(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u62 Z2351 62),Z3776,(R Z5141 u84 84)⟩⟩,⟨⟨⟨Z162,(R Z5582 u93 93),Z162,Z162⟩,⟨Z1777,(R Z7246 u52 52),Z1777,Z1777⟩,(R Z2661 u123 123),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z430 65),Z5819,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1963,Z7556,Z1963,Z1963⟩,(R u127 Z2868 127),(R (R Z4736 u76 76) u91 91)⟩,⟨⟨(R u96 Z800 96),Z6806,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u44 (R u42 Z2147 42) 44),Z3413,(R Z4973 u93 93)⟩,⟨⟨(R u96 Z1228 96),(R Z6993 u28 28),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R Z2396 u106 106),Z3827,(R Z5188 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5481 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1453,Z7061,Z1453,Z1453⟩,Z2482,Z3877⟩,⟨⟨(R u22 Z266 22),Z5684,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1845,(R Z7330 u52 52),Z1845,Z1845⟩,Z2735,(R Z4394 u93 93)⟩,⟨⟨Z548,Z6299,Z548,Z548⟩,⟨(R u71 Z2018 71),Z7635,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2945 57),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨(R u90 Z899 90),(R Z6861 u52 52),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u44 Z2250 44),Z3534,Z5033⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5527 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1672 1),(R Z7131 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2544 121),(R Z4002 u76 76)⟩,⟨⟨Z334,Z5705,Z334,Z334⟩,⟨Z1871,Z7437,Z1871,Z1871⟩,(R u62 Z2777 62),Z4548⟩,⟨⟨(R Z650 u93 93),Z6737,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z2061,Z7706,Z2061,Z2061⟩,(R u62 (R u57 Z3129 57) 62),(R Z4871 u76 76)⟩,⟨⟨Z1023,Z6901,Z1023,Z1023⟩,Z2316,Z3691,(R (R Z5106 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5560 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1741,(R Z7200 u52 52),Z1741,Z1741⟩,(R Z2608 u122 122),Z4092⟩,⟨⟨(R u71 Z370 71),Z5745,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1922,Z7511,Z1922,Z1922⟩,Z2825,Z4666⟩,⟨⟨(R u7 Z707 7),Z6767,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2082,(R Z7758 u28 28),Z2082,Z2082⟩,Z3353,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u22 Z1100 22),Z6953,(R u22 Z1100 22),(R u22 Z1100 22)⟩,(R u62 (R u42 Z2360 42) 62),Z3783,(R Z5146 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5656,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1794,(R Z7270 u52 52),Z1794,Z1794⟩,Z2693,(R Z4182 u84 84)⟩,⟨⟨(R u42 Z453 42),Z5833,(R u42 Z453 42),(R u42 Z453 42)⟩,⟨Z1973,(R Z7576 u52 52),Z1973,Z1973⟩,(R (R Z2899 u52 52) u64 64),(R Z4746 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6816 u52 52),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u44 Z2196 44),Z3430,(R Z4977 u93 93)⟩,⟨⟨(R u57 Z1253 57),Z7010,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2426 u63 63),Z3833,(R (R Z5424 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5491 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1470 u31 31),Z7075,(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R (R Z2503 u108 108) u128 128),Z3898⟩,⟨⟨(R Z294 u86 86),Z5689,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1851,Z7347,Z1851,Z1851⟩,Z2744,Z4472⟩,⟨⟨(R u44 Z555 44),Z6679,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u71 Z2023 71),(R Z7647 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨Z926,(R Z6867 u52 52),Z926,Z926⟩,(R u44 (R u42 Z2254 42) 44),Z3575,Z5045⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5534 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1698 65),Z7155,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2551 121),(R Z4024 u76 76)⟩,⟨⟨(R u7 Z341 7),Z5727,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1877,(R Z7447 u28 28),Z1877,Z1877⟩,(R u62 Z2786 62),Z4622⟩,⟨⟨Z654,Z6742,Z654,Z654⟩,⟨Z2070,Z7718,Z2070,Z2070⟩,(R u126 Z3207 126),(R Z4876 u76 76)⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z6918,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,Z2332,Z3735,(R (R Z5111 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5566 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1760 u106 106),(R Z7213 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2613,Z4104⟩,⟨⟨(R u1 Z392 1),Z5794,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1928,(R Z7523 u28 28),Z1928,Z1928⟩,(R Z2851 u63 63),Z4682⟩,⟨⟨(R u7 Z723 7),Z6785,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2095 57),(R Z7806 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375,(R Z4914 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z6969 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u62 (R u42 Z2367 42) 62),Z3789,(R Z5163 u84 84)⟩⟩,⟨⟨⟨Z194,Z5660,Z194,Z194⟩,⟨Z1805,(R Z7276 u52 52),Z1805,Z1805⟩,Z2698,(R Z4334 u91 91)⟩,⟨⟨(R u90 Z483 90),Z5843,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1977,(R Z7586 u52 52),Z1977,Z1977⟩,Z2916,(R (R (R Z4754 u76 76) u84 84) u93 93)⟩,⟨⟨(R u65 Z847 65),Z6832,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2230,Z3469,Z4996⟩,⟨⟨(R u90 Z1316 90),Z7019,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u127 Z2433 127),Z3854,(R Z5446 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5501 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z7093 u52 52),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,Z2507,Z3947⟩,⟨⟨(R Z298 u86 86),Z5694,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1860,Z7383,Z1860,Z1860⟩,Z2761,Z4492⟩,⟨⟨(R u44 Z564 44),Z6723,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z2033,(R Z7665 u52 52),Z2033,Z2033⟩,(R u57 Z3021 57),(R Z4842 u76 76)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6875,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u44 (R u42 Z2258 42) 44),Z3595,(R (R (R Z5088 u84 84) u91 91) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5540 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1704 65),Z7173,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2585 u58 58),(R Z4038 u76 76)⟩,⟨⟨(R u71 Z362 71),Z5732,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1899,Z7478,Z1899,Z1899⟩,(R u62 (R u22 Z2792 22) 62),Z4640⟩,⟨⟨Z676,(R Z6754 u28 28),Z676,Z676⟩,⟨Z2074,(R Z7742 u28 28),Z2074,Z2074⟩,Z3317,(R Z4885 u76 76)⟩,⟨⟨(R u22 Z1078 22),Z6925,(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R Z2345 u125 125),Z3756,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5575 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1764 u106 106),Z7232,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2638 u52 52),(R (R Z4132 u84 84) u91 91)⟩,⟨⟨(R u65 Z421 65),Z5812,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1951,Z7541,Z1951,Z1951⟩,Z2857,Z4712⟩,⟨⟨Z780,Z6794,Z780,Z780⟩,⟨(R u121 Z2126 121),Z7824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385,(R Z4957 u91 91)⟩,⟨⟨Z1189,(R Z6980 u52 52),Z1189,Z1189⟩,(R u126 Z2384 126),Z3806,(R Z5174 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1818,(R Z7297 u28 28),Z1818,Z1818⟩,Z2713,(R Z4348 u91 91)⟩,⟨⟨Z499,Z5855,Z499,Z499⟩,⟨(R u7 Z1990 7),Z7605,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2926 u128 128),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z6841 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2240 u108 108) u123 123),Z3473,Z5004⟩,⟨⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z7040,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R u127 Z2444 127),Z3861,(R Z5451 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5473 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z7053,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,Z2463,Z3874⟩,⟨⟨(R u22 Z261 22),Z5681,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1831,Z7314,Z1831,Z1831⟩,(R Z2718 u84 84),(R Z4376 u93 93)⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z5866,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u71 Z2012 71),Z7618,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57),(R (R Z4806 u76 76) u91 91)⟩,⟨⟨(R u22 Z877 22),Z6857,(R u22 Z877 22),(R u22 Z877 22)⟩,(R u44 (R u42 Z2246 42) 44),Z3517,Z5027⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5524 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z7112,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u121 Z2535 121),(R (R Z3990 u76 76) u91 91)⟩,⟨⟨(R u71 Z326 71),Z5700,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1868 u108 108),(R Z7421 u52 52),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R Z2771 u125 125),Z4528⟩,⟨⟨Z621,Z6733,Z621,Z621⟩,⟨Z2044,(R Z7691 u28 28),Z2044,Z2044⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R Z4868 u76 76)⟩,⟨⟨Z982,(R Z6891 u28 28),Z982,Z982⟩,Z2300,Z3647,(R (R Z5100 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5556 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1724,(R Z7192 u28 28),Z1724,Z1724⟩,Z2602,(R Z4064 u91 91)⟩,⟨⟨(R u71 Z367 71),Z5739,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1919,Z7501,Z1919,Z1919⟩,(R u126 Z2812 126),Z4658⟩,⟨⟨(R Z702 u94 94),(R Z6762 u52 52),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z2079,(R (R Z7752 u28 28) u52 52),Z2079,Z2079⟩,Z3335,(R Z4899 u76 76)⟩,⟨⟨(R u22 Z1087 22),Z6940,(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R u62 (R u42 Z2354 42) 62),Z3778,(R Z5142 u84 84)⟩⟩,⟨⟨⟨Z163,(R Z5584 u93 93),Z163,Z163⟩,⟨Z1779,(R Z7250 u28 28),Z1779,Z1779⟩,(R Z2663 u123 123),(R Z4164 u84 84)⟩,⟨⟨(R u65 Z431 65),Z5821,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1965,Z7567,Z1965,Z1965⟩,(R Z2874 u87 87),(R Z4739 u76 76)⟩,⟨⟨(R u96 Z804 96),Z6810,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u44 (R u42 Z2151 42) 44),Z3422,(R Z4974 u93 93)⟩,⟨⟨(R (R (R Z1231 u84 84) u86 86) u87 87),(R Z6995 u28 28),(R (R (R Z1231 u84 84) u86 86) u87 87),(R (R (R Z1231 u84 84) u86 86) u87 87)⟩,Z2401,Z3828,(R Z5190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5486 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1455,Z7062,Z1455,Z1455⟩,Z2489,Z3878⟩,⟨⟨(R u22 Z267 22),Z5685,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1847,Z7332,Z1847,Z1847⟩,Z2740,(R Z4396 u93 93)⟩,⟨⟨(R u44 Z550 44),Z6331,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u71 Z2019 71),Z7637,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2946 57),(R (R Z4818 u76 76) u93 93)⟩,⟨⟨(R u90 Z910 90),Z6863,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u44 Z2251 44),Z3550,Z5034⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5528 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1689 65),Z7145,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),(R Z4014 u76 76)⟩,⟨⟨(R u7 Z336 7),Z5723,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1873,Z7438,Z1873,Z1873⟩,(R u62 Z2780 62),Z4594⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z6738 u28 28),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2062,Z7712,Z2062,Z2062⟩,(R u62 (R u57 Z3130 57) 62),(R Z4872 u76 76)⟩,⟨⟨(R u22 Z1028 22),Z6910,(R u22 Z1028 22),(R u22 Z1028 22)⟩,Z2318,Z3712,(R (R Z5107 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5562 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1750,Z7203,Z1750,Z1750⟩,(R Z2610 u122 122),Z4094⟩,⟨⟨Z386,Z5747,Z386,Z386⟩,⟨Z1923,Z7515,Z1923,Z1923⟩,Z2826,Z4668⟩,⟨⟨(R u7 Z710 7),Z6772,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2083,Z7800,Z2083,Z2083⟩,Z3355,(R Z4909 u84 84)⟩,⟨⟨(R u22 Z1101 22),(R Z6957 u52 52),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u62 Z2362 62),Z3784,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5657,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1796,Z7272,Z1796,Z1796⟩,Z2694,(R Z4184 u84 84)⟩,⟨⟨(R u42 Z458 42),Z5835,(R u42 Z458 42),(R u42 Z458 42)⟩,⟨Z1974,(R Z7578 u28 28),Z1974,Z1974⟩,(R (R Z2900 u52 52) u64 64),(R Z4747 u76 76)⟩,⟨⟨(R u65 Z840 65),Z6818,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u44 Z2198 44),Z3441,Z4991⟩,⟨⟨(R u57 Z1254 57),(R Z7014 u52 52),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2428,Z3835,(R (R Z5429 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5492 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1472,Z7076,Z1472,Z1472⟩,(R Z2504 u128 128),Z3899⟩,⟨⟨Z295,Z5690,Z295,Z295⟩,⟨Z1854,(R Z7356 u28 28),Z1854,Z1854⟩,Z2748,Z4478⟩,⟨⟨Z557,Z6713,Z557,Z557⟩,⟨Z2030,(R (R Z7650 u28 28) u52 52),Z2030,Z2030⟩,(R u121 Z2963 121),(R (R Z4822 u76 76) u93 93)⟩,⟨⟨Z938,Z6869,Z938,Z938⟩,(R u44 (R u42 Z2255 42) 44),Z3589,Z5049⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5535 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1700 65),(R Z7156 u52 52),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2556,(R Z4030 u76 76)⟩,⟨⟨(R u7 Z342 7),Z5728,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1879,(R Z7466 u52 52),Z1879,Z1879⟩,(R u62 (R u22 Z2787 22) 62),Z4624⟩,⟨⟨Z657,Z6743,Z657,Z657⟩,⟨Z2071,Z7720,Z2071,Z2071⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4881 u76 76)⟩,⟨⟨(R (R (R Z1073 u86 86) u87 87) u93 93),Z6920,(R (R (R Z1073 u86 86) u87 87) u93 93),(R (R (R Z1073 u86 86) u87 87) u93 93)⟩,Z2334,Z3737,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5567 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1761,Z7220,Z1761,Z1761⟩,Z2630,Z4108⟩,⟨⟨(R u1 Z398 1),Z5800,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1931,(R Z7525 u28 28),Z1931,Z1931⟩,Z2852,Z4688⟩,⟨⟨Z758,Z6786,Z758,Z758⟩,⟨(R u121 Z2121 121),(R Z7810 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3376,(R Z4919 u84 84)⟩,⟨⟨(R u7 Z1145 7),(R Z6972 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u62 Z2368 62),Z3801,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5661,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1813,(R Z7290 u52 52),Z1813,Z1813⟩,Z2700,(R Z4340 u91 91)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5845,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u7 Z1984 7),(R Z7590 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2920,(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),Z6833,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2236 u108 108) u123 123),Z3470,Z4997⟩,⟨⟨(R u90 Z1317 90),(R Z7020 u52 52),(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u127 Z2435 127),Z3858,(R Z5447 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5504 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z7100,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u57 Z2509 57),(R Z3974 u76 76)⟩,⟨⟨(R u7 Z317 7),Z5695,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1863,Z7399,Z1863,Z1863⟩,(R Z2766 u125 125),Z4506⟩,⟨⟨Z599,Z6724,Z599,Z599⟩,⟨Z2035,Z7667,Z2035,Z2035⟩,(R u57 Z3022 57),(R Z4844 u76 76)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z6876 u52 52),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,(R u44 Z2259 44),Z3596,(R (R Z5090 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5551 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1706,Z7174,Z1706,Z1706⟩,(R (R Z2586 u52 52) u58 58),(R Z4042 u76 76)⟩,⟨⟨(R u71 Z363 71),Z5733,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1903,Z7489,Z1903,Z1903⟩,(R u126 Z2800 126),Z4644⟩,⟨⟨Z677,Z6756,Z677,Z677⟩,⟨Z2075,(R Z7743 u28 28),Z2075,Z2075⟩,Z3319,(R Z4886 u76 76)⟩,⟨⟨(R u22 Z1079 22),Z6926,(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R Z2346 u125 125),Z3757,(R Z5135 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5578 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1765,(R Z7236 u52 52),Z1765,Z1765⟩,Z2640,(R Z4148 u84 84)⟩,⟨⟨(R u65 Z422 65),Z5814,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1953,Z7547,Z1953,Z1953⟩,(R u127 Z2859 127),Z4716⟩,⟨⟨(R Z782 u32 32),Z6798,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u121 Z2128 121),(R Z7830 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386,(R Z4959 u91 91)⟩,⟨⟨(R u22 Z1195 22),Z6985,(R u22 Z1195 22),(R u22 Z1195 22)⟩,(R u126 Z2388 126),Z3818,(R Z5176 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5675,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u44 Z1820 44),Z7300,(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R Z2714 u84 84),(R Z4356 u91 91)⟩,⟨⟨Z503,Z5857,Z503,Z503⟩,⟨(R u7 Z1992 7),Z7606,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2928 u128 128),(R (R Z4764 u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z6842 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2241 u123 123),Z3498,Z5005⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7043 u28 28),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R Z2449 u79 79),Z3862,(R Z5452 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5476 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1365 u28 28),Z7056,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2469,Z3875⟩,⟨⟨(R u22 Z263 22),Z5682,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u44 Z1833 44),Z7320,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2719,(R Z4380 u93 93)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),Z5869,(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨(R u71 Z2013 71),(R Z7621 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2941 57),(R (R Z4811 u76 76) u91 91)⟩,⟨⟨Z880,Z6858,Z880,Z880⟩,(R u44 Z2247 44),Z3522,Z5029⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5525 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1659,Z7121,Z1659,Z1659⟩,(R u121 Z2538 121),(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u71 Z329 71),Z5702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1869 u108 108),Z7423,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2772,Z4532⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6734,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z2047,(R (R Z7695 u28 28) u52 52),Z2047,Z2047⟩,(R (R (R Z3119 u122 122) u123 123) u128 128),(R Z4869 u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),Z6894,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2310,Z3649,(R (R Z5103 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5557 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u42 Z1726 42),Z7195,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2605,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z368 71),Z5740,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1920,Z7506,Z1920,Z1920⟩,(R u126 Z2815 126),Z4660⟩,⟨⟨(R Z703 u94 94),Z6764,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2080,(R Z7754 u28 28),Z2080,Z2080⟩,Z3351,(R Z4901 u76 76)⟩,⟨⟨(R u22 Z1088 22),Z6947,(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u62 Z2356 62),Z3780,(R Z5144 u84 84)⟩⟩,⟨⟨⟨Z166,Z5654,Z166,Z166⟩,⟨Z1787,(R Z7251 u28 28),Z1787,Z1787⟩,(R Z2664 u123 123),(R Z4168 u84 84)⟩,⟨⟨Z440,Z5826,Z440,Z440⟩,⟨Z1966,Z7570,Z1966,Z1966⟩,Z2878,(R Z4744 u76 76)⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z6811,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,(R (R u42 Z2161 42) u58 58),Z3425,(R Z4975 u93 93)⟩,⟨⟨Z1235,(R Z6996 u28 28),Z1235,Z1235⟩,Z2402,Z3829,(R (R Z5419 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5489 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1464,Z7070,Z1464,Z1464⟩,Z2495,Z3879⟩,⟨⟨Z269,Z5687,Z269,Z269⟩,⟨Z1848,Z7337,Z1848,Z1848⟩,Z2741,(R Z4408 u93 93)⟩,⟨⟨Z551,Z6379,Z551,Z551⟩,⟨(R u71 Z2021 71),(R Z7641 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u57 Z2948 57) u58 58),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6864,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u44 Z2252 44),Z3572,Z5039⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5529 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1692 65),(R Z7150 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),(R Z4018 u76 76)⟩,⟨⟨(R u7 Z339 7),Z5725,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1874,(R Z7442 u52 52),Z1874,Z1874⟩,(R u62 (R u22 Z2781 22) 62),Z4614⟩,⟨⟨Z652,Z6740,Z652,Z652⟩,⟨Z2067,Z7713,Z2067,Z2067⟩,(R u62 (R u57 Z3131 57) 62),(R Z4873 u76 76)⟩,⟨⟨(R u22 Z1032 22),Z6911,(R u22 Z1032 22),(R u22 Z1032 22)⟩,Z2320,Z3713,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5563 u93 93),Z88,Z88⟩,⟨Z1754,Z7208,Z1754,Z1754⟩,(R Z2611 u122 122),Z4096⟩,⟨⟨Z387,Z5748,Z387,Z387⟩,⟨Z1924,Z7516,Z1924,Z1924⟩,Z2829,Z4678⟩,⟨⟨(R u7 Z714 7),Z6773,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7801 u52 52),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3372,(R Z4910 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6964,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2364 62),Z3786,(R Z5160 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5658,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1797,Z7273,Z1797,Z1797⟩,Z2695,(R (R Z4316 u91 91) u93 93)⟩,⟨⟨(R Z461 u26 26),Z5839,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1975,Z7581,Z1975,Z1975⟩,(R Z2902 u64 64),(R Z4748 u76 76)⟩,⟨⟨(R u65 Z843 65),Z6823,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2207,Z3446,Z4994⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),Z7016,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u127 Z2430 127),Z3837,(R Z5443 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5494 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z7080 u52 52),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,(R (R Z2505 u108 108) u128 128),(R Z3902 u84 84)⟩,⟨⟨(R Z296 u86 86),Z5691,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1856,Z7370,Z1856,Z1856⟩,Z2755,Z4484⟩,⟨⟨(R u44 Z559 44),Z6715,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z2031,Z7660,Z2031,Z2031⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z940,Z6871,Z940,Z940⟩,(R u44 (R u42 Z2256 42) 44),Z3593,Z5052⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5538 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z1701 65),Z7158,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2581 u52 52) u58 58),(R Z4034 u76 76)⟩,⟨⟨(R u7 Z344 7),Z5729,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1888,Z7474,Z1888,Z1888⟩,(R u62 Z2789 62),Z4628⟩,⟨⟨Z663,Z6745,Z663,Z663⟩,⟨Z2072,(R Z7721 u52 52),Z2072,Z2072⟩,(R u127 (R u95 Z3257 95) 127),(R Z4883 u76 76)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),Z6921,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R Z2342 u125 125),Z3738,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5568 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1762 u106 106),Z7221,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2635 u52 52),Z4112⟩,⟨⟨(R u65 Z415 65),Z5805,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1937,(R (R Z7529 u28 28) u52 52),Z1937,Z1937⟩,(R u127 Z2853 127),Z4704⟩,⟨⟨Z771,Z6787,Z771,Z771⟩,⟨(R u121 Z2123 121),(R Z7815 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R u7 Z1148 7),Z6974,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2377 126),Z3803,(R Z5170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5672,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1814,Z7295,Z1814,Z1814⟩,Z2704,(R Z4342 u91 91)⟩,⟨⟨Z493,Z5848,Z493,Z493⟩,⟨(R u7 Z1986 7),(R Z7591 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2923,(R (R Z4760 u76 76) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6837 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2238 u108 108) u123 123),Z3471,Z4999⟩,⟨⟨(R u90 Z1322 90),Z7022,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u127 Z2439 127),Z3859,(R Z5448 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5506 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z7101,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u57 Z2512 57),(R Z3976 u76 76)⟩,⟨⟨(R u71 Z318 71),Z5696,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1865 u108 108),Z7405,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2767 u125 125),Z4508⟩,⟨⟨Z602,Z6725,Z602,Z602⟩,⟨Z2036,Z7673,Z2036,Z2036⟩,(R u57 Z3032 57),(R Z4847 u76 76)⟩,⟨⟨Z971,(R Z6881 u52 52),Z971,Z971⟩,(R u44 Z2260 44),Z3613,(R (R Z5093 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5552 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1712,Z7176,Z1712,Z1712⟩,Z2590,(R Z4044 u76 76)⟩,⟨⟨(R u71 Z364 71),Z5735,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1905,Z7494,Z1905,Z1905⟩,(R u126 Z2803 126),Z4650⟩,⟨⟨Z689,Z6757,Z689,Z689⟩,⟨Z2076,(R Z7748 u28 28),Z2076,Z2076⟩,Z3321,(R Z4887 u76 76)⟩,⟨⟨(R u22 Z1080 22),Z6934,(R u22 Z1080 22),(R u22 Z1080 22)⟩,(R Z2347 u125 125),Z3763,(R Z5139 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5579 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1766,Z7241,Z1766,Z1766⟩,Z2645,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z424 65),Z5817,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1961,Z7552,Z1961,Z1961⟩,(R u127 Z2862 127),Z4724⟩,⟨⟨(R Z783 u32 32),Z6800,(R Z783 u32 32),(R Z783 u32 32)⟩,(R Z2131 u106 106),Z3388,(R Z4964 u91 91)⟩,⟨⟨Z1201,Z6986,Z1201,Z1201⟩,(R u126 Z2390 126),Z3823,(R Z5181 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5676,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u44 Z1823 44),Z7301,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R Z2715 u84 84),(R Z4360 u91 91)⟩,⟨⟨Z514,Z5858,Z514,Z514⟩,⟨(R u7 Z1993 7),Z7612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2929 u128 128),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z864,(R Z6843 u28 28),Z864,Z864⟩,(R u44 (R u42 Z2243 42) 44),Z3505,Z5006⟩,⟨⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7046,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2454,Z3866,(R Z5456 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5479 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z7058 u28 28),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u44 Z2472 44),Z3876⟩,⟨⟨(R u22 Z264 22),Z5683,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u44 Z1836 44),Z7326,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2731,(R Z4392 u93 93)⟩,⟨⟨Z547,Z6271,Z547,Z547⟩,⟨(R u71 Z2016 71),(R Z7625 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2942 57),(R (R Z4814 u76 76) u93 93)⟩,⟨⟨(R u22 Z883 22),Z6860,(R u22 Z883 22),(R u22 Z883 22)⟩,(R u44 Z2249 44),Z3531,Z5030⟩⟩,⟨⟨⟨Z35,(R Z5526 u93 93),Z35,Z35⟩,⟨(R u1 Z1663 1),Z7122,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z5703,(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R Z1870 u108 108),Z7428,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 Z2774 62),Z4540⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6735,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z2052,Z7705,Z2052,Z2052⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R Z4870 u76 76)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6895,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2313,Z3677,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5559 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u42 Z1729 42),Z7196,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R Z2607 u122 122),Z4080⟩,⟨⟨(R u71 Z369 71),Z5741,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1921,(R Z7510 u52 52),Z1921,Z1921⟩,(R Z2821 u86 86),Z4662⟩,⟨⟨(R Z704 u94 94),Z6765,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z2081,(R (R Z7757 u28 28) u52 52),Z2081,Z2081⟩,Z3352,(R (R Z4906 u84 84) u91 91)⟩,⟨⟨(R u22 Z1098 22),Z6948,(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u62 Z2358 62),Z3782,(R Z5145 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5655,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1788,Z7265,Z1788,Z1788⟩,(R Z2665 u123 123),(R Z4176 u84 84)⟩,⟨⟨(R u42 Z447 42),Z5830,(R u42 Z447 42),(R u42 Z447 42)⟩,⟨Z1972,Z7572,Z1972,Z1972⟩,Z2888,(R Z4745 u76 76)⟩,⟨⟨(R u1 Z814 1),Z6812,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2189,Z3427,(R Z4976 u93 93)⟩,⟨⟨(R u57 Z1248 57),Z7009,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2412,Z3830,(R (R Z5422 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5490 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1469 u31 31),(R Z7072 u28 28),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R (R Z2501 u108 108) u128 128),Z3881⟩,⟨⟨Z288,Z5688,Z288,Z288⟩,⟨Z1850,Z7342,Z1850,Z1850⟩,Z2743,(R Z4416 u93 93)⟩,⟨⟨(R u44 Z553 44),(R Z6551 u28 28),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u71 Z2022 71),(R Z7646 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2961 121),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z919,Z6866,Z919,Z919⟩,(R u44 (R u42 Z2253 42) 44),Z3574,Z5040⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5530 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1694 65),Z7153,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2550 121),(R Z4022 u76 76)⟩,⟨⟨(R u7 Z340 7),Z5726,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1876,(R Z7446 u28 28),Z1876,Z1876⟩,(R u62 Z2783 62),Z4616⟩,⟨⟨Z653,Z6741,Z653,Z653⟩,⟨Z2068,(R Z7716 u52 52),Z2068,Z2068⟩,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R Z4874 u76 76)⟩,⟨⟨Z1049,(R Z6915 u52 52),Z1049,Z1049⟩,Z2323,Z3733,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5564 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1759 u106 106),Z7209,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R Z2612 u122 122),Z4100⟩,⟨⟨(R u1 Z389 1),Z5750,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1925,(R Z7520 u52 52),Z1925,Z1925⟩,(R Z2849 u63 63),Z4680⟩,⟨⟨(R u7 Z716 7),(R Z6783 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7803,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z3373,(R Z4912 u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6965,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 (R u42 Z2365 42) 62),Z3787,(R Z5161 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5659,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1799,Z7275,Z1799,Z1799⟩,Z2697,(R Z4328 u91 91)⟩,⟨⟨(R u90 Z472 90),Z5841,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1976,Z7582,Z1976,Z1976⟩,(R (R Z2904 u52 52) u64 64),(R Z4749 u76 76)⟩,⟨⟨(R u65 Z845 65),Z6831,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2226,Z3458,Z4995⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),Z7017,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2432,Z3839,(R Z5445 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5497 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u62 Z1510 62),Z7089,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2506 u108 108) u128 128),(R Z3914 u91 91)⟩,⟨⟨(R Z297 u86 86),Z5693,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1857,(R Z7375 u52 52),Z1857,Z1857⟩,Z2757,Z4486⟩,⟨⟨(R u44 Z561 44),Z6716,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z2032,Z7661,Z2032,Z2032⟩,(R u57 Z3020 57),(R Z4840 u76 76)⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z6873,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,(R u44 (R u42 Z2257 42) 44),Z3594,Z5054⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5539 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z1703 65),(R Z7161 u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2582 u52 52) u58 58),(R Z4036 u76 76)⟩,⟨⟨(R u71 Z361 71),Z5730,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1898,Z7476,Z1898,Z1898⟩,(R u62 (R u22 Z2790 22) 62),Z4636⟩,⟨⟨Z665,(R Z6746 u52 52),Z665,Z665⟩,⟨Z2073,Z7722,Z2073,Z2073⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z4884 u76 76)⟩,⟨⟨(R u22 Z1077 22),(R Z6922 u28 28),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R Z2344 u125 125),Z3739,(R Z5130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5570 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1763 u106 106),Z7224,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2637 u52 52),Z4116⟩,⟨⟨(R u65 Z418 65),Z5809,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1945,Z7540,Z1945,Z1945⟩,(R u127 Z2856 127),Z4710⟩,⟨⟨(R Z779 u32 32),(R Z6791 u52 52),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z2125 121),(R Z7817 u52 52),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3384,(R Z4955 u91 91)⟩,⟨⟨Z1182,Z6976,Z1182,Z1182⟩,(R u126 Z2382 126),Z3805,(R Z5172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5673,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1817,Z7296,Z1817,Z1817⟩,Z2709,(R Z4344 u91 91)⟩,⟨⟨Z496,Z5850,Z496,Z496⟩,⟨(R u7 Z1987 7),(R (R Z7595 u28 28) u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2925 u128 128),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6840 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2239 u108 108) u123 123),Z3472,Z5000⟩,⟨⟨(R u90 Z1328 90),(R Z7025 u52 52),(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u127 Z2441 127),Z3860,(R Z5450 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5521 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z7105 u52 52),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u57 Z2515 57),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u71 Z319 71),Z5698,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1866 u108 108),Z7416,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2769 u125 125),Z4524⟩,⟨⟨Z609,Z6731,Z609,Z609⟩,⟨Z2041,(R Z7676 u52 52),Z2041,Z2041⟩,(R u57 Z3033 57),(R Z4852 u76 76)⟩,⟨⟨Z973,(R Z6883 u52 52),Z973,Z973⟩,(R u44 Z2261 44),Z3620,(R (R Z5095 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5554 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u42 Z1714 42),Z7181,(R u42 Z1714 42),(R u42 Z1714 42)⟩,Z2598,(R Z4050 u84 84)⟩,⟨⟨(R u71 Z365 71),Z5736,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1909,Z7495,Z1909,Z1909⟩,(R u126 Z2806 126),Z4652⟩,⟨⟨(R Z699 u94 94),Z6758,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z2077,(R Z7749 u28 28),Z2077,Z2077⟩,Z3323,(R Z4892 u76 76)⟩,⟨⟨(R u22 Z1081 22),(R Z6936 u28 28),(R u22 Z1081 22),(R u22 Z1081 22)⟩,Z2348,Z3775,(R Z5140 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5581 u93 93),Z141,Z141⟩,⟨Z1776,Z7242,Z1776,Z1776⟩,(R Z2660 u123 123),(R Z4160 u84 84)⟩,⟨⟨(R u65 Z427 65),Z5818,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1962,Z7554,Z1962,Z1962⟩,(R u127 Z2865 127),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u96 Z798 96),(R Z6804 u52 52),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u42 Z2141 42),Z3412,(R Z4972 u93 93)⟩,⟨⟨(R Z1207 u32 32),(R Z6990 u52 52),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u126 Z2394 126),Z3824,(R Z5185 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5678,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u44 Z1827 44),Z7308,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2716 u84 84),(R Z4362 u91 91)⟩,⟨⟨Z515,Z5860,Z515,Z515⟩,⟨(R u71 Z2007 71),Z7613,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2930 u128 128),(R (R (R Z4799 u76 76) u91 91) u93 93)⟩,⟨⟨Z868,(R (R Z6846 u28 28) u52 52),Z868,Z868⟩,(R u44 (R u42 Z2244 42) 44),Z3512,Z5009⟩,⟨⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z7047,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R u44 Z2459 44),Z3868,(R Z5457 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17388 ok17388)
