import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s25926 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8633850929201975492632) (lf 57349) (lf 57349)) (node (lf 11879637157) (lf 963870384271835190) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 16845471756) (lf 7449731147) (lf 7449731147)) (lf 2007277)) (node (node (lf 774698310208405636) (lf 123155503890456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745452199) (lf 126452293746746) (lf 11745452199) (lf 11745452199)) (node (lf 48934106505241) (lf 16845684774) (lf 48934106505241) (lf 48934106505241)) (lf 3309863)) (node (node (lf 30238650343447) (lf 131952938975276) (lf 30238650343447) (lf 30238650343447)) (node (lf 1396180759362289686) (lf 1117015866312949832) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 16040911075) (lf 107761266884616) (lf 16040911075) (lf 16040911075)) (lf 3309935)) (node (node (lf 10805780625) (lf 1008916279773954100) (lf 10805780625) (lf 10805780625)) (node (lf 5570601027) (lf 1053968771272491110) (lf 5570601027) (lf 5570601027)) (node (lf 9445818464107209818288) (lf 12349472816) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 123157516566535))) (node (node (node (lf 1597603) (lf 819738703521300504) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 8855491097756464660534) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540187664) (lf 138001058545686) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3187075)) (node (node (lf 1140957193) (lf 810742494819418156) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 131954281152576) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825364418591) (lf 16443113520) (lf 69825364418591) (lf 69825364418591)) (lf 3506485)) (node (node (lf 13745439023113) (lf 1053965469650599980) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 1835226) (lf 12416639157) (lf 12416639157)) (node (lf 9224444023324234301610) (lf 111060070252556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506553)) (node (node (lf 11208532131) (lf 1026940573888315444) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 1117024664016584816) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023651) (lf 15973466222) (lf 2023651) (lf 2023651)) (lf 136348770959418))) (node (node (node (lf 11074117765) (lf 8486367048604578218008) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 13422362682) (lf 1417261) (lf 1417261)) (node (lf 679955) (lf 1130517866014703642) (lf 679955) (lf 679955)) (lf 3227913)) (node (node (lf 14027202705) (lf 9150404810258172526636) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 8634103152771341254720) (lf 1466419) (lf 1466419)) (node (lf 1859683) (lf 2007230) (lf 1859683) (lf 1859683)) (lf 3473729)) (node (node (lf 101715631349897) (lf 9150666019036560490540) (lf 101715631349897) (lf 101715631349897)) (node (lf 172627285393450) (lf 136354743648356) (lf 172627285393450) (lf 172627285393450)) (node (lf 69826572574767) (lf 114359276273686) (lf 69826572574767) (lf 69826572574767)) (lf 10201686040)) (node (node (lf 88255274414894044026257412) (lf 1026920777309962294) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117661570236610) (lf 1117021358905032810) (lf 117661570236610) (lf 117661570236610)) (lf 8121147479) (lf 16107044875))) (node (node (node (lf 13490135177) (lf 128653061865496) (lf 13490135177) (lf 13490135177)) (node (lf 8707709976289488486564) (lf 117656200593466) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1531272257321074708) (lf 1103475378200330276) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 3277079)) (node (node (lf 12013756563) (lf 8633941012189639344172) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 125357748158536) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876069) (lf 2007128) (lf 1876069) (lf 1876069)) (lf 3211615)) (node (node (lf 87971266199692) (lf 119858847498292) (lf 87971266199692) (lf 87971266199692)) (node (lf 1581121) (lf 1117015867252473942) (lf 1581121) (lf 1581121)) (node (lf 1080995317913796782) (lf 130852890460196) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123156845395975)) (node (node (lf 125906229436549) (lf 8486403093894271664182) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1130517864806744072) (lf 1663051) (lf 1663051)) (lf 206716307161176) (lf 1080989262411497479)))) (node (node (node (node (lf 548871) (lf 7084360455804573614104) (lf 548871) (lf 548871)) (node (lf 12416508041) (lf 1026943872557416502) (lf 12416508041) (lf 12416508041)) (node (lf 14966989007) (lf 1130491477332590612) (lf 14966989007) (lf 14966989007)) (lf 1720444884563640414)) (node (node (lf 385055) (lf 9150611964845915668504) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 131949851967546) (lf 16040452263) (lf 16040452263)) (node (lf 8120901657) (lf 138001461362730) (lf 8120901657) (lf 8120901657)) (lf 3260715)) (node (node (lf 84022336846697872777953286) (lf 8412679162496524402732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 8855473093253559795784) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577781927) (lf 738667310608580620) (lf 16577781927) (lf 16577781927)) (lf 3457393)) (node (node (lf 15100813457) (lf 14631206964) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 1117021365079048298) (lf 15235326147) (lf 15235326147)) (node (lf 974931) (lf 12752191576) (lf 974931) (lf 974931)) (lf 1080963973643681799))) (node (node (node (lf 2483101701) (lf 123155503333400) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1116992771602710582) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 132506252353737) (lf 137998776336406) (lf 132506252353737) (lf 132506252353737)) (lf 3252619)) (node (node (lf 3288473609) (lf 7896017206044386557996) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 8412679173491640680512) (lf 16174686383) (lf 16174686383)) (node (lf 123710025162959) (lf 138001864130628) (lf 123710025162959) (lf 123710025162959)) (lf 3424567)) (node (node (lf 18143619751945) (lf 8486529189186280128556) (lf 18143619751945) (lf 18143619751945)) (node (lf 136902151184567) (lf 16107913328) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906726117) (lf 87970862596116) (lf 15906726117) (lf 15906726117)) (lf 3416479)) (node (node (lf 12013887651) (lf 1026919679543509044) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 8855473108646722584676) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056403) (lf 13959364688) (lf 2056403) (lf 2056403)) (lf 963875882702389312))) (node (node (node (lf 13221798021) (lf 109961363914776) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 109959619084346) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 1130534358689366042) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 1812111379) (lf 11543199788) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8634112159970596012096) (lf 3959873587) (lf 3959873587)) (node (lf 7181492323) (lf 1103496271069052996) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 828746454143238280) (lf 7379517383576880857140) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559221) (lf 136354877866086) (lf 12953559221) (lf 12953559221)) (node (lf 69826438324303) (lf 7453250305681208459296) (lf 69826438324303) (lf 69826438324303)) (lf 1035911486507892760)) (node (node (lf 99517413499043) (lf 100064014319670) (lf 99517413499043) (lf 99517413499043)) (node (lf 126458200178882) (lf 1130488177992351752) (lf 126458200178882) (lf 126458200178882)) (lf 8523800631) (lf 123159664746582))) (node (node (node (lf 352267) (lf 1008923974476415000) (lf 352267) (lf 352267)) (node (lf 8707709976289488437388) (lf 131956025983034) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12618104422856315822162) (lf 1103489671851704356) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3277083)) (node (node (lf 3556974613) (lf 109962706092076) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 136352864600136) (lf 101716973740197) (lf 101716973740197)) (node (lf 195719848296484) (lf 855765302187819016) (lf 195719848296484) (lf 195719848296484)) (lf 3375461)) (node (node (lf 103364831641740) (lf 98964502691892) (lf 103364831641740) (lf 103364831641740)) (node (lf 175926222913568) (lf 8634112172065223917654) (lf 175926222913568) (lf 175926222913568)) (node (lf 1076488969238724782) (lf 11140792358) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1053936877918584843)) (node (node (lf 56628540203047) (lf 14631223350) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1130484879725854732) (lf 129207314800843) (lf 129207314800843)) (lf 140754200477940) (lf 1117021359777448042)))) (node (node (node (node (lf 1204357) (lf 7379517368183718068248) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 123157517156406) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 134700107235348) (lf 16040714443) (lf 16040714443)) (lf 17249018097)) (node (node (lf 1187979) (lf 1035911485635477528) (lf 1187979) (lf 1187979)) (node (lf 62125695688749) (lf 1008916280579260480) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610245001371) (lf 16443064362) (lf 122610245001371) (lf 122610245001371)) (lf 3457325)) (node (node (lf 118209782145171) (lf 963864886713696300) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 1080973870188331080) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630363545429098570) (lf 765688908372852748) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424627)) (node (node (lf 123708011454609) (lf 128654940913716) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 1035953273654001764) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 13557497930) (lf 679987) (lf 679987)) (lf 1138746))) (node (node (node (lf 4630618117) (lf 1080947480969297944) (lf 4630618117) (lf 4630618117)) (node (lf 129204361732267) (lf 119859652853818) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670280) (lf 1130491477735243802) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3318163)) (node (node (lf 9731940489) (lf 810742499382820908) (lf 9731940489) (lf 9731940489)) (node (lf 16174686381) (lf 9150548936441364922432) (lf 16174686381) (lf 16174686381)) (node (lf 122610177982670) (lf 138003608961118) (lf 122610177982670) (lf 122610177982670)) (lf 3391803)) (node (node (lf 88520954929301) (lf 1026915281496997932) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288703129) (lf 15436873830) (lf 106115288703129) (lf 106115288703129)) (node (lf 15906676909) (lf 882809990501924884) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 55528357404707) (lf 1053941277307781172) (lf 55528357404707) (lf 55528357404707)) (node (lf 14430052547) (lf 1080989263351119972) (lf 14430052547) (lf 14430052547)) (lf 1728691) (lf 1026930675532202056))) (node (node (node (lf 319495) (lf 8855337958876459368472) (lf 319495) (lf 319495)) (node (lf 1351106279510409228) (lf 15301640250) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 981902380672499858) (lf 138001461280800) (lf 981902380672499858) (lf 981902380672499858)) (lf 3211535)) (node (node (lf 3422773267) (lf 1080958476085575724) (lf 3422773267) (lf 3422773267)) (node (lf 3959840787) (lf 9150639008433912496192) (lf 3959840787) (lf 3959840787)) (node (lf 15369789635) (lf 1130525565817438282) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 10404224882845061103626) (lf 8412535051706494795828) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1548469) (lf 15704506474) (lf 1548469) (lf 1548469)) (node (lf 110620845065368920025317422) (lf 765702102512386084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080947480969019403)) (node (node (lf 11611185285) (lf 1008911881861595190) (lf 11611185285) (lf 11611185285)) (node (lf 48933166948361) (lf 1130496974085505032) (lf 48933166948361) (lf 48933166948361)) (lf 16712130791) (lf 128657491320938))) (node (node (node (lf 1400971) (lf 8855401009271242670104) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 136354475212858) (lf 7449485359) (lf 7449485359)) (node (lf 14430134423) (lf 1130496976098770982) (lf 14430134423) (lf 14430134423)) (lf 3277089)) (node (node (lf 12147925139) (lf 9150485875051465343020) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759972) (lf 8855401035659521736776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003074083391570215076) (lf 828750301493461000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506533)) (node (node (lf 2080595991) (lf 981890283963154484) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1053959969005453398) (lf 106115288670369) (lf 106115288670369)) (node (lf 202317723713584) (lf 96768432144426) (lf 202317723713584) (lf 202317723713584)) (lf 94566456066055)) (node (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212746) (lf 1103478675124649996) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2056427) (lf 774702702684110872)))) (node (node (node (node (lf 1335435) (lf 8412535036313332006936) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 1026920779055136822) (lf 101166211170440) (lf 101166211170440)) (node (lf 1712209) (lf 1103469879702585366) (lf 1712209) (lf 1712209)) (lf 17248952513)) (node (node (lf 1695883) (lf 9150666008041444212760) (lf 1695883) (lf 1695883)) (node (lf 62125695672337) (lf 15033958464) (lf 62125695672337) (lf 62125695672337)) (node (lf 1126021967331803290) (lf 1130514568956166192) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3375413)) (node (node (lf 117659959230615) (lf 1053962171115716652) (lf 117659959230615) (lf 117659959230615)) (node (lf 9076626847213796245654) (lf 128657222615126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 131407411962027) (lf 96766418878476) (lf 131407411962027) (lf 131407411962027)) (lf 3408249)) (node (node (lf 2885984291) (lf 1008923976355463220) (lf 2885984291) (lf 2885984291)) (node (lf 6778593349) (lf 1080990369439416422) (lf 6778593349) (lf 6778593349)) (node (lf 2007267) (lf 15973417070) (lf 2007267) (lf 2007267)) (lf 128649974464519))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1053947873035026490) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080987069898621072) (lf 1130500273828397082) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3547567)) (node (node (lf 10805715081) (lf 8412535047308448284716) (lf 10805715081) (lf 10805715081)) (node (lf 16174817457) (lf 1026943873228505152) (lf 16174817457) (lf 16174817457)) (node (lf 123709957996704) (lf 138002266832970) (lf 123709957996704) (lf 123709957996704)) (lf 3350935)) (node (node (lf 101715094462601) (lf 1035922480751755308) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 1835134) (lf 12953526425) (lf 12953526425)) (node (lf 69826572574827) (lf 101165136805910) (lf 69826572574827) (lf 69826572574827)) (lf 774702701744422923)) (node (node (lf 55528894275589) (lf 900819985864540214) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503909065) (lf 1080990362862747750) (lf 15503909065) (lf 15503909065)) (lf 2007221) (lf 1785995))) (node (node (node (lf 9740205138888510980100) (lf 14630977560) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 16643981370) (lf 97318390243469) (lf 97318390243469)) (node (lf 729157) (lf 137999447425056) (lf 729157) (lf 729157)) (lf 3178773)) (node (node (lf 14161191059) (lf 105564659515436) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1116998269160849472) (lf 12282388643) (lf 12282388643)) (node (lf 15504007331) (lf 134704133767248) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 10805797013) (lf 819754096684089396) (lf 10805797013) (lf 10805797013)) (node (lf 12886466742) (lf 1053962173934288982) (lf 12886466742) (lf 12886466742)) (node (lf 132507192058031) (lf 96768029491236) (lf 132507192058031) (lf 132507192058031)) (lf 819749693805658119)) (node (node (lf 15369281669) (lf 8855301946572114755638) (lf 15369281669) (lf 15369281669)) (node (lf 13490495625) (lf 1103489669972656136) (lf 13490495625) (lf 13490495625)) (lf 16577781943) (lf 136354475212807))) (node (node (node (lf 1206973497100812292) (lf 1035951069798907928) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879702699) (lf 1117018059967332410) (lf 11879702699) (lf 11879702699)) (node (lf 5973401673) (lf 1130514568285077542) (lf 5973401673) (lf 5973401673)) (lf 3162407)) (node (node (lf 810731505810817156) (lf 15033794604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424645268) (lf 1026943873765376072) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65428391780391) (lf 101164197281800) (lf 65428391780391) (lf 65428391780391)) (lf 3441003)) (node (node (lf 35736342749209) (lf 8855301945472603127860) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595480224) (lf 131956429504624) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507191877809) (lf 7453367404769078444074) (lf 132507191877809) (lf 132507191877809)) (lf 1026919677798285319)) (node (node (lf 15503581351) (lf 8412679167994082541622) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (lf 2056381) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 155653) (lf 8855211858086892765208) (lf 155653) (lf 155653)) (node (lf 12416508069) (lf 123159933534262) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (lf 2007229)) (node (node (lf 139271) (lf 8486529178191163850776) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 1080992560946430010) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882073) (lf 1103478677137915946) (lf 66526426882073) (lf 66526426882073)) (lf 3162411)) (node (node (lf 47830836387863) (lf 136350985551916) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 123158725115976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007335) (lf 114358336749576) (lf 15504007335) (lf 15504007335)) (lf 3375473)) (node (node (lf 12953329817) (lf 8486403092794760036404) (lf 12953329817) (lf 12953329817)) (node (lf 1614019) (lf 1080990369036763238) (lf 1614019) (lf 1614019)) (node (lf 1153054011731607728) (lf 104465416519728) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026920777309929479))) (node (node (node (lf 873787397950750852) (lf 10201022488) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827026571307) (lf 1053942376819408950) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085573321) (lf 138001461198870) (lf 123709085573321) (lf 123709085573321)) (lf 3195139)) (node (node (lf 3288473613) (lf 7084360466799689891884) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (node (lf 1576312102153994270) (lf 16845766704) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3522869)) (node (node (lf 18143619768329) (lf 1080987067414872108) (lf 18143619768329) (lf 18143619768329)) (node (lf 101717107974297) (lf 15302606948) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224435015574619766954) (lf 9395961868) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539321)) (node (node (lf 11476967587) (lf 1035947773143072820) (lf 11476967587) (lf 11476967587)) (node (lf 125357748953282) (lf 131956428750960) (lf 125357748953282) (lf 125357748953282)) (node (lf 2023635) (lf 114362363281476) (lf 2023635) (lf 2023635)) (lf 8456192011))) (node (node (node (lf 13221601413) (lf 8633941001194523066392) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 123158724673594) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151171) (lf 1130525562596212762) (lf 5839151171) (lf 5839151171)) (lf 3260681)) (node (node (lf 7674638256168252833928) (lf 819749698637578284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 8855464081656258527296) (lf 3691421747) (lf 3691421747)) (node (lf 6913040483) (lf 2056382) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 6789122479188201341064) (lf 1080958477025542188) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 172627285393434) (lf 15301853284) (lf 172627285393434) (lf 172627285393434)) (node (lf 69826438324327) (lf 10067050518) (lf 69826438324327) (lf 69826438324327)) (lf 1026904284635267079)) (node (node (lf 11611185315) (lf 1053942375476838454) (lf 11611185315) (lf 11611185315)) (node (lf 126457663258818) (lf 1117024657439916144) (lf 126457663258818) (lf 126457663258818)) (lf 8121147447) (lf 16643981319))) (node (node (node (lf 900803498022609028) (lf 131951596797976) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707655931444491223180) (lf 15034171450) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1761367) (lf 1103478676735262756) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 14161240211) (lf 8855301941074556616748) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 126457259802696) (lf 169328347856932) (lf 169328347856932)) (node (lf 195719848542276) (lf 2056280) (lf 195719848542276) (lf 195719848542276)) (lf 3277151)) (node (node (lf 103364831690900) (lf 1053941275965210676) (lf 103364831690900) (lf 103364831690900)) (node (lf 21475369008) (lf 123159664640086) (lf 21475369008) (lf 21475369008)) (node (lf 8855513644349823500462) (lf 12349390886) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 123156845395979)) (node (node (lf 8412526040113556504708) (lf 8855337975369133785142) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486230763019452426) (lf 134699301928968) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 25233924214) (lf 1080989262411497483)))) (node (node (node (node (lf 286739) (lf 7379508360984463310872) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 1053965470321688630) (lf 12416589989) (lf 12416589989)) (node (lf 16040730831) (lf 138001058529300) (lf 16040730831) (lf 16040730831)) (lf 210015244697710)) (node (node (lf 647199) (lf 1026904286380720152) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 136347898544186) (lf 16040583343) (lf 16040583343)) (node (lf 66526426767385) (lf 1130514568553513002) (lf 66526426767385) (lf 66526426767385)) (lf 3375405)) (node (node (lf 84023517438318590189256710) (lf 8634040091381441675308) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1035937873914544200) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108016365720846502) (lf 90169349013516) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3482023)) (node (node (lf 15101075617) (lf 15033860148) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 128657491214442) (lf 1663171) (lf 1663171)) (node (lf 974899) (lf 122058542874718) (lf 974899) (lf 974899)) (lf 1080963973643681803))) (node (node (node (lf 4630585349) (lf 1026904284635545624) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 900825483422728250) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085524113) (lf 1130525562327777302) (lf 123709085524113) (lf 123709085524113)) (lf 3260675)) (node (node (lf 5435957257) (lf 981883686356418604) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607919) (lf 8486466149786613104704) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245099727) (lf 138002266783818) (lf 122610245099727) (lf 122610245099727)) (lf 3473719)) (node (node (lf 48929945329673) (lf 8634103141776224976940) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 16644784248) (lf 12416639129) (lf 12416639129)) (node (lf 15906726061) (lf 7453250299084138692628) (lf 15906726061) (lf 15906726061)) (lf 3359103)) (node (node (lf 15235113123) (lf 8634112153373526245428) (lf 15235113123) (lf 15235113123)) (node (lf 125357547602052) (lf 8855491123045232099428) (lf 125357547602052) (lf 125357547602052)) (node (lf 2056371) (lf 15972810840) (lf 2056371) (lf 2056371)) (lf 1026926277485690944))) (node (node (node (lf 7231862348606289805445) (lf 7896107267041817853976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458404) (lf 14362001466) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 1130496975696117792) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 5570207763) (lf 119858310627372) (lf 5570207763) (lf 5570207763)) (node (lf 3691405347) (lf 8855473088855513284672) (lf 3691405347) (lf 3691405347)) (node (lf 6913024067) (lf 134703328460868) (lf 6913024067) (lf 6913024067)) (lf 3195211)) (node (node (lf 828750302635278472) (lf 100067638165556) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953559213) (lf 15436071014) (lf 12953559213) (lf 12953559213)) (node (lf 69826438324271) (lf 101165807894560) (lf 69826438324271) (lf 69826438324271)) (lf 1053925882802143239)) (node (node (lf 125905692565667) (lf 7379562420672666271798) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1103469878763061256) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 117657073336406))) (node (node (node (lf 614411) (lf 8412679151501408124952) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 125359358771258) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 1130525563267301412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 3556941829) (lf 7896107278036934131756) (lf 3556941829) (lf 3556941829)) (node (lf 101716973740181) (lf 13422805064) (lf 101716973740181) (lf 101716973740181)) (node (lf 1099008066820260036) (lf 81372987424776) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845)) (node (node (lf 2214846491) (lf 7379562419573154644020) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 9150621006130030886998) (lf 106115691389105) (lf 106115691389105)) (node (lf 1974385) (lf 828759099868315690) (lf 1974385) (lf 1974385)) (lf 1053936880133685292)) (node (node (lf 10846928735012479320070) (lf 15033876534) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314768067) (lf 1103472078054785036) (lf 129207314768067) (lf 129207314768067)) (lf 1153058410315284664) (lf 1117024658312331376)))) (node (node (node (node (lf 1335429) (lf 100065759117336) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 8486529194683838267446) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1827023) (lf 16442884116) (lf 1827023) (lf 1827023)) (lf 17249018081)) (node (node (lf 1433745) (lf 8855491081263790243864) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 900825487046672448) (lf 62126769446959) (lf 62126769446959)) (node (lf 120410684874907) (lf 16845717546) (lf 120410684874907) (lf 120410684874907)) (lf 3178801)) (node (node (lf 100065759912082) (lf 123159933452332) (lf 100065759912082) (lf 100065759912082)) (node (lf 7010591510958326464662) (lf 15034138710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1630363545429098538) (lf 93467883945996) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3473779)) (node (node (lf 1008911880453030032) (lf 131953475846196) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15235375299) (lf 1053967672163516516) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 13960151120) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15032860679))) (node (node (node (lf 2483200005) (lf 1116976278525132824) (lf 2483200005) (lf 2483200005)) (node (lf 129204227498147) (lf 123158187737146) (lf 129204227498147) (lf 129204227498147)) (node (lf 1008921229322158224) (lf 1130493676758532122) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3449251)) (node (node (lf 10805715085) (lf 819749694074175532) (lf 10805715085) (lf 10805715085)) (node (lf 106114751766673) (lf 963875881829974080) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025113761) (lf 2007224) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 84122774184073) (lf 8634112148975479734316) (lf 84122774184073) (lf 84122774184073)) (node (lf 136902151184565) (lf 15705309290) (lf 136902151184565) (lf 136902151184565)) (node (lf 1080994218402152620) (lf 104463537471508) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3473791)) (node (node (lf 55528894275619) (lf 1080962875072053300) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503794371) (lf 9150639029324633423974) (lf 15503794371) (lf 15503794371)) (lf 9224480056518695862450) (lf 1053952273296474184))) (node (node (node (lf 1122313) (lf 9150485864056349065240) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 15435874362) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973368901) (lf 1130514567882424352) (lf 5973368901) (lf 5973368901)) (lf 3244303)) (node (node (lf 10134659219) (lf 1116987273641410604) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 1053947874377547840) (lf 12282405043) (lf 12282405043)) (node (lf 15369789603) (lf 16443326538) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 1270031589404983306) (lf 8633895980591412068404) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1548461) (lf 136355548954736) (lf 1548461) (lf 1548461)) (node (lf 132507192090855) (lf 93469494558756) (lf 132507192090855) (lf 132507192090855)) (lf 1116976278524854279)) (node (node (lf 15369347237) (lf 8412580088802280210486) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1130500272620437512) (lf 48933703852041) (lf 48933703852041)) (lf 16712130775) (lf 131956025982983))) (node (node (node (lf 1663115) (lf 9150548914451132366872) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 15033417786) (lf 3154468903) (lf 3154468903)) (node (lf 16577716439) (lf 1130500274633703462) (lf 16577716439) (lf 16577716439)) (lf 3195173)) (node (node (lf 10268876933) (lf 900814491930394668) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424759956) (lf 9150548940839411433544) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1099008066820014244) (lf 87970057289736) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539301)) (node (node (lf 6375596059) (lf 1008911881727377460) (lf 6375596059) (lf 6375596059)) (node (lf 7121298999747529801888) (lf 9150666042126304673878) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 202317723467824) (lf 12349423658) (lf 202317723467824) (lf 202317723467824)) (lf 94567329153068)) (node (node (lf 12282290339) (lf 131953610063926) (lf 12282290339) (lf 12282290339)) (node (lf 1053962173196812426) (lf 1130500272888872972) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2056411) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597579) (lf 8633895965198249279512) (lf 1597579) (lf 1597579)) (node (lf 101166882275464) (lf 8855473083357955145782) (lf 101166882275464) (lf 101166882275464)) (node (lf 62127843434569) (lf 1130491477466808342) (lf 62127843434569) (lf 62127843434569)) (lf 17248821441)) (node (node (lf 1695919) (lf 1080947481909264408) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 125357211287616) (lf 62126769446929) (lf 62126769446929)) (node (lf 1126020317460381850) (lf 1103496269726875696) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3391797)) (node (node (lf 117659959222418) (lf 1080983768879988780) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407411765419) (lf 12349177868) (lf 131407411765419) (lf 131407411765419)) (lf 3424633)) (node (node (lf 3422855203) (lf 8412679166894570913844) (lf 3422855203) (lf 3422855203)) (node (lf 6778560517) (lf 126458870612070) (lf 6778560517) (lf 6778560517)) (node (lf 2007251) (lf 107764890927172) (lf 2007251) (lf 2007251)) (lf 128649974464523))) (node (node (node (lf 11074084997) (lf 7896071238244798824472) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 1080969471201902650) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (lf 3383707)) (node (node (lf 14026940553) (lf 8486322023603420708908) (lf 14026940553) (lf 14026940553)) (node (lf 16174686353) (lf 1035951072483262528) (lf 16174686353) (lf 16174686353)) (node (lf 140752589668512) (lf 138002669486160) (lf 140752589668512) (lf 140752589668512)) (lf 3375425)) (node (node (lf 88520954912905) (lf 8855491092258906521644) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688377) (lf 126459138850916) (lf 16711688377) (lf 16711688377)) (node (lf 62129856929871) (lf 12349259798) (lf 62129856929871) (lf 62129856929871)) (lf 83566776221707)) (node (node (lf 10773132750418740527108) (lf 12214288438) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843523) (lf 1117019159881777254) (lf 15503843523) (lf 15503843523)) (lf 2023543) (lf 1835147))) (node (node (node (lf 10268778629) (lf 15033630744) (lf 10268778629) (lf 10268778629)) (node (lf 103915460010125) (lf 1032250) (lf 103915460010125) (lf 103915460010125)) (node (lf 729109) (lf 1130525562998865952) (lf 729109) (lf 729109)) (lf 3195157)) (node (node (lf 10403111059) (lf 7896071249239915102252) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 15772442819) (lf 1130525566220091472) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 10805797005) (lf 864790088797077556) (lf 10805797005) (lf 10805797005)) (node (lf 12886466734) (lf 1026943874704900182) (lf 12886466734) (lf 12886466734)) (node (lf 131407411994831) (lf 104464611213348) (lf 131407411994831) (lf 131407411994831)) (lf 94567328596012)) (node (node (lf 99517413499013) (lf 9150449851752004452406) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027399305) (lf 1130511267736879112) (lf 14027399305) (lf 14027399305)) (lf 16577650871) (lf 136354475212811))) (node (node (node (lf 9887652990688889487364) (lf 1053965468308422680) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 125352782102586) (lf 11879702695) (lf 11879702695)) (node (lf 8120901719) (lf 1130517866820010022) (lf 8120901719) (lf 8120901719)) (lf 3211559)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1035951073020133448) (lf 1499191) (lf 1499191)) (node (lf 1612353545167495266) (lf 12349145096) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3457387)) (node (node (lf 35736342700049) (lf 864790092957876276) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933327044768) (lf 15034171518) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153054011731837136) (lf 882798991359115306) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 98964502642699)) (node (node (lf 15503646887) (lf 8486466144289054965814) (lf 15503646887) (lf 15503646887)) (node (lf 6376005711) (lf 1130517865075179532) (lf 6376005711) (lf 6376005711)) (lf 2105589) (lf 1008900884731887640))))) (node (node (node (node (node (lf 286725) (lf 9150359763266782461976) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 1080983769551077430) (lf 11208532105) (lf 11208532105)) (node (lf 14027448523) (lf 1130485979774369812) (lf 14027448523) (lf 14027448523)) (lf 1941693)) (node (node (lf 253969) (lf 8634103130781108699160) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 128651317035066) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 1130500274902138922) (lf 8120901705) (lf 8120901705)) (lf 3195179)) (node (node (lf 47832447000599) (lf 11543756844) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091763) (lf 9150611991234194735176) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577847527) (lf 9127526408) (lf 16577847527) (lf 16577847527)) (lf 3408241)) (node (node (lf 15100813465) (lf 900818889976905780) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 126458467958886) (lf 13624713411) (lf 13624713411)) (node (lf 1153054011597390000) (lf 12752126000) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1026920777309929483))) (node (node (node (lf 872488965) (lf 963853888912834584) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 9150666024534118629430) (lf 58827831877675) (lf 58827831877675)) (node (lf 132505178595529) (lf 1130514567211335702) (lf 132505178595529) (lf 132505178595529)) (lf 3219847)) (node (node (lf 5435957261) (lf 7379508371979579588652) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 12885934144) (lf 106114751783085) (lf 106114751783085)) (node (lf 123710025195735) (lf 16443228344) (lf 123710025195735) (lf 123710025195735)) (lf 3359031)) (node (node (lf 48930482233367) (lf 1117015864433901612) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953526455) (lf 15436824678) (lf 12953526455) (lf 12953526455)) (node (lf 9224444022773874507946) (lf 855766402504769556) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3187075)) (node (node (lf 11476983971) (lf 1080983769416859700) (lf 11476983971) (lf 11476983971)) (node (lf 109964384813188) (lf 136354475262072) (lf 109964384813188) (lf 109964384813188)) (node (lf 2023603) (lf 13154058308) (lf 2023603) (lf 2023603)) (lf 9329164346))) (node (node (node (lf 11074183301) (lf 8855301930079440338968) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 1035937872303685690) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 16442933274) (lf 5839151123) (lf 5839151123)) (lf 3293449)) (node (node (lf 1204243) (lf 864785690750566444) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 9150611986836148224064) (lf 3959857203) (lf 3959857203)) (node (lf 7181475939) (lf 134706147868782) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 720660063086346376) (lf 1116987274044571692) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 172627285327898) (lf 128658296356966) (lf 172627285327898) (lf 172627285327898)) (node (lf 61030076833871) (lf 130851950936086) (lf 61030076833871) (lf 61030076833871)) (lf 1026904284635267083)) (node (node (lf 12148056227) (lf 1080963973643714614) (lf 12148056227) (lf 12148056227)) (node (lf 126458200129730) (lf 1103464381204840456) (lf 126458200129730) (lf 126458200129730)) (lf 8523800679) (lf 16643981323))) (node (node (node (lf 106507) (lf 136349643374616) (lf 106507) (lf 106507)) (node (lf 8707709976289488486540) (lf 125358956118074) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232775720983) (lf 138001058660388) (lf 52232775720983) (lf 52232775720983)) (lf 3490073)) (node (node (lf 1220629) (lf 9150449846254446313516) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 128656283091016) (lf 169328347856916) (lf 169328347856916)) (node (lf 195719848542244) (lf 16443621486) (lf 195719848542244) (lf 195719848542244)) (lf 3318163)) (node (node (lf 103364831690892) (lf 1080962874132086836) (lf 103364831690892) (lf 103364831690892)) (node (lf 21475368992) (lf 8855464093750886432854) (lf 21475368992) (lf 21475368992)) (node (lf 1080995317913600174) (lf 104464745431078) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1026915279751708679)) (node (node (lf 1368103) (lf 900819989488533558) (lf 1368103) (lf 1368103)) (node (lf 1486246156383641610) (lf 137997836812296) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 206716307161176) (lf 1080992560946429959)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966247473176) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 1080987068085960758) (lf 11879620745) (lf 11879620745)) (node (lf 1695947) (lf 138001461182484) (lf 1695947) (lf 1695947)) (lf 210015244697694)) (node (node (lf 647215) (lf 8855473066865280729112) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 109964048269376) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 1130517867088445482) (lf 122610245066955) (lf 122610245066955)) (lf 3391789)) (node (node (lf 100615582834835) (lf 8855401020266358947884) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 8855491107652069310536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925227) (lf 828755799320117260) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 123705863905425) (lf 125356405981236) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 1117024663613931632) (lf 1728707) (lf 1728707)) (node (lf 811091) (lf 1556664) (lf 811091) (lf 811091)) (lf 100064887291958))) (node (node (node (lf 1409392645) (lf 1035911484024504344) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 12885426234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178546321) (lf 16442900502) (lf 132505178546321) (lf 132505178546321)) (lf 3285391)) (node (node (lf 3288604689) (lf 8855247897879028072492) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 8634040102376557953088) (lf 12953460909) (lf 12953460909)) (node (lf 123160269373646) (lf 138002669437008) (lf 123160269373646) (lf 123160269373646)) (lf 3522871)) (node (node (lf 48930482233353) (lf 8855464070661142249516) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622839) (lf 1785982) (lf 16711622839) (lf 16711622839)) (node (lf 16175177957) (lf 855780696156143636) (lf 16175177957) (lf 16175177957)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 8855473082258443518004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125357748953220) (lf 9150639028225121796196) (lf 125357748953220) (lf 125357748953220)) (lf 1859795) (lf 1053947875249963072))) (node (node (node (lf 73735) (lf 1008916277894905880) (lf 73735) (lf 73735)) (node (lf 1351106279510458380) (lf 1785914) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569923) (lf 1130500274231050272) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 1812127763) (lf 1035922479140782124) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 1035933475868033088) (lf 3691405331) (lf 3691405331)) (node (lf 15504023779) (lf 16443277380) (lf 15504023779) (lf 15504023779)) (lf 3260747)) (node (node (lf 828750302635262088) (lf 7896026217641687826484) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581245) (lf 131957099724906) (lf 1581245) (lf 1581245)) (node (lf 69826438291535) (lf 828755800930730020) (lf 69826438291535) (lf 69826438291535)) (lf 1053925882802143243)) (node (node (lf 125906229436579) (lf 105565330604086) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852101) (lf 1130491476527284232) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 15034171531))) (node (node (node (lf 1155211) (lf 8486466127796380549144) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 128657893703738) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419557713788950) (lf 16443015204) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3178785)) (node (node (lf 10182836929063844724740) (lf 1008916279237083180) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 1008923977697640520) (lf 99517816152213) (lf 99517816152213)) (node (lf 1099008066820260004) (lf 828744803935240200) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1035945570495938646) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856716849) (lf 855780697632538666) (lf 62129856716849) (lf 62129856716849)) (lf 1080958476085460999)) (node (node (lf 10847144907794593103878) (lf 125356540198966) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982089117834) (lf 1103475376589717516) (lf 981897982089117834) (lf 981897982089117834)) (lf 136905708437688) (lf 136348771008632)))) (node (node (node (node (lf 1597573) (lf 7896026202248525037592) (lf 1597573) (lf 1597573)) (node (lf 101166882275492) (lf 8634103147273783115830) (lf 101166882275492) (lf 101166882275492)) (node (lf 1958095) (lf 16845537300) (lf 1958095) (lf 1958095)) (lf 17249018049)) (node (node (lf 1695889) (lf 9150638986443679940632) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 117660629778496) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331868874) (lf 138001058758704) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211569)) (node (node (lf 117657945956498) (lf 1026940573351444524) (lf 117657945956498) (lf 117657945956498)) (node (lf 9076653869361651925158) (lf 125358687682646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1630361895557480490) (lf 855780695619272716) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3252619)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 125359358984292) (lf 1613893) (lf 1613893)) (node (lf 2023669) (lf 1507416) (lf 2023669) (lf 2023669)) (lf 15032860683))) (node (node (node (lf 4630814725) (lf 83571339903000) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 1026926274868150330) (lf 129204361715875) (lf 129204361715875)) (node (lf 1080978823360086160) (lf 1130494776270176282) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3482023)) (node (node (lf 11879456909) (lf 7379517379178834346028) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1026940574693621824) (lf 132504104607917) (lf 132504104607917)) (node (lf 141302345375905) (lf 2056376) (lf 141302345375905) (lf 141302345375905)) (lf 3473723)) (node (node (lf 101715094462613) (lf 8855473077860397006892) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416622745) (lf 16107962480) (lf 12416622745) (lf 12416622745)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 29140078338053) (lf 1116991672091082804) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430101705) (lf 1053968765098475622) (lf 14430101705) (lf 14430101705)) (lf 2040053) (lf 109960491941960))) (node (node (node (lf 9739988966106397196292) (lf 900803496814116888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 15704342586) (lf 97318390292621) (lf 97318390292621)) (node (lf 680005) (lf 1130517866417356832) (lf 680005) (lf 680005)) (lf 3260687)) (node (node (lf 10403094675) (lf 94566456180780) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9150666030031676768320) (lf 12148170915) (lf 12148170915)) (node (lf 15772475619) (lf 16845979722) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 14698111123) (lf 8855256909476329340980) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372719) (lf 16107159664) (lf 106115691372719) (lf 106115691372719)) (node (lf 132507192090831) (lf 855780697229885476) (lf 132507192090831) (lf 132507192090831)) (lf 1116976278524854283)) (node (node (lf 12148056197) (lf 8486367065097252634678) (lf 12148056197) (lf 12148056197)) (node (lf 1477229061658452036) (lf 138001058430984) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 16712130743) (lf 14630871166))) (node (node (node (lf 1155085) (lf 963853891597418520) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1053967664244621370) (lf 7449468971) (lf 7449468971)) (node (lf 14967038103) (lf 138001058676774) (lf 14967038103) (lf 14967038103)) (lf 3227941)) (node (node (lf 12147957909) (lf 117659287601196) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 963880279876485192) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1892455) (lf 7453250292487068925960) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 6375596055) (lf 8486367063997741006900) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 1080981566769725526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507192107217) (lf 104465013866538) (lf 132507192107217) (lf 132507192107217)) (lf 12080021515)) (node (node (lf 15503515811) (lf 136351656640566) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478159274122) (lf 138001058463756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105595) (lf 7379472332187444281368)))) (node (node (node (node (lf 1335443) (lf 8855256894083166552088) (lf 1335443) (lf 1335443)) (node (lf 101166882259080) (lf 9150620988537844842550) (lf 101166882259080) (lf 101166882259080)) (node (lf 1513254010252492816) (lf 1130496975025029142) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1157561459784024256)) (node (node (lf 113261375783050) (lf 1116976278928293912) (lf 113261375783050) (lf 113261375783050)) (node (lf 11215908654132681342992) (lf 126456722931776) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 1253401) (lf 119858311184428) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 136353804124246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224444023324234498250) (lf 104463000600588) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3449251)) (node (node (lf 2886000675) (lf 8855401024664405458996) (lf 2886000675) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 1080992568462671978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2007219) (lf 13154893892) (lf 2007219) (lf 2007219)) (lf 131948912001031))) (node (node (node (lf 13221568645) (lf 1008911879848329240) (lf 13221568645) (lf 13221568645)) (node (lf 1053936882281627786) (lf 1116998268757737530) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 712787) (lf 138001461231642) (lf 712787) (lf 712787)) (lf 3178761)) (node (node (lf 11879587985) (lf 8633895976193365557292) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 1117015865776078912) (lf 132504104607889) (lf 132504104607889)) (node (lf 1153045214564843680) (lf 16443228248) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408193)) (node (node (lf 101715631349909) (lf 9150638997438796218412) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622809) (lf 128658162139236) (lf 16711622809) (lf 16711622809)) (node (lf 69826572574823) (lf 104463671689238) (lf 69826572574823) (lf 69826572574823)) (lf 864774695634010123)) (node (node (lf 10773348927599370608674) (lf 119858981716022) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503909059) (lf 9150666053121420951658) (lf 15503909059) (lf 15503909059)) (lf 8523817079) (lf 15435874315))) (node (node (node (lf 13490004101) (lf 125354526933016) (lf 13490004101) (lf 13490004101)) (node (lf 130303739076749) (lf 1026938369496236090) (lf 130303739076749) (lf 130303739076749)) (node (lf 5973254165) (lf 16442982432) (lf 5973254165) (lf 5973254165)) (lf 3162391)) (node (node (lf 12013723795) (lf 981890283426283564) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 14631370824) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15772442787) (lf 16443375696) (lf 15772442787) (lf 15772442787)) (lf 3424599)) (node (node (lf 10403094669) (lf 900818886352912436) (lf 10403094669) (lf 10403094669)) (node (lf 105565935550638) (lf 1053965472469172310) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407411994799) (lf 12752027684) (lf 131407411994799) (lf 131407411994799)) (lf 900814488306286599)) (node (node (lf 125906229502117) (lf 864791192469504054) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455598217) (lf 1130514566271811592) (lf 114912455598217) (lf 114912455598217)) (lf 1117028512710705334) (lf 136354475368568))) (node (node (node (lf 11611021453) (lf 1080987066072694808) (lf 11611021453) (lf 11611021453)) (node (lf 12819243183) (lf 1053968763756265530) (lf 12819243183) (lf 12819243183)) (node (lf 5973401625) (lf 1130525563401519142) (lf 5973401625) (lf 5973401625)) (lf 3227943)) (node (node (lf 30238247673875) (lf 126455380754476) (lf 30238247673875) (lf 30238247673875)) (node (lf 30239992635415) (lf 1053965471529648200) (lf 30239992635415) (lf 30239992635415)) (node (lf 13208400242012121219110) (lf 104462732165128) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244399)) (node (node (lf 10625612834976808763408) (lf 109963242962996) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602263833815416992) (lf 1053967671760863332) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153054011731837104) (lf 909820589123387434) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 12214255627)) (node (node (lf 127005875298467) (lf 8855401025763917086774) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1130525561656688652) (lf 7449747535) (lf 7449747535)) (lf 2105581) (lf 8412490000317058220056))))) (node (node (node (node (node (lf 286727) (lf 774702707247513624) (lf 286727) (lf 286727)) (node (lf 12416589991) (lf 119858982273078) (lf 12416589991) (lf 12416589991)) (node (lf 1712335) (lf 1103469879568367636) (lf 1712335) (lf 1712335)) (lf 1153058959936815292)) (node (node (lf 253963) (lf 8855464059666025971736) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 1117024657037197370) (lf 12819226791) (lf 12819226791)) (node (lf 5973286937) (lf 138001058709546) (lf 5973286937) (lf 5973286937)) (lf 3244331)) (node (node (lf 47832447049751) (lf 1008923975818592300) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091751) (lf 8634112164368642523208) (lf 105015777091751) (lf 105015777091751)) (node (lf 16040911015) (lf 855774098549407756) (lf 16040911015) (lf 16040911015)) (lf 3441009)) (node (node (lf 12953329809) (lf 117659824472116) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 1080992568060018794) (lf 14161584323) (lf 14161584323)) (node (lf 974947) (lf 11811881008) (lf 974947) (lf 974947)) (lf 1035927976698888199))) (node (node (node (lf 1409359877) (lf 119856968450072) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 1080963974583681078) (lf 58827831894059) (lf 58827831894059)) (node (lf 132506252353743) (lf 134700241453078) (lf 132506252353743) (lf 132506252353743)) (lf 3227907)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 1008923977160769600) (lf 12953460911) (lf 12953460911)) (node (lf 123710025195727) (lf 16845881528) (lf 123710025195727) (lf 123710025195727)) (lf 3408183)) (node (node (lf 48929945346057) (lf 123156846067756) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719513) (lf 15705260138) (lf 106115288719513) (lf 106115288719513)) (node (lf 16175177963) (lf 82473304375316) (lf 16175177963) (lf 16175177963)) (lf 3219847)) (node (node (lf 12013854883) (lf 8855464075059188760628) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 8634112179761805312100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056419) (lf 13556711498) (lf 2056419) (lf 2056419)) (lf 12886040640))) (node (node (node (lf 13221666949) (lf 9150449835259330035736) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 1117002666804314170) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 16845586458) (lf 14698602707) (lf 14698602707)) (lf 3326217)) (node (node (lf 1543675923) (lf 900814488306401324) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1026926276613275712) (lf 3557187619) (lf 3557187619)) (node (lf 6778806339) (lf 138004682752110) (lf 6778806339) (lf 6778806339)) (lf 3195205)) (node (node (lf 828750302635278484) (lf 7084369478396991160372) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1414162721943142426) (lf 131956831289446) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61030076833839) (lf 7453250302382673575962) (lf 61030076833839) (lf 61030076833839)) (lf 1026904287253135384)) (node (node (lf 15369281699) (lf 1116992771199549494) (lf 15369281699) (lf 15369281699)) (node (lf 126458200178888) (lf 1130485978969063432) (lf 126458200178888) (lf 126458200178888)) (lf 8523800663) (lf 16644137080))) (node (node (node (lf 221195) (lf 10201579544) (lf 221195) (lf 221195)) (node (lf 8707709974640019669132) (lf 128657491050554) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232641470487) (lf 138001461313572) (lf 52232641470487) (lf 52232641470487)) (lf 3195163)) (node (node (lf 3556941843) (lf 864785694911365164) (lf 3556941843) (lf 3556941843)) (node (lf 169328347742228) (lf 131954818023496) (lf 169328347742228) (lf 169328347742228)) (node (lf 1603336999258325028) (lf 16846274670) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3514795)) (node (node (lf 103364428988556) (lf 1116991671687921716) (lf 103364428988556) (lf 103364428988556)) (node (lf 175926222913568) (lf 1026938371241181270) (lf 175926222913568) (lf 175926222913568)) (node (lf 1080995317645164718) (lf 12752044070) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035922481624170540)) (node (node (lf 56628540137507) (lf 117659958689846) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416439491) (lf 16442785800) (lf 120410416439491) (lf 120410416439491)) (lf 25233924184) (lf 1080992560946429963)))) (node (node (node (node (lf 1138821) (lf 7896017195049270280216) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 1117015865104990262) (lf 12416491657) (lf 12416491657)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (lf 210015244632158)) (node (node (lf 81605370723245044590002182) (lf 9150620972045170425880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 7896107289032050409536) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066907) (lf 1130525563669954602) (lf 122610245066907) (lf 122610245066907)) (lf 3440941)) (node (node (lf 118209782161559) (lf 9150548925446248644652) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 1053952272424058952) (lf 105015642742935) (lf 105015642742935)) (node (lf 61030076604459) (lf 855777397084340236) (lf 61030076604459) (lf 61030076604459)) (lf 3391859)) (node (node (lf 123708011454617) (lf 126455917625396) (lf 123708011454617) (lf 123708011454617)) (node (lf 1859779) (lf 131956026097776) (lf 1859779) (lf 1859779)) (node (lf 811059) (lf 13154844740) (lf 811059) (lf 811059)) (lf 475147))) (node (node (node (lf 2483134469) (lf 1053925882802421784) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664867) (lf 963875879145439290) (lf 96218878664867) (lf 96218878664867)) (node (lf 132506252353681) (lf 16845553686) (lf 132506252353681) (lf 132506252353681)) (lf 3293443)) (node (node (lf 5436219409) (lf 9150395803058917769260) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 8855401031261475225664) (lf 11879686289) (lf 11879686289)) (node (lf 123160269340878) (lf 16845832280) (lf 123160269340878) (lf 123160269340878)) (lf 3359035)) (node (node (lf 10330573011789929414664) (lf 9150611975841031946284) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526453) (lf 15302656100) (lf 12953526453) (lf 12953526453)) (node (lf 16175177901) (lf 104465953882132) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 1351717) (lf 8855491096656953032756) (lf 1351717) (lf 1351717)) (node (lf 13893181635) (lf 1053967665586847844) (lf 13893181635) (lf 13893181635)) (lf 1859763) (lf 105562445430848))) (node (node (node (lf 188423) (lf 8633977029991542095896) (lf 188423) (lf 188423)) (node (lf 1351104630041640972) (lf 1835066) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698569875) (lf 138001058627616) (lf 14698569875) (lf 14698569875)) (lf 3162383)) (node (node (lf 5570224147) (lf 1053936877918699564) (lf 5570224147) (lf 5570224147)) (node (lf 3959840803) (lf 8855491103254022799424) (lf 3959840803) (lf 3959840803)) (node (lf 15772459235) (lf 1130517869235929162) (lf 15772459235) (lf 15772459235)) (lf 3244369)) (node (node (lf 1269787) (lf 981884786404933684) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 136355146301546) (lf 12685058221) (lf 12685058221)) (node (lf 69826438291503) (lf 855777398694952996) (lf 69826438291503) (lf 69826438291503)) (lf 1053925885017407512)) (node (node (lf 12148121765) (lf 7896071254737473241142) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1103472077786349576) (lf 44535120437257) (lf 44535120437257)) (lf 7986667575) (lf 128657491050503))) (node (node (node (lf 1269899) (lf 8634040080386325397528) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 131956428636218) (lf 3288719399) (lf 3288719399)) (node (lf 14967038163) (lf 16845668388) (lf 14967038163) (lf 14967038163)) (lf 3244321)) (node (node (lf 10268876947) (lf 8486403088396713525292) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 8412679177889687191624) (lf 101716973625493) (lf 101716973625493)) (node (lf 1099004218327990436) (lf 82472499068936) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457381)) (node (node (lf 6375612447) (lf 7896071253637961613364) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 8855491115348650704982) (lf 106115691323553) (lf 106115691323553)) (node (lf 202317723713616) (lf 792726998811541546) (lf 202317723713616) (lf 202317723713616)) (lf 1116987274916986924)) (node (node (lf 10847144912193109417990) (lf 126456051843126) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1053955576127045770) (lf 1130496974353940492) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140754200461496) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204363) (lf 1008906382290108440) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 8855464076158700388406) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (lf 17248952545)) (node (node (lf 1433739) (lf 1053925884144992280) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 14631305280) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126021967331868826) (lf 138001461411888) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3244337)) (node (node (lf 963870386017198226) (lf 1035947772606201900) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651925142) (lf 126458199326806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 131407546245347) (lf 792710506137124876) (lf 131407546245347) (lf 131407546245347)) (lf 3375481)) (node (node (lf 2617548835) (lf 12080627764) (lf 2617548835) (lf 2617548835)) (node (lf 6778560579) (lf 1053968771675144294) (lf 6778560579) (lf 6778560579)) (node (lf 2056437) (lf 130854232637528) (lf 2056437) (lf 2056437)) (lf 125351036928007))) (node (node (node (lf 9463472261) (lf 7379562404179991855128) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 1035933474257109050) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8855446076609906933904) (lf 1130496975293464602) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3514795)) (node (node (lf 14026940557) (lf 100067101294636) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 1053962172457893952) (lf 12953460881) (lf 12953460881)) (node (lf 140752589668560) (lf 138001864179780) (lf 140752589668560) (lf 140752589668560)) (lf 3522875)) (node (node (lf 88520954929289) (lf 9150620983040286703660) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 16644833400) (lf 16711622837) (lf 16711622837)) (node (lf 62129856929895) (lf 87970996813846) (lf 62129856929895) (lf 62129856929895)) (lf 3539327)) (node (node (lf 55528894341157) (lf 864791188308705334) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843529) (lf 9150666050922397696102) (lf 15503843529) (lf 15503843529)) (lf 2007269) (lf 14362435670))) (node (node (node (lf 79791760533807327459983364) (lf 117657945423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 16107044922) (lf 130303739125901) (lf 130303739125901)) (node (lf 679957) (lf 134700912541728) (lf 679957) (lf 679957)) (lf 3293455)) (node (node (lf 12013707411) (lf 7379562415175108132908) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1080969472141819968) (lf 12148170899) (lf 12148170899)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (lf 3539285)) (node (node (lf 119857170497674) (lf 9150404814656219037748) (lf 119857170497674) (lf 119857170497674)) (node (lf 105565935550638) (lf 16644030584) (lf 105565935550638) (lf 105565935550638)) (node (lf 132507192090799) (lf 792723700276658212) (lf 132507192090799) (lf 132507192090799)) (lf 83572212875288)) (node (node (lf 15369412773) (lf 8633941017687197483062) (lf 15369412773) (lf 15369412773)) (node (lf 14027399365) (lf 138001461084168) (lf 14027399365) (lf 14027399365)) (lf 16577781975) (lf 131956428857456))) (node (node (node (lf 9887652990688889487364) (lf 1026943870544150552) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 1080989262411497530) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 138001461329958) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3309861)) (node (node (lf 12147925125) (lf 14631141420) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 119860190232648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 61029808365607) (lf 855780695350837256) (lf 61029808365607) (lf 61029808365607)) (lf 3391851)) (node (node (lf 1318945) (lf 8633941016587685855284) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 128657894621290) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132507192107185) (lf 1071961176328224810) (lf 132507192107185) (lf 132507192107185)) (lf 12080734260)) (node (node (lf 12282355879) (lf 12214845494) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 138001461116940) (lf 1695823) (lf 1695823)) (lf 2056429) (lf 94568200896536)))) (node (node (node (node (lf 1597587) (lf 9150404799263056248856) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1035927978309894198) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540187664) (lf 1130500273559961622) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162371)) (node (node (lf 1187857) (lf 6715425585324827770924) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 128655746220096) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 69825364418639) (lf 1130525564072607792) (lf 69825364418639) (lf 69825364418639)) (lf 3473717)) (node (node (lf 18143619768341) (lf 1026943871886327852) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719541) (lf 14362329174) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224444023324234498218) (lf 12751831052) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473785)) (node (node (lf 3422904355) (lf 963869284760207412) (lf 3422904355) (lf 3422904355)) (node (lf 125907571876035) (lf 128657893867626) (lf 125907571876035) (lf 125907571876035)) (node (lf 2056439) (lf 1556568) (lf 2056439) (lf 2056439)) (lf 131948912001035))) (node (node (node (lf 10000375941) (lf 8412580072309605793816) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 105561572507706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 680003) (lf 1130514567479771162) (lf 680003) (lf 680003)) (lf 3211529)) (node (node (lf 14027071633) (lf 8855256905078282829868) (lf 14027071633) (lf 14027071633)) (node (lf 8855301943827497320592) (lf 123158188245056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140752589553824) (lf 138003609010270) (lf 140752589553824) (lf 140752589553824)) (lf 3440961)) (node (node (lf 101715094446217) (lf 1053936879261270060) (lf 101715094446217) (lf 101715094446217)) (node (lf 9150449853405433594008) (lf 131956697071716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69826572574799) (lf 12751912982) (lf 69826572574799) (lf 69826572574799)) (lf 10200743943)) (node (node (lf 10773348923200854310916) (lf 123157516599350) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909071) (lf 1080992561886003306) (lf 15503909071) (lf 15503909071)) (lf 8121147495) (lf 16107044871))) (node (node (node (lf 13490069641) (lf 126454038577176) (lf 13490069641) (lf 13490069641)) (node (lf 6936768500368374268044) (lf 1080981565829988410) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 565269) (lf 16845635616) (lf 565269) (lf 565269)) (lf 3227927)) (node (node (lf 14161207443) (lf 8412580083304722071596) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 15034024008) (lf 1482805) (lf 1482805)) (node (lf 8634112179769926238370) (lf 16846028880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490135)) (node (node (lf 10805747853) (lf 12080070708) (lf 10805747853) (lf 10805747853)) (node (lf 12819284142) (lf 1080987070233444438) (lf 12819284142) (lf 12819284142)) (node (lf 1080995317913796814) (lf 11006574628) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 119858310512647)) (node (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362699776136) (lf 1103496267042521096) (lf 114362699776136) (lf 114362699776136)) (lf 2039929) (lf 1035953265466703879))) (node (node (node (lf 11610988677) (lf 1117015863091724312) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 1080990361923141690) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 16443031590) (lf 66526426882121) (lf 66526426882121)) (lf 3260711)) (node (node (lf 47830433718291) (lf 128654404042796) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396180759362289702) (lf 1080987069293920328) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1612353544697692198) (lf 12751798280) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3285391)) (node (node (lf 1297054836638023696) (lf 981894682009731124) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5033730115) (lf 1117018066544164964) (lf 5033730115) (lf 5033730115)) (node (lf 1085498367919390896) (lf 11409227818) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 12214951990)) (node (node (lf 1035927981531652258) (lf 9150548930943806783542) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 16442818572) (lf 6375989323) (lf 6375989323)) (lf 2105533) (lf 8486276976612030644248))))))
set_option maxRecDepth 524288 in
private def p25926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17cc2f885a70b3e2e062858b808f9f01a45ea85f10be637cc5fa8c3f18f233440b9819d080639ec04f80ad015e02a40518c53199e2f7472e8bf8819301a45ea85f10be637cc5fa82710482090c12280c90ada0a5c14c87cf187e31e4668817300a2391c201863097fb394433e47cf8be617c428787cf0802143c5fe8069181e18a433e8e47190131ae0c5837c981f17cc2f88653011e05cc0b78b771862062c55b4bfd97fa31ac66d86fd80da0104040c0b701010326064850f0df924d60288e468dfb17dc2fa857d02a317cc2f88b86819309140348bd50be217cc6f98bf504e22fe461f8c7919a20144723840302e619ec33e86250c52199c32986fd011e15440578225199e17c42f98df317ea30fc1388407126a33442018173011e054405680c918a6057c6074e9d808202021f8c07307e13a6e2fc8e9b00c604dc09981629d3717e474cc0370072059a722c4051c893a5e329808e9d2b0c2410a4e47833a07b2722c06d0be617c41f84e398bf217d42d5859f06320df41ac4cdf803a08fa626c15b18992fd60378e4697ab104c49ac5f30ed711d4258476799ce0a1c5ea86cd1d2e1dac1ad835f064a0c3c0fd8c950bea17e41be8361010a09d403485f317ea09143b3829d0d261a5431086250d06192449a8dcf017e3a3c04e8159080a01dc002802d0456143c60749358bee17d42c089350ada337a49ac5f1126a3a5449d47738ada223444d854311251dae6738e9717aa1b3472a82871c72399c1ad835f061e07ec64a8bf506c217cc1228e4507ee0ff42018767013a02fc0c884ad19b51d9e2f887730ed6150c3b34e958a86250a71cc2870bf217d471c82871d29391603482450146391274bcbd50d9a39541438c871d2b0c1c1af4e939be630fa001c05500060422748c7270d292f86039840501392f565ea820317c13a1638a865e9d07197c728c7150ca52f861438e8517aa01b47418ce70bf217d41ad835f013a0d841be830f02b639441208be108263a3e7478c4302ea305a747c17102e630aa5f0cc951d1a0fdc7228407040a2f82722c2710be617c414e8e450d26001c0278621183a1a0c6f9822b0a1e3092746c06700d230da5f0c0af01522f82728c04118cb01b40404bd5850e01b47418ce70bf217dc2fa826106b60d7c1b08307061e3a141be809d02b631946438c21192a30ec13a817100ce0fdc036804f1c8a02a47288bd498cb32546328243190d3a2e392865c9d13013c7324e87809e00a405381231c7f01540478e3f0c7919a637f86689d0b17e42fa80b31c713a0e2f881a5047d0e9e1eb83a69d030dac18383589cff0bec1b08e729cfb0ab41ad4e7b84de01440478e450ca60d8431483590cfa0bec0f54e799c920d8417d83589cbf397c33c4e7782e2042273ac287063139ce14e8def03d539c639286789cdf1c9c33346cd8bf217dc2f8826504d201c414181a3047d18b60a9808f0cce0f8e39386508013054c33386690c4a18b432886cd011e00241f14e6d84fa0dbc1ad4e6b86b602741b083f702fa023c71f866c9cd3188431e80549ccf0db41ad4e65811e193c310866d02fd398e06981129cc3042402a865d1cbf1c9431e4e5d806e04dc72dc3db00c53966203809c9caf1cb43864e558be239360388e4c9ca701b403781649ca300dc0404cd78be617c466b4e4f8e5e1bde39486f68c631a0404786310cad391e2f98e469c9b0a0c11d4e4b80de391a724c19d03d5391e06d81569c8b0a74721c08f1c831a4c71fc7250c9d38f62f985f107fe335e6f98cd68e13024c1af46358c6a1c2271dc49d097938e61be835a9c6f16f431d860a9c6b075c6f84e338be638c603781569b7b16f46de4e2f85160d6a356c5f70bea17c41aa82b90afa161420585688c7318e43564e0b9c161aba31bc6370e4138b670a863b8c761caa715c10f063138a62de860c9c0b38143574e27858a38962f28e2385ca388638c869b8e521a6a70ec5b91c39387e216809c8c671c6c31986bf06c518ee31d87170bc9387616982f2865317542da8615065217aa70dc5b50c2217a270cc5bd0bc9385e31d86ba9c2b17243064e138c761aec1b24e1186ca0c04707c6bb0d4b1cb4352469d8d3a0d9431986be9c1b1cac705c72d0d31382616182e49c0f041418047118e22164a332c6370cc9381639687169c0716d42f44e01831612fa6ffc6330d520c0236cc72d0db137f638e869c85570af4155809c9bf70a0c11b4369853605ec1b44df9850208e2381c6090ade10e6395872d0e0510c62188095087137de2e482fe9beb004400f83a49baf0e2c6eb4df380e610341c583f49be316e4197834905e117be30985ee9bdf19e439286929bdb0d2c303413b817204ec0314deb8132008a6f4c40d0781379e2bd858504fe379620b809c9bc716842d684769bc318542f74ddf8ba217b26eec5b50bdd2a162f88a849bb702f415f4dd984fe159a6ebc073081a0fb225ac4b50c0d37562dc81d709e5372e03983851b95374e20383d71ba30e0c1e14dcf896610242564dcd87ba018a6e5c40507d907360f081cd004537261a686069b8f0a1411d4dc5834a08da6e1c5e309ca370638c86eb8e521baa6dfc423085602726dec5e30c1636ee38b8db98e5a1caa6dbc5c1090617925afc47b16bd36d62e185e49b670a5c2b94db185920d026d7c1a5050207fa6d6c2970495) (q (ReplayFast.packedGroup 6 0x62c53643f59c420b8a116cca7052a0a3c1208e9b17ea17c43cd8799184632241fa8243048a31dc6338bf7033a083c0ae822d17ae30343438ea702421c5432080548d17088461e865b848217c472a89af04a230dc61d86291cce3974619882f1862196660b8123179109464d78e7906da3252110c5f90b2e16ac2cf85f10cb61abc396868b0d3208844d7865912a62fd47548e3906320bcc1ad81fb04a21ab406442519d5207ec4d7835b1cf238e42fc85970b4e17dc2f88e6d04020ae40b484ed0ac201d4673825113563aac0db8ba70a7a2eaa128c5f113622ebc0db825092a730ec32cc221135e0db2110ce870cb61abc39686bb0442325c653820b18ce0d8c4a942219d0e30f45fa8c2304823a6c6448221176a196c357872d0d32090c1228bf702ba303406386591d570b141714e878cb61abc396869904820bec1648eab1d523a6c644822101da31dc65383f58406081c6338243192d03b617d8ea904823a6c6448069194e03b41218247192e2fdc1088bd7016a2fd4611806f0be617c40ab815b003e31440b68e8707ee02741fa827f1d4b32e42008cc69d3701bc2f88ea481db329c03782410be2319c171820f04162f5c64b80ed17ee091464481a3047903b60548ea717ea308c0ae8c0d018e04843128e9b01d93aae17d8c3d1d5326bc1af4ea5847a328e00e8e3292ef065411e49538b2e169c2fb85f109da25dc4eb8a15036e254a4bbc325064225dc0db8ac098df06dc6374bb58b2e16ac2d3859f0bee17c45118317063a0cb4190820303f62f044d884ed176a16fc5d781b70986370a32dc5f90b2e16ac2f88343068a0b4416482c50442196451189b106420bcc71c8c3d135e328a32cc65b0cb226ac5e48c3b186708441078c39048630ca32ccc3d17ae2fd46118ea517ee05740ad8c0d18a2047c5fa8c2302b631440b6815d181a013c084865d0cc21c9437f86590cfe03b4724803318ee08146334ea5848e0914633820d192d196e2f98ea5187a01bc5fa8c231d5231440ab815b01aa2fdc60680a10242196a754cbf51846029c091865b9d4e013402a863d0c7e1c9439386790cb6392463b80ed17ee091c1228c670402325a076c15d01da3032753c025004e2fdc0ae8c0c9d4b26bc4d58ca386b617c461d8953864a0cbc4a949ab935e39e44d5835a935f0a2c13e80c893572fd471c85f90b2e16ac2cf85f119460ae4153836b06be0bcc18c81fb135e15844d58ea38a7a339a750c36d06f939e65fa85ab0b3e17c414680c905160db41af835b1cf20c6274fc2c906852fa609181211812056c5f4472b8e5a1cac7144e9b8cb61c9c31f4e7b986e143c61f4e5b8b0a1592658c28d01920a2c1af8cb11cf60a34064828b0bf216ac2cf85f50bee17c418c835b06fa10542b2821b042a161405c81370076396a74ac40b01393a36136826f18e139ee14680c9051617c4717835f1cf307ec356c6ad0ac118861ff86209cbb0c241af4e3981aa38ca658ccaf05160db2657c28d01913096629816d1849324e1848112985f30bc60b816b18353206625816b02da30dc5fa8c1c83e3014432a867f011e15340f84c798456023c1f186848d071c943414c5f8be617c46f98c8a980301c414185f1047608fc12081951cf52f4638a867c96b31c54320462580a23972310cdf318f113e639686ae819303245e8436d86da0d6a1f8c28306b50db6192835e82a317cc2f883f08193328c0a884f9015a03241b68c5e819313e464080c9033a339c287805100d6328c13885f70bea17c41ac82fb1c9219ec312868504560a5414c857d159d13e667380c90a1e2d640a88c81080201ac651827109f205b40b88621048a317c600815b188d18860ce805104561a0c34286210c4a1a4c33d8e79053918a619c832b06b113e60ce805104e217c473d808f0486193c32986210c521a4c33e8e471c9213e417d82fd06b20d8419d832f054214f44d88bc105c61b3671085e28193032472a8c928193324c366806d04822d646408ce7080201ac0648ca30ece17c4141823f17ba00740ca8e33185e39ec0568c5e985f05b40b88c3096b3032461745a98d0a3a4414f4151819230843b380c91c722f74141859f19ce17cc2f885a9190e143c0a88dcf196232bc23b846516b105466738767019238e45ee8283190e143c65185f70bea1604656856d02a104ee01c813a9cbb009c02a4e239c46178a640c76719012f762d5859f1cce0c641af40c98ece2f740644e578e4e1922721ce43053d33562f885f31be503260648bd18be617c46f98cd48ccf0bec724408180da0202064cce70cce143c06485f70bea17cc2f88bd09ca336e43744bf997aa336a5f7c5931cae1ba25e8cb8b0a7a15f45c3466797ea3a340648ce7194609c43b385f30be231c461b80511be62f545e88c8b191e10040b9808f0c9e194432986210c4a18a434986670cfa2fe40f582fb06b20d84150853d0a6e2e2a064cbf519ce328c13887670be617c46f98bd501922f746388c8f186e322c2018c0e97a3027c05680af0152028c6258c8d17a239745f74c0f97aa323c0b9806b00a22fd4607808f013e02bc0548c8d17a20f6c74d4c0f80d6014432886530c4a18a4333867d03da2fe6005815297bb17c40388283047608fc1af81c31d291f3e0348051033a391c115867b0e4e1a12064cce70ece328c06487cf0a1e) (ReplayFast.packedGroup 6 0xa0c72047d597061b2c0a88c9d00ce01342f8853508160a2c720835f0ad2321417d84f50c4231cc7508273193e05cc0f746cb82a217cc2f884190d960fdc1fe83f919ae396c64a46cb82a22e3c064841902a217d42fb8b8f0b022e0c6108bd50be61b2c5c78c6f170610640a885f50bee1604033804d0be2339c63b8a850ada1f5403884f51c8618c4120897697ab2e0c20c81510bea17dc5c7858117aa30863cd8a858be617c46738c890ada37cc5424bd588262f542f885f3171e10640a885f50bee16045c18df318de026c04c8067009a339c65c856d170e390c2878241047632225c7c419171e05445fec4151cb52e3e20c8151171e2fe620a8b7a971f17cc20a8b8f0d9705c43654b8f970610540a88067009a17c463b8e7b04de32240ce8e3f0ad2157c04b80930ad6390c120824504862fdc74e8c669707054464b47d58ada1f525bdc5f50bee17c474d4a859972143c5c347d58be617c45c78b870a862e0a1f2ce8d04e631ca0a8c5f30be22dec13d83e507ee2a143108ce708020544060809d0faa15243e8415182a2333a542c3f707fa0fe473e8cd68ca332ec67380c11cba194404e476b882e102c66d43e596f609ec2f98bf907ca05c47568e6d0d972f543b58c2287cb0f945bd827b06be0c3c17d8e811cda2fe43cd8a851cfa339a328cc5919710f96033804d17f22dec13d8cc7011e194439386cb0f3617cc2f883e517f239f45bd4bf996f609ec3cd8bf91cda0d7c7408ead05f60c3c20a8ce7150b019c0268c8704ea023c32987150cbe30845428123189d2fe65fc841317a92fe65bd879b082a38f4033804d0be617c404786510e4e1b2c1f2cc8919ce37cc1f28cb897ab05cc65f4b7b8b56167c661827d06b60d7c1b5831916f6317c5fc8bd51d752fe613e8ce717fa10045fc8e5d17aa334262fc3f708323ac462f4b7b998631d45bd8e8719ce09f41ad836b0be617c46568df3018232ac04e80710fa2143c6434e8784fa0d6c1b5873519592dee63a8cc304fa0d6c73685f30bea17c420c8eb1097a2dec5bb87cd055615945bc853919cd31d663a8cc304fa0d6c1b58407195931d604c8cc304fa39b463a8e871d7d31d6661841519ce026413e835b06d631d413e8e87083209f41af82fb1cda17d425e8ec09d8709f41ad836b1cda313a760c067009a09dc2f985f116f62ddc2a181ef83de023a75fc17302d6316a75ec2731c9131662f985f100e231643e847358be209fc39a4ebb87ee17cc2f8827f0aca37cc2bc8cdb07fe333a75cc12d02fd317e2f985f107f60fe462f4eb7817a02721f2c50f07c92f365fb8bcd19113ad6204809c9d4b37cc7524eb39cb63a86673828b06b617cc2fc85f51b9e3a82758c5f3095a17d473684be9d07023c741810a9cb717d42fb85f10516396a757c5f31976373c6284ead829e05ac6178c51061e0d7a754ca5514b6150c5294ea384f6027274dc2891cb538fe0268e3e9d0f17cc2fa8413095a027406080bd097d39f614486209cf717d42fb85f1050a15947208584979b09e45e64e5d80e61014060809c80f7009403d4c53814e02a472e8c529cd32d643434e67882205426f7c2a11bde39225f9c0a901422fca730c5f50bee161272ece6d193139062fc85f70be201c411d823f013a068c05b82689c7f13d43184cc79c7e09d43108cc69c7f1e6c6444e3d991209d46634e17809a048c0854c4981da39ec62446218be218824b1c12312c5384e327808e8cc7198c6444cb1811e39041504ca78be617c41ff8c959be632e2637ccc704ee31da62fcdf319a118c631881ec98b3143c644470f8e521c3c2c94c33809a30ca623cb590d2d30ce01480548007048c053826f000530a6034806b18bd305e0268e3e8cc709b464b4645809a305a310c5070ad100162f985f10c41000e02680030dca1a040f5800b000a3982001c04d0c8a198c0014bfd880638f20f7cbfd03dd305e734864e981709f41af43e3801a023c1f18622980b09fc2b44be981a6324a5e6c06d0be2095411d4bc98ca2023a5e3c27f0af51e6e03889328f331e6c3cc4ba7809a02845d34bb58242302a5d3c07700ae2d643254a85819a04224e1c27d06b508a60348228926717c449949b197ea38e40a149ab8e5e1ac639486b092c70134053816d02fa0424742866e80eb17e471980d502d201d45fa8be9180a04a460d49539cda30e249dc6df0d7d24ce0d28281047d1e6e3cd8c1b025a2f1a3cdc127024a2f323cccc2918b2048c5f247358af2159231bc6370da91c6e2de85e28d5f384c35746df8e3a1c6a369cc3d17ea308a356cc210d172fd461d465b8dbe1b9c39a45978e521b4a1b6c11f05c9094616282e481db330c0768251196230e2076c0ed0b56167c2f88cc3135e165c6238bf51d520db41ad8319055a0ae40fd893b0ac23a8c499465986d630ea314c9af06b5165e66189af0be239f449f422d86c6385c3574221882a1592076c5ab0b3e17c41108a85045a03b44d7859717ea3aa41b6835b06320ae40fd8a8314fa1584751459781da08b41108c3b1cda30c44d785f10c52084472e8659105d03b61168221187a329c5fa828d0b2e16ac2d3859f0bee17c4103820b063a13b44e18a7501da28e41978c6f12c503b61208e9b17ea0d8c6118c8918ee1af413982fd0d3603b2116c2210cb61a2c64b85f10bf217d41168a3906f2))) (q (ReplayFast.packedGroup 6 0x23a062c0370162319204fc0c11cb102360608eb48113007c1d54085854e027203ac2a90139014e5eb8005811a014c042828706b60d7c1b082fb061e001403a8e6d185e0224207862080eb0014042807501190016046809f1cf2021404680050ece027c037828706b617d42fc835f060e0df40c3809d082e0c3c0298c1f02ea327a002c09f011a0214143835f061e0bec1ad83610f3639b431080050112105c673409f811a0214143835f061e1e6c02985f3185e3a3c3308e6d0cb9021666a808507e6023404f80c8800b014c00280ed1902143c612409f811a2fd41f9853505160d6c1af8bdd06c20bec04484171d6502262f9806f02ae03145fa80530112258c0ba8c5a8113306c0b78c2a810b0fcc029808501120234002804d0be230d461c809f00e23954141823f04820d6c1af81951cfd027e0028053010a022404685f10cc230dc145835b06be0d8417d86570ad6088203ace670ecd014e66a808d000a03b42f9817d0f360a1c1ad835f06c20bec187805308ea314c135806f02ae0a840628e6d02a219442878ce680a702340be828706be0c3c183835b0f3617e42fa809f021201bc029876706fa061c0f78bfd0119014e2f9810900de055c062808d06be0bec1ad8361000a03b40298e6d00ea26c43288227104d0426046835b000a03b42f88661186e09b41138223187210542b282ab056a1d6a04fc08d02fa0a1c1af830706b601342fc85f30bea0f9403781571c7203142cf837d030e02741fb8109011e01a4035809e82130234143835f060e0bec02686530e2a197c3128bb502111896046828706be0c1c00286ac8b3f17cc0378157018a023471c828706be0c3c17d835b06c21e6c0268e6d0c4201d4328809507ee01a4735808f1812009c32243e5811a05f4143835f060e001461d417d811a16ac2cf817d04d62fd415089c318160dac18c426b8152029c046800512a630c20bec08d0be616ac2cf85f102fa09ac1ad835f06c20bec312806f17ea055c5ee8319003a03141b5823f07ca1942312c08d04d60d6c0028c3504de196461c417d87e60234064817d07ee1894037808d1c720fcc145809d0d02396a0bec08d0c4a26bc2f9806f02ae031400e8bf5011a01342f8835b06be2f7411f836105f601d43288069011e193c32987250e2a19b432f817d0212306a312c3f3011a001461c8c3f186a18941ff840107f2310c7508c408c4b001461f806b011a01340478c010ca6198461b8715051619f4333835e87e7023400285ab0b3e09f41ad835f06d61a2c18c408d800a17cc2f88c3d00de055c00f808d07e632e2046c0050da630f42f9806f02ae03546068121011a0a8475380ed00d6189463b879b1912198c2878ce70c92305c0ba816d197e314432ec4171b9e2dea324c3f71cf9189603580050da630f42f9806f02ae03546068121011a0a8475386250c7e1c9c324865d02da31440ad807917ed19760468c97000a1b4c61e85f300de055c06a8c0d02420a84312863d0e4a1974327826f00d60314026808f02160fdc1ff8463096232fa20fc56d083d1b2e21485848d0317e405f867f816e05a2150c0a7015231345f9408d800a03b42f985f10542339c046850f19290236046827919110abe157809c8c4317e42f986208cc300146244651983a258c62542a1800a17e42f9827f187a01bc0ab80d5082a0a82310c06f02ae0354150c2a1013911d600280a7014202ac62a8bfb02b63102150c0b5017a05a20a8c40b0e69023600285f30be230f4644806f0119027e00285f30be230fc645808d99be055a002c005013e02a4055808d02a22fcc64e806d019207be1458e9482a3023400280a71d85023600280a9192e0014055808d1976054413d84070ca105460a88005014202ac0468cbb013e17cc2d3859f0be22fdc673806d1c8a32e42878b8b080e02741548b870a7a2e020a8c0050152325c00280a11799023600280a9011a102c39a8c96811b001405580a10152027c64e8bfb04fe01b4045c415013900160a8808b0192022c0f783f70d9605442f8853505160d6c1af85690aca0d8417d856b054211d473381fb011a3a843108657000a31f232bc04d1bdd188664c83ff193d11d60a881ef011617c41fb828b1cc21592150c53507ee188432b82a11cce322c1ff8ea1191d022e0f7808b0be617c4752408b83de0fdc73e8b830d0207bc045808d07ee1b2c02680530be6329c63b8cbf09623abc6e7847508c6308c3cc80cd1c2e197433087250dfe18f433f80551c8e00ac27a8b8e8d0307bc2f985f1150a3a9233cc32b0629195e1fb8e7a8c43327464282851c8107be0a88cc303de0322150cc8d050624ca0f7ccc30d9605442f8828b06be0a84310840b0ad207ec2f88cc30516054436587d503de09b41508621081615942b5835b06c214d4033804d1d4231f40b98cb08c432fe463d42a18faa07bc1368cc305160d7c17d835b06c21b2c033804d0be2392434086790dca1c9432b8693011e0a840b9856b0ed615920f7ccc305161f543658933081618843ea81510d96330c1458933081625dc2f8856909ea399c645835f05f614d4033814f009a31c47508e8d03de303c747493386be0bec1ad8361009a17c464680711266395411f8c7b048206541378e72971f374c65b4b838d9632ea542c41502a239ec64447d582a22e0c3ea80c892ef) (q (ReplayFast.packedGroup 6 0x341c1228d549cd313142724e6783160592731c2250a25381e2e78e069cc30d340368017001e01bc19c832f01f2059a36bc6810dad397e33b86b49cb7170c72d4dff9bfe1cc272cce590601396e18085e51cb318e43914c4b8b72312a72ac07300de3926223849a9c8f0d340c181649c8b060c1bb4e4180da01bc0c281649c7f170c1648e109c7b174c2f54e178d6e1cc2647c34b191d384e2e98dfb8c2a17aa0d4c1a9035616ca6fcc3530101187e02881970c3d37ce2e2860a9bdf10541e34de984f2094c6f3c1a3046d379601d80628e571cac38b4de189d2377e6e085e288e71124239838f0b6537461d880229b9f13142734dc7981a144a6e2c5710c6a1c7a6bbcc211b69337e26184c91429336e2b6850f17e5335e28381fe99ab01c4141809c99a309f41ae4ccf81c238c2663c6230c7d32fe0278e829977174c65cc6131c0532de26b85d90b6532c604a80930ac9088e136829d044608a2656c26d0332090c1154cab81b6046a653c413078d31ee2068c7a993f0b4c1a882f286af0a0c1ab4c9d816a319264ccdfd0d7d325e11285391aed02361be808d097d325626184e48b27164c2b84c8f855a0df2646c33b0c91322e07a82f29913073c1784c878c2a181a642c447092d320629c860a98fb149c3034c7b87160f0a351c6a30df131de3088606875b14b42c243a3874600541d64c75870a0e92639c68105c531c62d784f098df05dc25d4c6783ba0bda62fc5db062d316e30c82b90af931661a481d705f1315630d84b698a7185c3034c5180c20532627c617085212fa626c2c306010e1e2d684ed09d601241c383a498970d2430342f585a60bd2624c49d1c51310e0c284b898831acc6fe8250987f176c0878316987b127424b4c3b899e147261cc18b06ed30de2ed810f08ed30d630285ff0af530c603083de985f186415c837c98571c642f24c2589a613440114c23983e12f2610c93b06c9307e0c4809c849b0a5c1264c1d8b32147a60dc4cf09d9305e1628346981f01ac0348bfc981b1b7c37c4c098dbe1792600c409085e02725fec4c50a291a46141835e880301ac200869097f7135428e44ab89562fe6223849497ef0254049871109aa15925fac447094a1252499c52912652fce12181990b512fa631e805897cb010c632437b89ba0dea280c5010a0a16ca5eec27d057d2f6e1c7838d0b652f5e1a882f0801b198c0064bd580860e261c483a497a7101c1e14bcd9bce12da5dac2d305e12e9e20983c8971f00fc6324b8b8966064a5c1c82700ad1086323866d08412e06707836296f7133c2754b598986139a02ac47500a92a1605a804104b231924d8c3530a5e099a046c27d01191b560cc822b0daa06fa39ac7350acd26be26a852292ef155404e45938c6a164a4b1c4170e21254e1458de49267133c29148278c7e1f5672b80788f9f0b141a0468984561a2433481528f37101c1e0479985c61dae34d87678d7a0d8a3adc40708651cd62b285010a450976049835a84b7097412d86068e5b0e0c1d2472981e20714011472787060f2203dc0a9048a01ea32bce5f0cad1c965ac80588e3b10546e847158b7216d419f47138c5e1a62388c28b0acd1c3620383c884c714ac130425f84c6181412f45a984da16a4115470b81663192380c01d01ba0bcc0f146ff8516027237dc38307511bd605b84348ddf39a402c46ed8d160d921c4c389070e16ca373c1730d211b96145835c8dc70bfc36ec6a50d311b5633a86868da702fc219431b86360452368c2ef0d93011407c431b8bb60c52189c3130b4a0c6a363c1731d11002603580088c63014431841f184ee07c2362c03901f11b0e0328ba6800705b4001407b80ca01ea35cc2730f9d0166026805880ab013402a4057809a015a0f5c05103d508ae034822a82a7019c0a9410b809e042a03cc06500f109ae2da826a8d6f1c7438846ad8e3a1b72354c71d0d511a8e38e86ec8d1b1ca434646278e2a189a33ac7150ce91a463928e128c3f1c9430f468b8d8a1b0a342c6c50d6d1a0636286a28cfb1b9c36a46778e161bea339c70b0de919c638586c88cdf1c2c377462f8e5a18ba336c6b90da1199e37287008cc71b9433b46618dfe1b8a32fc6ff0ce1188e39386228cbb1c9c36346598e4e19ca2c9c7130b2518be3868592801b18bc006462b8c560032313c6270019188e311800c8c3f187c006465780a23af232ac0cd009e39da329c0711bf119460388dfa8bdf16d42f7464f8b6a377a324c5b51bc10fb603983ec89db16dc27642f58b720bd217bc5b905ed0fbe03983ee8a3f17c428f423f80e208fa11bc071046d08e60388238847701c411d464580e2371211ec0710479125e2f984968a4717c429144998be6126224dc5f3093512562f9849489d716dc27544f38b6e13ca277c5b709dd13c62db84f08a4317c429045258be2149228ec5f10a390bce2dc82f285f316e417c42f18b720bc22f6c5b50bd917ae2da85ea8c8304d45f446258ba2386a310c38b1bd100160028be48bd300145ed459f800a2f4a23ac6410e2a0fce337817e87cb04c4731437b89b6008a1b9c70b0d210a861a5826084d7174c2f442239d221a12110c4ad095e111c24d41ef817e10d20f6c37b0bfe0dca03bc06501460924017807682fb01bc046415780e2371a0a8c01300c50426142856881db01440f6408f8caa) (ReplayFast.packedGroup 6 0x21fa426c485091221326e3cdc70bc52c062438b008c6f18dc2304fd98586170c17f4fd5881e12ba576caed1fa93f5e0c181631956051a576c47b090a2bb27eacb0108f22d827e9c5bd0b8616fc50f4fd189a6071c2784fcf899214dc289463b8a7218ea7e6c0910326394a7e5cfcb0906122c5764fcb909a11fc4344fc98b8617044e740b382c6059c05981929f8f0a5c1b14fc584f208e27e1c38507dd3f0629c8ee69f7f17f42f54fbd8bb207ec266850a9f7714b463b4f818bb23e027dccedb0c153ede6e2871a9f6b14f42b743c18a1610541e04fb1836e16f47d84fb3852e06dc3cc4e219c420b9a7d8c71b1dcb370c38c858f1dc93ebe2c586f29f5b37042f04fab89a6071c2764fa98a5a3ab27d3c5d70b653e960fa84d903593e8e73982e69f430d9476c8e149f3f36e470a4f738a863dcc7278df28c6718cc2f14ddf9bbe3ad27cec2c30e1e30aa7cdc8c3122204144034f99885215fa7b6c5fd1ed93e5e23f85e50e3e19cc27d4f95898616fc6e14f93858617343174f918992150c27d4f8f85720dd27c6ce6d05cd2f1e5e385849f173b6c7a44c05980a16127c4c5d90631386e2e98e1a9f0f06dc1fac3f51b693e163088ebc9f0712146da4075857601d27c0c1fb0cf13dfe2df85e29efb0a342bf4f7b836e3de616182e29d930e447644f7788f62d6a7bac1b705cd3dce26485430a213dc6214857a9edf05dc7974f6d885212da7b5c4031c853da615882609ecf0a341304f6585623d72559c5c11565137e1c984de9ec7101420885809ec310141f74f5f871610341f746ed8dda1cda7aec1d304c10fd616183f49eb7094417282c313813d661568215042e0ce40314b0d86962c32710ce210bcd302635985bd18113d5e19283129eab0d2c6434f53803e005407c4f518b6a184c3034f4f8892008a7a6c617096d3d2e15882689e9317243054eed899216fc7764f479c161f3a7a2c71b1c0a1f3a7a1c2511c421c6a7a0c393070a13aa79fc1ab034613b279ec6091e4b3c943984afd890a2bf257fc48515fd3cee706860a9e7314f471b4f378dee1c16382856e8c13171429e86089e6b083c1088268961314e42a18b08973314e42a18b989e6714e42a189ac9e63112c2d946a3898a1a8c75d4c778b6a31da797c61709793cb61598268990f16d46434f2b87323672351c6a30a291cae39585e4961b0ab41344b07960e2c32794c5391c6d3c9e33b87330c153c9636f871a9e471ac46d84f2183a613ca6f0c3991bc13c7e0e984ec850301840a241a5834a0a0411f4f1d87b2085a78dce9f1e3326ac3054ef7850a159220ec0ab083938b62e48e2c8e530754394470181a61c0268ac5c51ded341e68a8d069d73029c75c4f078b823c1a780c06d1e011b2e30b86ca8d8700943614c8b86a2322a771c6191dc5335e1448cd698b30cbc62c4e9380ce17c42f9806b1d2530ee2948c3a9d370d3c74d4e3d8c2638f2758c0f51d61191614086449e2f08442bf4f1580ce01a460b4f138bfa12da788c4171e1f0a1404e4f0d836e093a785c6df0bc5377619e8ddc9e13133c29484ec9e0f11ec21e846c9e0b172c2e085c717753c0e5838b0b0a6e2c3a583c53d0a722c1a247c0e3091d3c0605889529dff1364011463b8b7a18ea778c3830f35194e0d286528927038c2498e30895b103c24884ac9927036c64941dd869e07722b0c3530c2e3bc20d0c1a103fd157e2af809b0ac13b162df84c31d8a178a776ceed0bc518ee31d86089dfb05b40568cbe9df7065c0f54ef9844a36c277bc53d09f518de31b85e69deb14f46f94055814e048c0b680548c630674318493584e624d2779c72b0e351a5632c86949de314bc3034eef8b8630ce3668e0888eb11d46194eed8c5e1c5a775c6191b913ba626684ec9dcf16f43044ed7832e3b5a772c69b05c539e626184e28cbb39e42f344e9836e13a21cec39d0cba18fa771c34b056a0df2770c5310c0d1e66161879899f31bcc64a4c47988e0a7a381c5c50a7a1c0a676ccf9024a33b276fc34d03253b7670a8edb86c63b66345873698e31a6c17241dd8a62077463882f09daf09bc3184e1182e23842392c0e101ae058a367c19704ee03b220ec41d0e4a1b3a01bc0370162018a76acdeb07853b4e20a83c29da313542924ecf812a024c2b44ecd870a0fb2247c48f1c613b2e2248ec9872616ca098c1310229160e2488dd68aff15fc2fe85829d8f36fc25b4ec58e321bac2714ec3898a132459d4ec18b7e178275fc5db0b6537b630d8dec8e1b1c341ef4ebd8baa0cb42f54ebb87323ad626284e29d67176c23b4eb18646327a757c5f119ce0a2c2b04b8f8c0a05945c781629d5b13342754c7589da13ac0248c749d4f14dc26485109d4b0e7c1d080228113004404449af80e601c44d74ea1851a15c274ec5d11bf531ce26284e50de731cc3794e9b80da01c429881dd04cd3a460e7825e9d1f073c17c47cd9cce1f326c5c34905e134361248d0c8f9b362c72a87cc9b171f246c5849d0f9a3a36039806f0931362e2318e610132025c1af84af1b153a260c7837c9d0f01840a54e838a5a181a740c1b71d5539fe036806f1c8d39f629185250a4e159a73dc5350c1539e638c8e778d360942712c48901d23892739c4e51cdb19bc34f4e6b80da01bc0b34e67869a01b40378e669a2b091c1218d149aab1c6434d8eaa9a0f)))) (q (q (ReplayFast.packedGroup 6 0x429a797c06f00e608847464dd3855215642bf4bd58552155c2bf417d8a5a16dc0be835303a60ac427984ed04d2169c2d785a117a930d626685d903f60f02600c34d031630ba5e9c4f309da13441d24bcd8b5e168418b45f983e606b20bec52d02fa3ea427584d10bf242da396c1f706b517e6296817d09d6169c2db838718363f447ee8fa909a217e462982a9078a2f4c30b8c35096e12a42b445f9964242d485890111bd612ba0becff90a5a05f430b858521b6374a213c34d031605a21c4c49d097505f67fc8df505720aec5f28bcd180217e486982a90576185c29685b702fa1cb427685af0b420e24007842698030aa415d8df51e5e0e9400d8c009e5f0614007804702c23cbc7184bcd8c2e14b42db907b0c0d109e60f8427179905f625f84bb02fa0582600c617030a12fc60084ba9e5f027421384a71e5d436e296872d1dd13fe67fc872d83b21cb286cc4ab01393fe629683871dd213b42688b2118f642fc24a44d38d363fe20e5c4d3039613b279fcf3f047d435e2a98559047d1b260b4816501aa1b22869c04701f1404672a90b500453c162698d0e96db176c80841e19e0a2db20e6c1e10399353e1a8816902ca03c46a74f3b9e763aaa798c225068935be23d8485151d32162528c849adb090c1b14d6b8aa6147a6abc2430f9d35462eb8f309a9f01bc0114d4d8c8a434a68bc5ff02d1343e29684ec81e703cc0254d0d9ad634346a64d079a0e35b468782491a9d0e1603983849a2317cc86b4d099a1235bc68b82471aad3426684824304923442684cd09048a354286bd0991d7d43561a880f102aa059a7f9c5a31fe5434e4398620a1030554840427984f208ea75fc4471d7d31d613c827f0a3d306e63a8c1aa1a308941a050cf809213aa866c1a30479432e06d811298eb14b42678c7521750e161c28022a193121452150c7893a3bca60dc52d1835031e063810aa18b0a0c11f439187220fb2861c11506311a7634e82e2839b0d440e650c1851615a285fc413078542a68548944a17b172462650bb899e14b461d85230346429285cc3eb18750c6e18d8312a16f2f4c769857ea16b113c0aa90b11fea126a858c495092e0fbc0aa8dea8dbb3de436e8c4ca137161484d857c9cb316f472c8e18a10f421c69941cd839a427c85850b38bb242642d9427b84f6142a858c0f105e542be1c1909ea15b14b411e90a51875356e6c18d5b048635d2855c31901bf037c2d950a99782089454550a78bb63cc2178c4ed0b5e0bc2852c5230aae08da851c4ed0b5e134426982f7214303c4011509f85aa0b5c011509985b2426284ec10d0289426e2058432a1330b6c01150978c2e314c2be8e2f198541ee4e18cc2908f41ec423444b8bb6112c16d85b2a12b38c40b35089a1122e92849cc3708920f0a848c5db1c55423e0878312a11b03d417c508b957a12145485089890a2c0a843cd3d024233f2842c6a90e61035e06b80d90b65411e2de90468303060404e4f479e8e3aaa78fc4cf0a563c7a841cd550e354206227849696db16fc5b64f259e4a3b9a83fc52b0be237b283ec185189d41ee23d8489107541e60c28e87821e0cac743507782ee12fa7d1c1b71f452bce23d848910dd11e623c848708fa2bca558c89908fa2dca423cab108fa211a83ac5bd20e711646ef47f5890a12243fa484f890a12244275053802e414a838c47b09121fe2475c48508f623aa439c5d70a15214e655814488f3214c23c8872a0df243c23e8804a0db0414460506b8b7a170c5134d998a7a3662834c169016e2f92833c6131d7914561f08514a0cb061425f506387060f12830c21b1bca085282fcfd30bc141761978c2ea0b717642855059a0760bc282bc5391b8a386282ac09318c9414e00780f91cd541463988f48a09f14dc27d47058dd61c12826c5c9209714e4824c2971f71411e2e385c913fd3b6676c860aa08b1bb47a44cb98ba232e2821c09509613dbe24e8f6ea0830e64574503f8c320aac1be4faf9f5e139281ec5d70b663bfe26b8efe8cb711ec5b1446b8cb611aa395c5bd0e553e7621e8f9c9f1f18647c746f38de6373a389c1b705861c4a81dc1c503aa008a81cc2c30b921ada81bc339185d3fbe2ed8fee996f112465b4f9d8b863e726e0c5e11b8239a281ac48908f621a2819c39915cd3fee29c8f8a9db7023c33084a297470a5c76d47138b9e1c4c7bc4b9997323fec5d15031858603a4172501f836e407a817c14f02c53a7619d8e9ca05b39447344e4fa04a393c307502b866e17b2814c33d0bd9409e70a8e0d1ef125362e385c912993c9e7939025898a144a7eacfd50935408e1618c73836e31ca360c2971b661b041b14c9999320b92810c2bf042d407e1618cf8a03b2f6c1e4501b8a66181a80cc16302ca405e01f80f88d8318d43604c8b866a322a80ac3311915404e0eb84eea02311242d9500f8a723eda806c0f703c20bda805c70b2013010c0b350079d4a13aa802c5391e91400e19685eca0030a5c2b84fff874213ba7fec295051e023a7fdc53717353fe607482e69fef03a442d4ff5881e0fba7f9c44707813fc629c82971f6d3fbe1958e2a9f8b068c7e24fed899a13ba7f5c52d1dd13fa629a849d1dcd3f9e29684f29fcb0ce40a6470b82c61c2c0b34fe38a7215ba7f0c01300420e927efc03d042d3f760ec84f29fb70a5c3194b019602) (q (ReplayFast.packedGroup 6 0x9241228d528af309fc2bc82be9d2f020400a8f609d2b0d2418f4e4980860e1271fc55f0ace10442914e05802e0272210c4211a9d37761388e968a13133c27844918a5609a2053c0c1014d0fb6207849107d9140e28185090b65029e13f8e9480af029c09680568ac7135428d850a81bf0a2420a856281bb037406f4d4f81560162318c0690c61352e145835e9a6b31048784cf186a601f40b44b01909a2c025f9c52f056245ea4d8cd4b19e2049c69a47fb9b6a28623eec7fb12491f2e84c8c5e8f7702b45f947578eae099a3dbc553220d02ee05d90e08f2318446ee477787ae13aa2f6c1fb0435005e2f6801706a203d473545ed80e601bc3dd80e50f7239242f6877708f61eda3bbc7770f2217b23ddc7cb0fba1eea3e4c47b0f911f760c280168f9701b403781608f5f0a5c89647a79b6a38146d84017802e1e96036806f1a9e05823c8c79121ee1eda3c6c4890e911dfe036807113611d5e00780190fb9005e3dc81770bda026404b80730036005c0378e8d1caa126c24e81150b4616c4797818b06b61d5c18e81fb07911d5e3bf87af0f4a1e343ab87cb020a38fa3bfc77f1f421e9a6a7c06d0036005c00780191a9e03e23eec2b103c517b68c685ed0fb93cbe2f980991e5d17b600d902901320f24135918d0c2a174c2f6902b8bfe3f322f6ce030bda17fc8c78e6aa0533a7481485d1205540a62e89029230d463e036806f027a05928c3d18d012201b400b800f00de064c8c3518d8132006c3e38cbb19720f228c5c2b10af926be29589ae9da301cc0388ed0a313089489647358e6a14828c3c0f902c132661628c989b9b14b46e65185812e0d6a73ec099012e01cc0388e7ca30713e487850d78042007c16e415183f60ac42978215042e0cac01b826904be17fc2c2857d0176054486b5181839e423263bc52f18ed3eb67d68eb4a2ff17cc533517d80e201cc499517b869e073c1304ed99db20d928bcc5fb097d45de05c8de4a2eb17ec3008584993702ac0548c9aa2e73a8c28546cd8b861b347bc515b8b1e0b8a763d15b03123b1a858c28b216145c60c584baa2df1c7c8b6c6731a292fbe5f784e29d8f17ec763809ca2d70e8c6664cc987a20f4c664516987a233328b3c19701db09bc07643f987f210728b2c3d71999458e2618f92a06f063c81b51618b6e0e8a8afc5c3214d2f1e3588e9e811717ec300857b178e022a8aec3a317b13b1e2548ec6a2b717ec8accdbf097d455e244887890fb122443e4fe583063f928aac60302d1454e15481f70435446e2fd860122353cb6796857aa2a31224435442d885a16120c6c5fb0856063425f514f8bb20c721a3c2c5044a0d1a816d02d19014536295914b89aa147a6e3c4c90a6e371a8a4cdb106c63d9e10f8f66a28f0a3487251458e3e178a8a1c1b71dc945060e9913f8a6213b27fccff900453cb620b8f2ca27b085410b8061067d44ee2f9860688d7171c235860ca2733aec2428fac9ad713546b54bb586422ed289bc55317f544d6038828521612dae3018162873b2dac23e888e863700ec09980d3040a083c089831b05da03e21bfc02b06fe0e74899c0a100b144c6142823ea25f101c1e3512d845a36c2895c1fb0429198e35486ad06021644236464d8cc6193269cc34905de0df2676c28b0ac9042e676812d024634e2066c0cd021544a61a68164a0db06a411b4fc3818210d2778c3d71de110162028fc286170c3c18581ec844706641218222921f2014836890ea24f14c427550038baa400a892c3530a563d42891c613097d036e06d8114a24310341c583c8a23f14b462d50fb8a5243ea181c04f00a20c0a742c03704250a8629782a0818f3a143138443018d31c60748c709f5f043c0a54ee59dca161c7d74ee59dca178a623c0a9188e016270fc4251c3d44760c1834d206d446e21491198d962f1c2bd82bb0115445e2fe84eca22b0e0c1d5511387b6086a1c9c5ad092e126c1c98ff49c2f385c30651118b62169423b47fb89121fea837d07120dd443e25181531cde1b82886c53d1b79442e0fd91098bb2441e26a850a9ec73d8c2aa851ca20b19cc39950ff869243fa881c34903ae43fa880c3eb0929373615c86191fd616142be84ed09e6102c26785691d9e0a2410a8217067200f46e64e519dea394464a4e1d864e060c0f6431f863e387287fc31f17694396262866f0cee43942724f378a7236f2288cf370a2137fe02483848dbb172436e4b838b9237fc70a441f815e107a11dc3d1170506ae11d82370356147287ec51b1ded43ee267851ea1e743cc35e50f98152016287bc5c11c4d43d60f484fca1e71ac4878c2c5068543be0a78e9ea1db0dbc10d50eb8672052a874c11f06c933ce090811f19e52fa6162862e8c3f00a430f8be8998f331c02c50e785920bfa872d025035e087c13050e38a5e186415a857c9ad7149c6b5508d86a2423282ec34920b940361a8900c9c2314c479041cb8a62072a098c0d302611b1e0b58e1088eb019c36342b3814e11d2152c2b3054a0272870c03900c532261a78c88a1bf07e428550dd89d63eac75250db808e0e9285bc2d705e542c605f8e94a14f30842f14f2d84fe3ada64ccc9906c93016602857a85e301f4796417d8b6e14b40be835103ae0bc4276832f066a169c2d78c53201a3f34851507b80de01cc24d4317862e080c18e4ff9a132) (ReplayFast.packedGroup 6 0x43e2901c29323f5480616185c91e921cbc39890450d361aa41b68300a3ff075c7844d6d9ada36c28fec35304c147ee2df85371b8947e62989148a3ef0d4c2988f50a3eb075c10951f38a6e15ba804c047201141b65db8da08a771474291828520d9038e071870a883714ec20d856e920f11ec4835035834a0982246c5fb096d103e2fd860306f90e46246840f0721107e2e0841e9ff314bc3654b6d96da3fe25b0cb61206947c62fe84bea3df17cc2d991eb889e47aa8f6c185232547ae2268022a397133c8e591a4a3d3178c38c86f71b8a090c28942238b7e14dc7bf8dc71f2a371438f82230c6a02bc2b74dc78b7e371a8f3c52b09ba08cc28f4e8f869e3a3a8f2c5ad1ebe12528f1cb99173947866f188729e2301c478846e780ce1b9a8efcae307322cea6ddcdb51b763d22606cec1181a3f3a85fd0bf1bc5477624288eca3b703bc0b051d98a4e15f28ebc3e923ad27fe4ff881f08f620524ffc47d091227fa8ebc4a7093147560608436978317f48324bb7976e2f020efc53103be072c7524c9f8642327a600c32f18011bb63768ef4a3a716942d7850aa3a306bc75545f9846613742fc51cf846606b271cce3906c91abe3578e9ea39b01847d750f3a1e60d92692c5c30592388a674cce9024e349249dc36512761c6a0efc1df09d539de73b86bca39715745fd41df984a077c27950078396401a3e5c09721321f2a73ac1c303a2008a3e5c5db1cea1f2a8e4c1770711471e22384769a6f36e46f94d299a5233cc69b51c58b5e0b6c8034c09981243c2610cc211c31470e29a91c1851a15f24d5ce9f135638528dfc209063944c66d781ff051243ea500c26d0da906a62d785a50b5616c40d481a52262142a20fc5c30b7a28021fec3fd083d3d8e2938f629fe700747f942f1869a0bc27b2c5ad1ec946062cc91bea2e3186c8b84e2b8be238aa06fc50701bd15e60608578a2670cd48c051258be24492150c2b5054100960129132a1fb104487e41e18bbe07828bfc5f122fd2dee2948b7aa26f149c89b50b58be210546768cc2a1470d4485150ab85b642aa852c52721493e5e2e08f969fe7004485a4f65889a3fca380c0110e013afe2f98ebe83c316f40f04479909611e2787c5311ec905c628e8523082a3c3a066c171019902ee09f80baa37f16842d785a707890e9e1c183a6885b1aa417f42bd8c320af4296842ca37b31e41a04e838b6e3a0a327c33d0c9d1c9e39383dea3770d4c63b4e45869a39128dcc1fd035946de30985eaa36b0b24703408d8c360d340468c389b8b37142f1502f81ca40ba8d9c6c904d1040e19e85ee81ff040c07f83e29dc316dc77051b18a5e37b28d7d0e70d7236c27aec53106960ab47ae49b1869618644d84cf9836e33e25dbd1af176e150c5de51af8a7214f45d94bc197762f0c29b8bc0a35b19ec72b8076a35705bc39550d9a1b20fa404e51a989aa136411f41098a5e074c7f58f0902123d92882c48910e934568828d148e0b14e43828eb4a34b148c28e82850acd312e30d8c4a90971214244847b10953cb6796858498f301a463c518b817a064a8adc53d1dea441427e503f850e07fa71cce0f05fd314607a8c508a1314a42844d5585921c3a688c6350d3d31f60db86eb0d36456c27249638982161c73d851e8aeb355470c45158b1e1452182c2ab0c323562061c0c30bf64694717834d05160d7c1928bf681870a2c1af91a50516462c717834d02d2035471c806f082e123c4b184af0c3615d430385d9018616cc1828bf7856e0df24b1c28b231638bc1a6816901aa38c48d28e3900de105c63e896317ee3afc1868305077a344401c8045043131f61458619207e31f430383050ad2030c75f4575882e258c13e90c081873bfc5fb80390aea15dc06151a782da05fa8d2c28b12a601bc8c5d12906b53ace308918a9ba33acc0888dd08753011c7a983a8a34703dc0788efea34314e48124e45864e391201fc165007e058a8cfc0450082059a848c1f3212146761128fce9e9f03647a75191865607dc1aa908e9eab12a420384b89cbf144c72f83409c5714ac7aa43c597b60f1213ec61718f9016e2eb81fb1c56423c08785b10b5616742d7847704ba104c1de809d216609f402d91910425466e2978b8ea3330cd484650dd984a13ba7a5c52f03a23d2a63ec5f118f93f7686e8fab184a3a947ee4e0d9ef238347a451978c3214bc15a858492ef155c4bb4fff869e427c17b4c3f899a3ffa18fc34921fe011418f432385a60c8c61f5195843e0d028c9c35302c54646022803b0291354e16983232121319e1a78c669a330d3c0e78bb49a2708946b94b6189122d82685cd531a32342c1218d12a31f17f4302837496c311f45b05035a06a21fa61cc61b069a30e24d8c2b506e918c613986308217042c4d8518d869e0b5c0788c66a30f14c427851078a6a43ea5e3cb39220e461c23d8e190e2e36e470a849d1642168c24b814f1672461c8838a4f08f638645e387189fab02b472144658602119470a46899b621a2474f4e599faa125a241c2c9020a120c72c4c3d9d3e053c61e872aa30f175c5894f7d9c321c8c71b868b0a6a3df41b14ea18a56453413085351d41441e2ec89ea9b6f0b0c63887191b6d43de00880f10e1540a62d785a10629377629881d31dd135c60568ddc9ab30d341bc4d539aa635c41238d589aa7))) (q (q (ReplayFast.packedGroup 6 0xa1c9204eeb8a5a16dc775528f8e2e1a944fb8867163e46d452d5287a51607540e292868ec73d7c3b1528d8316313a945c35117ae0be407b909ea513428417b528786a2428484f82f2a4670ecc850511385723e3c1af81f92226374a3b1c4950b4648ca182c093012a061c1af83048ec31d8c3b08e42a50b28b477c8a9ea0ef10a483b52838a5a075c940d0a31a1e16bc806527f869e14bc5f981cf056236bc1348217042a0cd401b527d8b82170c4fd527b968a27bc93cc8fd206e294a4b2c991115a40dc4b2492d925a2eaa93bc1d7233149d64c888ad1df22592939c8df15823be451a52718b7a182a937d03714ad41a6197808c978318140c29069178149b620c8c42a4d72e745068923206e29ba934c6990d4a37da92fc5df24bd499e6da87230d1636ec2018d7706c605bc7ea4e258b860b0c7124baf92622ebc50c903714f546861af8785812607e4830478393a620643c28783142a1cac61091a11c6d24b650b892d14ee40de11287a68ab30d641a4905d206e0d7c04d85590da549963188a74a4c7177c155526181d23d6a92fc48515f122e62ba88b8a4bb03140b4525b808201140b45259899a0e0c1e04307843a0c1c10b4dc98c36372292bd1eb092949560eb8bb4a4a70ab463552518a6237b2927cf5f17e949360ec81c7004549267748fab03b2008a869c3550625036606c90d2a00f14c48034c058c2e4924602524b86a2314a924c417096d42fe030832b0439427600f8ff31641112e2db85f1099e112a589c47b162515562aa8ecc9dc703bc84e44f385de436c27949b19dc6005c8719197216226c284bc4d1217d355e02f8726967b0ac42978353212d15d670c87230d161c6435885751aae0d8a289cb3b11f62cf42a184c90a260894528515188f64542436c48908f621b2923c01118c949160c1837ca48700fc6329128a48318648c7857c835706ac290523f86320c261698309022a034c1794aef88f62bba83bc61720ee0d92405c489090a202a7efc0491fbd48f60fd85d92479203e23d8489101d3fe61588ff8a20b11ec882523d85a60c8418a825d1386418234bc697053d48e61db809c80b70cac02d52378a6a38da919c5ad0a151dae3b58eaaa4170c9c04651c7864a02321f3c4a7092a31541f383e91ec1466e77f91eea3072b046408ac6a1870b4c74a8f6901a60c627d3d0ab21853da681d90fe9cb73d3c7d34bf7889240f20c8c19117ed38b619c808c9a5f0ce456e4c018a6a36f257dce0913212be61558ae88da70ae4369857e9523154c62d4811894a471a23ac61709750cc60f2853510e50aae56f847506621f344088a91148244742e1818b0c322be423c9171097e1274254842f0c1a0c14155872f12a615f435890ef23352be69058e2c95eb0f845fa4a919492447442a82c9180226146db80e915ea2bdc1728c850d32053c8c1481188ea0cc44dc89e5223a16f44088c01129123b61f5851c88eb277c1ac833115d629049198af9152211d45808aed1a5e2604476872f18922bea476c69b0d623dec7558db111da06bc10f852f06a63da2697c47501ea34ba57dc2c90b861a9c38c872f21ce0c047bf860b03ca03ec9178afa9a5f0cd46974475859236d47168dbb1842396c23a8719080605bc24180fd0d62443c1a152338662277c5758a8d0c2e48cc0c290c7097511d61648db51c5a36ec6108e5b0e321c8c20186b10d1636c41a1836304da11d2919d23309122122919c6171c5a472461051a182de100c2a5817b1db5389e2448e26902348cc71388109f0f08947934475815a11d2747c2252341356630d818b1ab13a261978e8e86630cc45744add8c363a22198ca4106622b844ef8add15d60b247c385bd08b6388c4be4f878b7a386439587190e2e127435886a51d3e36c40a784970876355426184c512fa3e1c35c8fd89a6312948b8433186622ba2697c45b1a5d18c616485bd1b7636d46bb87190e2e1c8c716816f0d621a9434584031b620bfc1b180ad0c610cc61a88add247a34c491b92391602060c07a833102d203140a64d31a47a0d6424483a3109203d422d84591a6148f691e8aeb24622b7a91eca4115ce2bac70c8f291e721c6438b87230d621a9434585bd151a277c91dcdb106c6439c14b86b8a28f14e48a35239a46e44cc5805237811a45c419884a508f148d63978c80a0830cbc8998e8f039e0ab482080f7043a17f41788062a4671224408408d8316399c0469170a463482c779522f8a6a47822adc55b0aba0272206c55b081a2fea812c225204948b65c091b4855f0a8c157522b86f61492914c48f18a9489e71891288293046c0a44c23852e37124c1cf95130519fe6118c1f0cfe0272042c2b7010948960d78c948eb71d6c2bf4e0b9c163dea911c1af1cd148861128e5ea43f11546aa521d9f0a22d290dcf851371486610f851ea0830cbc1a482ad039e410290bc1af233148561628ddf08be388a8a3c635228e15c2909cf8513bd3ace2978eb2a0833a3c10e813b06f902d663a80b5057d2c168208b04a20347ac8808022a423071481d84db23dd441e10f9106a41f14ac30350a181ee42827b8c6171ee1416e0fe905aa41b034c08a40dd81ba0452700c4c9209d0dde30d8e00831f0cc41a4861b031e0dda635c61b069a31aa713c0e91c4d482e24e9170a41314ac28f52078a6e4002902ce710c7a) (ReplayFast.packedGroup 6 0x63e0a4818f05ea0d642ef830908520d9e23c8d9e8613107c30b83090bc21c6439186b10d164a3c71b853507aa1cac2bf849d051a12f40bb836713990f567be825c8613441486384b685eb13d423183b90bbe0aac1d1848505ea27dc2de8783227227c217ac3590b86178438c86b105ea3cac5568a5085eb0d647958bae84bb4a1446c418f8bbe063c5b081b186b2367a0c7c3591b3e177c1dc8b00829b02440c987a482930524758818e8293063c0a481b1029a097417a85e10e321bac358892d06a203d48cc8185035e058c734814f14423a7c54142f59e42053423d84591bbe2dba12ecb5f24d506c65bb818f8292063c2ec82d303f60c8418a831903620d24184825d0fae0f5212ece670a6506c60c782d30bb20c840fd8315063224441dc825c831f052427a906b031e4a642f087190d6206c43e6853305e906c683592990bc21c6437b87e30e461a2c38b8db9125a122c510878913b2207445f89fd138a289c9508dc10d4638a40d8836318420e6c1cb82d1093e05bc14a828f07c5122e2f087170d4a122c3138a830c622b3a313c5e10e461a2c38b8ddf0d460e6c1cb82c905960b3451d879d0c4e36ec6bb83630a9246ac6b846a3898a377c272c4550c5d122e44d8b75236a2a220c7c14920d6178c38c86b10bbe122c496818f088e0ee457c913914422efc61e8a828917122422c88931bbe221a17ac923173a283477c8a6e831f2e1c5028a69206e246a0a4c18f1d62063c16985d9064207ec18a8319029216e435182f5069243fc18f83090e02122c794858d0fa20f52245d0ff035e0b4c2ec832103f60c5418c8349061216f41ea84e509161d3c816874689cb1ecc81687b087ab176419081fb077a430a17ac6a305a6176419081fb062a0c642dc862904ba037406d81150b5a130406982f5109606bc70c8f290e561c6424e86eb092e13945be425d85a6176419081fb062a18a44e1825d06b60f5404b847e8d470b4c2ec832103f60c5418c85b9247a0d2487f831f06121c04596858d8be63954223903c88ff0b4c2ec832103f60c642dc8111196e40ea1eac32105ea4384109418f829213d42ef8af907aa11fc0c78349066a03d47eb418f831e107c2428f291816107c645418f883e16341a484850bc21c64375818f172a2e7c338d2232331163620f8485175e2b4c89c8a2288ff0f540a484f50d46177c57c882120d2107c23f85e10e461a2c794867108fe3ca420f85e10e461a2c38c85970d621bac74783991bc2138c0d7901b0b1a1184072835105ee16c461e8814904311fc8348820902b28e47e388ce88ff11fc2458875104a20543fc886b10de0b241128539098a397a351c3d50292177c57c8fcb083e178438c86eb0d4621ec5058ebb141121ee7948b5d14da120c43d46a3883e178438c86eb172a3aec5cf43d58292177c57c84f512260f5450384850d4616f46978f291817302c50a4d2f8b7a322e7478c0ba42e3782351ca07175e2b4c3518a22940f0d240c7cd2f1816063a1eac9130292177c57c84f5090a0f5419789b68d4727244618225140e2bd435149b798d6302c61c43d588c6208470c87190e461bac34583d50f063aec338c9b711790f564108e190e461a2c38f86710e321ac47478c8b0732406c642814f1d3e0f549518a38a0372adc3188a669d1f386438b8db90b7a460c794926490432ebc5698a2310420e649504ad38b86178438c872319161a2c49f8fc715a5322e3758eba9227244c5bbc351191603d48cc82d71cd60ef481d491392260cbc3e683bd250d244e1a881490bbe2c0457c85b90c3a406c4894aad8c6249ca501cfcd250d27fe0ea804705f1244e4898a030b86178438c86eb13fe3aec5bb49ff8f4e29aa0a4c14907723ac44ebc2d30bb20c840fd8315063224461a88308921712fc5b0414982920cbc3e683b3250d0526485806101ea0cd464582d707720522485c5df0772242c4ff8911117a3ca44614911883e177c4ff85e10e461a2c48889b79f8e275a488c41f0bbe27fc2f087190dee24444ee89b71d1e274a488c41f0bc21c8c3458fc69217107c55690710bc21c5c35289111e52242c46784831001244646a8807236a2442556c41f20962bcc2f087230d163f1c51c8843155a120c569504b883e412c2f087170db240dc6258a61106a0414783504b8bbe211c8259104a03717cc80d491392262ddc1128a62a5470d8c2b68dbaa5433ad4337871f0912179a78ec1f51e3a06b2894c18b084e035489440e38bee16cc06b80e29e3b09e478e529f8586381a442c885200a222a719c6a51c0d312e29c8dba9757118421e8b1697532eac5d48bb10fcf150c6dd47e38fce303c3f1453386a20cbc0c58c6b250e0ab415b801f002a14cc6328c4b1c66059264ec5af05aa0b5c752901284b3096464e529d88c210f458d4c89865e0d242dc81cf055a32240d48260a537076461f529988f612244384b6988f62da24ccc47b133144f61a582ad1a5d3c8623d8b64829b17042e189fc82970534069814a988f09bc6234f0f856214bc6ee81d31e423c3c89e8daf232e0f7410b52979d563de44e0513da27a36bc1304f4b86a601fc7a5529587be0ecc1d55035a06a085a93ec5bf24f94a4e00b9292980b10a46028f70a527075c85152918912205a448c4891121490677c8a72850f122443b41a18572087410d81a10512)) (q (ReplayFast.packedGroup 6 0x2cea0dec7b302921ecc2e18fad227213146da871f06a60bf4158852f037a4394575854323bd0bf617e8b4b18962d1a17ecdb50e3e19cc2e187e7209e2d520eecdb50e2e170c0ee41bd837a17820eec2c30d4506f638f81cf069e0ac45f9852f1b5e439410a82170a6a0f6c78b41998762427a097d0e9217903fe3f188a6815f03fc05789f081ff02bc58c80af0f660524430927d0bc21c5c35291b514a902be05780ff03321ecc0a481bd03ba05f409741dd837a1ecc0a4927d0bc21c7c33987190dee066407f853124fe0bf41b489fd03ba27ea1b4c9ef09923e5c2e58543144d0bf64f089e303bb47ec7e7828d043e45ea0dec7b3029249f42f087190dd6066407f92631d7627b20ccc0af1b6a1c7c31a81bd0f6605240cc81dd0e922c6a0eecdb50e2e1b6438f867324f210f42e182fc83331ecc0cc81d7029206f46da871f0ce61c642cb85c301fe14c40ee84ed0b5e13442798c668613075c17a41dd869e075c17c81dd01ca0e5494e884d17550bd674d85310a8e13b20dec0ff02fa06666da87170db2170c07f926322720bd47838b1481ff06f405787b30292066407f812fa4fa178438f863513e622dc90389ee81ff1ecc0de80af029206641e5889b24fa178438f86350ce61c64184843d0efa27cc76189ed13de480c6e391f30e1e3eb41cb839b09f6067c20e845f10261c8c34587210cca0da407f812e861349f42f0871f0ce61a544fc41bd83321ecc0a481bd13d610a418441bda4fa0b7c12081cf05622fcc6d78d5f1ad2361c0cb826f03d619ec32c81bd03760e6c7d64199815e36d438c871f0c6a15143d9814903321ac43a0889b10da1d2658b920711e91d066da871f0ce6170c58a8695898a2c6c8278b1683331ecc34a852d03ae066468783a10b5a063c85146958a8a2c542e18db50e2e292c16486a28a8b02bc3d98149108a151421e8db50e32165c34a81d70e820b0464e8eed0e911d061a8843d05ee403407280f108c20e543a090dc8d2b217c16f8db50e32170c2648eed1aaa0b34165882b1b6a1c7c31a87190dee170c6e08fad181e0e5c1cd800d1062481c3f8400d848206ec39f800c8a8b36d438c85c30d2a1d243d4854511051ea621e84c51aaa20b234ac43d0b8636d438c84c91aaa208a2a2c52d03ae327414e42239c3e16120ccc52d1ba902be7e485df0bc21c643758223015e272c75d89d30332273c7e485e10e3e19cc4ea85cb02fa2762057c5df015e06660a487b0815f3f242f0871904461c7c31a86730dd615145478aab1d762aa40cc82df03ae1a540578aae8d2b075c3d4852d2501151e2d7829c8a8b3f242f087170db21c7c3398845108210f417ec4c91dda13fc17e8f068447088c4e6429da01a428a111c7d11f92178438f86730fae088c5558e01155d088e3d987d71f92088c54e81d709c20b7c7e485e10e3e18d43398aa1015f02bc6af4223953a178438c84c90a8a2a84111843d1aaa28d2111c5e10e2e1a948da8222833320ec712896e815f13242a38dc70a6e47ec8f9819923d202bc14e86950379211608287f38232350a2a2c4c9108a20fc21e85448faf21ec7fc87d70fe6075c2968d0f0b4e20262dc924a8fe721ec21483cb152a2a7441c81051f92178438f867309f62a6c7e48fad1b8200d42f087210cca04646a0841d08be04ba3ebcfc90bc21c5c2ef833f0fae13243f9852d1f5621d44888f9d10111fce2ef833f0fe6244446d8aa9228625ba3f9c809107e450c3f94911820a046469d489b9d3646340ef487b95762a9c7e485e10e3e19cc26484ff0232350c17e843d1dd921d646d8a2f047a344a40ac815125515166aa822289f713242a284fa8a8f13242a390f490db243477c8a5e8faf25d442087d7155521362648dc70a6e47ec10f84fd051a097c0f28e8480630284018484b899a425a0d4c59d0351119626c905a817f02fc5c5401f803e3fca07fc04f01fd033e2e38464818f033c0634663809a331a084c353021108ee2e78662806300c411d483782e6443a412c35121ed0e76436839c9043477449245cb8b9638020e6c1cd251520566b68a748fc73be44af47d7858638ca3e8c1490f67177c3d8c33f1b291e964d489511896269a3c2c9931296312c4cb474f8912121441b42ab88f612244124149829244cc155423f84d2099c151823e855705240e7834f0b720aac644832f1d1237c415685fd03523a440af837c85570aac1dc874e8f0702dc04e474f8556052468c85df06b21d3c7fc8b611b3d1d3e0a48d19083e178c38b8db91b3e107c94c910519022bca3a3c3b31ffd1c0660f8162855705246ee8d190bbe0aac24281b08ab33bdc2854149829249dc0a481d71dd2181492a84cd2026156462c8e350f9a011c85745598292075c774860524aa0d642ef84cd202615641b38ee90c0a0e0c6fa90db074a010c84a924f06b221346cf45598292075c774860524aa0ee420f85e3251e156403780730f72431c24c4559899a404c1cf81d71dd2181464e82f71e3a4282299c4791b29063e83d87b8829305240c785d905a607ec19083190a663a5415c905d0bda04c41dc813a8a67063c0a48eb105a6176419081fb062a0d6c4e18dd322a60f6c3c2418f8292063c299833506923e3c88985588a67063c19a848b86b236320c7c149031e0d2419783d59f1e0ae488991a085eb27b458a810510b9) (ReplayFast.packedGroup 6 0x20542e185e30e321ac438b86a50586388c36680330606450c0d98769119e3a7c6d890e70c660c04363826d04561ae434384c3018e2fa2279c5c30bc61c8c34587190d621b341618e23006636c45008362859702bc00682670b86178c38c869b059647b4358814f1d3e2952165c0e501ea2bea133c0af166509760578a9e829b01c40368266828b061407a835102d2058c06281451c962fd42528e97188502be12e80af0c2e053400685c3030a12ec24e84a50bc61c5c6dc8e15165909762e1825d0bc61c8c34587171b721c64358814d015e003408e84f3165a3d2470a900506c624ec2a585490f7e1f0416544f3990a43bc52b900514b50b2e05682ca859b14bc038806d0eae099212ec0af029a493c54b41dd893a49b42b740af815e170c2f187190d6223e407fcef9149d02be0069133015e170c2f187190d36262c22d8e08815f097400680ff24ee02ba07fc25d1b6a1c6435884f301fe1b340d78b210c4e3c140ee817c84bb0034899898b06a613cc12e86cd035e14c42a3425d8bbe15141a98f0e829b0974006814d09f62c4c16644fb830a03d41a8816909f6058a229c47b16cd0b360a68351059a00340c280f502c632ac0b4825d018a0cd40a142cd88a60b340a64453829a003412e80af815e114a27dc0c510a509760069133029b09740a6847b130d09762e185e30e321a6c704845b029b00340a684fb04ba1e14184d07d02f9097627d800d029a170c12e85e30e321a6c70480e5061205f432e866518962414338c5c31fb5199693789008cbb170c2f187190d36382436681af05861c8c34586b10a620d4c8a48ddd08ae3bb452945479bba2cd459885471ece303227dc4fb0c4f2cd46258b388a8f2cc48fd8b3489f713ec4c5454583a614b47a58bd289f7053436681af1e0a05f459081dd803e343c7f385ad20f63a920a6c00d03ba053427d847b133513ee2e19072829b170c2f187190d3605347048f7701ca0c242428aee83bb07744c681dd09e6003427d907d0f0913ee2e1913912f9077627985c30bc61c6434d8e0901ca077400685c30bc61c6435884fb23da43bc52844fb94a240dc47d44f3965e07744c54107820e0c02229ca6b206e247a1b4c091012e0afa12ec00d08a649dc54c800d09e6170c6b785e10e320da427d86b104b913ee35891ed029e3a7c51643698b860da42f044f38b860c242f1836981ca0da2229c00d1532114c18485c31ade178438c86eb15363aec546445381ca03d42e185e306d31c6434d8e0912d90c260c282811956058c0b085ff097e37e4008811a859b49dc00640af8b86178438c86eb0ce10036057800d059a122440d42cd801a0da42e188430bc61c8c34587171b721d2c3a688971e923854201836322be02b413882cb82de3992006c00d06d2204a006c369001a170c05785e30e321c5c3588db905960b3477c8822859b1fd44038f490a860ee43ff42cb815e00342ef906f0b86178c38c86b11df20aaa0dec48510a105362e185e30e321a6c0de8e08801b170c057814d0bc61c5c6dc8369001a0c2444d848510a2320442a400d815e497c27983690b86178c38b8db9015e05347fc800d110a221a006c5c30bc61c6437b82df098a303c6ef8dc3006a0e5c229870f059a0b2c00644f390b60da624480ae8613226c0be41bd88ba377a0a6c5df067e122a057c14d13e202bc3d98149029a417c38b8db913e627bc77a89f6815f06f43d983510c2e02bc6718e82815f053405787b3037a0c240a483690df21b7c76089ee86d322dc4f689bb13d2089457a8bfc861316e42b0835919850a76074865c837b27ac0a6c29d029206f40a685c30bc21c5c6dc8b4d168a3bd45a8429d8b8606f42f087190d36264470480af1fee493c593414d86120a74296814c853b02bc0de85c30bc21c64358829d061205241b484fb09e629d474f814f190a2df2279c14909e513ee5c984f38b861784391868b0e321ac437588ff168a29546b68c9486d30c240a481bd15921eb494185c30bc21c643758ac1098639e490f8a3886130a742e181bd0bc21c8c34587190d621a6c4c882c305c60c241b48d6d07c340c44174369a0622002184c9912062210a14ec29d06a614bc2e181bd0bc21c8c34587190d621ecc0e7914914a90a7654f81bd837a170c05785e10e321c7c35886f70c6a0da43d9814906120a7462584f309f62fd464283e1029e3a9c74f8a8089f724749038b8489e74904493429d837a0a741b487b302920c2427987e70c6229fa279ca89206e250a20ec36d21790da62e1829d0bc21c6435881bd0f660524184841d06d21c7c33985c31c0110764718ef914750da67948acc85fb157c6cb429d837a14b43d9814d83ae343c2d385af1012053414e41bd837a0bf42e1841d0bc21c643588369029213cc5d48ef9189629ea1b4c5c30bc21c6434d87a506d240c46258886883b06f417e85c3098a10746da8fad0e321c7c37b86730c6a303c27d814908aa35542a285471896481c54045478b86189c5444545919a413c46844fb9b6a1c642e18fad03ba13144b28c4b08aa35544b4441d898a0bf42e185e11f5a1c6422a8d5514763ca451f42fd8f66052420e82fc89e724a43f38930883b06f43d981490b86178438c87230dd61ac43458ebb24c6097483b927b0fce2ce21b4c9a92062222a0dec7b3029206f417ecb430fce))))) (q (q (q (ReplayFast.packedGroup 6 0xbe237fc2af042d1bee44a88990a72227234ac8951132222444e87050732222232ec431066a0cdc00d83590d291936326865d19d513766f7912f0af506ae63d81ab0042061a217cde5041a10bc2c2422189ba0882363cc75057d1b0e2af800d06b241b2255c00d012e026425546c194f2089449746959602367a110c37b044201c42904437886e2962332cbdb1bd64072239c473097117760b68e648aa70f6c25f4517912a20cc444889d1f0e2012255c565095513ee8198b3e895701c41ac87e90ede1e843f68c970fd510de4fa89031df22d3a08dd1e31732046c5cf44318036122a216c07307164a1a1f2c093012a159a110c55f06f6146428b80970441061e26d818687ab09fc15f43b1801a2cda11ec51b04790ebe2e4860b085a1cc21bacd1d0d8633f20d0c52703420d262a98f70866700345db8bbb1e922872197c39916810c7e360929885f3172c57c42f3886a026c11b874083570f0c7698c7b013606aa0d0cd6b09aa44dc2a98d4c830f149c852851c823714f45cb401b80360014197818318a103d611b872080370cbc0468349000a0cbc08d8e950f9a006c15c8c2f1f1e061c27983d50dfe06841ed857e80370014197834902360bcc2d28dfb01ea3a543e681d5213e16c40e2801b05f213cc27d83b3207e1c445b0808504360f6c1c58627092a2de217cc32f0236006c1a482f30b4a37ec5b08d8880370d24197811b05e603d474a87cd03aa006a08dc11b05f20ca45b0869485f303c4002811b002e0ec47b442ed9cfa2db212ccbb71d5d088626d85211bd6159a0a3c4891101046e11080f50f9a0714850811b028e0bb40ea832f0b722c842f991eb1cb205640f6833309f617747648494844303d43e681c521420ec4002411b81ea1f3408d872883ff0a1c7ca9156839b0fa42554199977232545d841478f9a03d43948005056e0a9c1d7809c82370ecc00240f5865e362c2d28dfb01ea044e5b08d9481eb0cbc87f8349000a0be46c587cd01ee0662020cfd30bc5006e0cc8005803616ac2fa800506920cbc6f882f3041a04ec69c401b865e001408d83490b72006c87f831f05a6176c1028d530632018c088809117b6416200dc0050692006c0c180f52266497200dc7cd250e00540028349028e018c04982b706be07b2002c32f011a0104758801b0652001200dc32f00823a5408980f10236176c18f81cd0032006c3ab8ed4839b010419782d30236176c2dc81131d2a4a1c82e84491d96056424d8b20822701048818041063e044c0488099086e0f9456f411380820b4c08d85db065e16e45ed928680830cbc046811b065e01042d590151c260012020d0410f9a0cbc02081cd00420d2408d81ff0306044c1de825903ae38d462c82132222056489884131ebe088212cc11b065e01043e683490306044c0c382a71c6a0274209911083ff1f341978041039a046c0ff81ed00420ef481f91f483ff1f341978041039a0cbc08d83bd054e075c0ff40418f9a0cbc1a48259008218641ba86c706f90f9637d85ca80830964197834907ca060c07a908d03da0df468b804120aa0d7a1f2c32f0236384c580843084b30ae412c832f202a046c7098b011b2909663e6866505da1694197834903aa37ec1f2818304b205a2332c2b9065e2f5c2d283490f9a42346fd83e595f22c0433283e50e951d5e169905d03f643b418a41ff9b16086416a81fe87cb27fc857411387ca42dc089459f9ab2167c6a58cae800b2c040024409881210d23a6c2f7249e333a326cd290252048c69345478be21354326443188620e8c2a346d38a4e1612326cd5117ee008a2e5c74b0b960f441e68d028b9734041e98da28a8f1d2c57c4147a2ee1b4a08dc547065e172c1a48e9505f20bcc10682d70c9a0df468b811b028e00da326c18322ed151e19785cb01ea03dc09d8063012a0adc0f6864d0a8e0f1a326c5cb0e12018a2e5c5cb0e990706017824900ee19340e0474d8e9a11e434a474d81ea3f923a5cda51b520f3c682465d99e633ba2a3c1fb0cb910162a384048e9314ac5864741886a102c5f0809924551c8671f851e8df30a1411b45218a3e1484039837a86670d24199861506f91b4e09d82f88d8f1b1c6a5857e8d8f42c427986d28d2b0cbc6ca468784a63f12332c40723a919761a482d30bb20c5416985d9247d151e78185468c93102425d41918c360642076c197235a03b2313cdab1b0e15b46d445cb866619222a3cb091621151604f84bc89f712bc279c09b06bd0bf65db82fc880b2c1c58743098bb6043c40842cb8be63b8212ecbe50102410c25c422b88f62aa20a2cc1f007d02be2df85bd1735003600680af13e10036057825d001a08ac0a289e9030a12945fa91e5188612ec20285fd09d508ae0a2825d015e00344e6822b0612279c4f988b708f60a5c82b89f6845727a42f985b70ac2107c2f1871f0ce6279c4f98ddd0b9627ba0eec53903ba3f020a2c00d04ba0b2c1159133028908ae05789ed04560b2e16580af13d90b2e057825d0596493c4f442cb815e252c4f385c1242a26ea133c429186108ae006822b098a485c6e1425d815e27aa115c14924f902be12e80af132208ac2708a9f14aa170c2f187190d363de4391868b0d6235b4279422b8456097600682670596051427d422b801a047405782cb04ba264436685c30bc61c8c34587190d62) (q (ReplayFast.packedGroup 6 0xf40eb8431066e012c0b3833505ea003409580d10b8a3bd4376872f0e661cdc35886350d160d8c149829b052e23c449e88d3100a23042648f731aaa3a7c0bc841b088200220b3c03d003610c419b804b001a377408b812b12060a5c1b186bd0d6210da095c00d15a2276c0c485390b923c62068c00d06662e8c49b404ba3fe00f601e801b009600342188337176e0d642af8da080a714f477a84392001012e01e801b08620cdc02981cf00962d245ab852b069e2d4c2e28ef50e5e1cdc358868b01a229648a489f481a31bac56284c3033239e2025c0530a560d3c0e7803d00363f4c02585e30e321c5c39186eb0d621a2c068812b14b645244fb412b958e06b426184e51cf103465668a812292287a025c03d1fa6014c218804b221a006c218803d00a6073c1a7852b1fa6012c3de85e31de636f438c87230a7e1504358868b153a24ec1b180ad02de0a340b3821f14a645241a283410f0e0344316404b866a006c0258aa10bc61c6439186b10d1614ac1a781cf04820cd46de854d0a9e04ac8a4836306ca1e243c5881d02f605e4721412b9b7a153c7798241066a20c44e2879f0f3a1224933404b911a29fc50d804b1595014e2188337007a006c0298b5716922d4c2e28ef50a7a1cbc39986350dd615c409584c31cf2066414b88d3243e23020ccc9db243e28f2095c92f20022b12029c431007a006c19a8fd300a6178c38c87170e461bac358868b025606a40cc894315122b5c6b68a26835306a42618ec508aa18bc0d68363052e230c6aa88d4835b28fc16489dc83532b1c7e3893082572b3449c8fc71771014e7e985e30e2e36e438c80531dea2cfc2618ec508aa295c6aa89f280a72d1c2f187230d162a741b182970ffe22ec466804b891218c2021c431066e2caa01ec01b08620cdc021800d16ae010c01e80170096014c16a82d703520ecc1db802300fe0abc7484053803600f421883370086005c02581cf069e0bdc8d181c1001a04ac1d983b71ebe42840fa81ad043e08bc0d88c1f00a6126c8ac82af02ba17f413441c188620cdc00d8043076106c62d685a3034a1562029cb7f208e2e2479385391719012e00d8043001a00f42188337066a012c1ac812b0362006c19b8335079613d4177820f0416080c86680528313003456889db11ca3be451e405380a60702095c3b90079014e837884700a60a5c0958d2c822f00344a28a8b17862b6451490a90f5d012e1a8801b08620cdc021800d09560d6401e8335031207d410382090ca648cc17b82d70772045c0d8804b20de211c0298ce9052e04ae0958cf68313006c2188335066e010c2558359007a06241dc81ef1b3e41bc4238053052e36120f7c35105ee468c13c81ad246506c637d8517208e22720c4c01b23a632c41d983d5213e017410b404b9ab6243c69e404388620cd41a881890086073c17b82d7007a0ee408b8e6b00360d643a383511cd6073c17b804b0aba14ac206824107960cd419b807f00ba08d45b08c1f02d1012e16b82d50b4a073c26a850b0766081c011807f03dd010e02181d5007a10c410792950dfa10642dc81c505d206241a88e6b0a8e0cd400d8337076640ec86a81b120de211c18f8b2a80870d440c48e6b06a2062417b803d008601740254043807a0d440c482f70086012e1d9909e808710c419a835105ee0ee416b82d5066e006c025855d03f2010c28382168087010c6ed816883f30f7c66b8579042d012e2d284d50a16081c0fc8645076e147c29285fd0096402472483d70b0619fc5b08d090c4e248a025c3df0f06012a11ad08706e907066b28d331b0633f46ba8027240a24d20c4c03d031226bc21882eb05de0bcc919418988620bac177803d0312017c10483b3076e005c26a90a1035a08d404e418981ee4a540c481f50766335c76890a08313006c10b857901820ecc76890a109aa07d40d682352041014e94c8ab0807b10c419b801b00a61b0c32e835108620cdc029833500360b7c17c80370422083c104836715f205a40c4835900c600f46ae8d9d1b0a359c68f8197073207021b3c5f10b720bac07b813b0176018c04a83c308e60f1a17cc431066e2be41d1801b06b233fc6ce83d11b3d059e295917a80a719742188335066e006c02980370422083c104835105f200341b3816902ce0bdc0c485a50b5e018c00a874d07810d9e01c80bb00c6024465891a310e611e43138b5285f30d4401b82f902d20bdc73581890ab6474a17cc351006e16e409d82eb017603c40b284b9097e17f42f8858317f614041c68f6508de11420f7c34f0921014e1d1865d08620cdc00d81ef039e014c1ac8af905f200341978d9c85f30d4417b85ab0b7214ac20685cb096a33c421a405383de073c2188335066e006c2dc82eb01ee0be41ac8af9002e014c8d183670b96101c72d81f5035a3bdc43942f985d6073c2dc85f109aa14ac4d782f321422f6c1c585050a390bce26a81f5239d07be00d81ef001a10c419a833705f210641ac8af90d2a121c6cf41ef86a210c419a8337003616e457c82f31cd60d642e581ef038a0754174854706cd07be2038351077602040f7816887771bd402542f3886217c42dc82ef05d61c14179879b071a0eec2818fc3042d0bce07880f705d60bbc26a85f1003616e42eb85b308921c440fa90a101220bca388c2170af221ca382c431066e) (ReplayFast.packedGroup 6 0x3cdc88241158c2e44ea085c4850912215207bc527069100f6718803c81e330948f7403da33e1c2a00dc15510490026004832105a600f40fd80f10bae0c5400d9185007a0b4c00d85d7064207ec18a862908fe0702078c0091d6200f44eb800881131b6c236403d807a10c480180f1011203dc59b924f165503de0448b370b72006c04480f1007a10c468c82d306a249547588c9f01ca2ed40d781c5219a03dc08586170852313c25b81310222081410683131c5e15fa088c4130e4d042e4328b1d08fa0bf207bc0f71656044459b40f78746062423c8d7b02f60524378867d08c210f458e40918122018a078c351007a006c2dc85f10216045421881ef05a6327c5da80f701e207141768fcd06f504560858351007a022471e843103de327c5da85db01ee03c408b8b2a82170d4401e80890b72042c21882d3193e2ed407b80f1038a17c459b85d50cc9042e1a8803d0112006c2dc827d08623ac464f8bb501ee03c40e28115250e0dec0cc8b2b23d644041f5920d094e329c24d91a502b217f42a9849d097e042c20c889d111e1c0c44c41998baa46da0c4c32f1609061e0f981f701e905ee3608bac8293139c6e784c3176502260448d19001104ae0118f4f01a611da044c08903ae066404481d7003603f6784800c811300f407e8089029210c4051c5d903f61eda044c5b900120b4c04481a9035e07140ea80a3025604440d8412b96423afc1c7901082233afc26f8bf4814706a40d78089001203f42ef8eb10146185c08884790852177c837839d05562bcc8829151096e150c112849d1c9d04460f085e10e321bdc09585e10e321bac6e08c951689028e0f085df16c22cbc6e08b32811300f400481a9031202240ea81c50be20b4c00d85b90bb60bb418c831509b604448c2903a811303f40d481c503aa02240c4817b0a1a00242b5803d0bbe07fc0e780a308f2086c83080c5012607e2051c1c50a4e14342b586cb030e2d8406280a30ca20c6c18941cf8a6608340e7870c83ff327c00441f9846e028a0c4c3510b7206a40ea800905a617c40e281f905da08040bd80fd0a4e00f400d81ff03120dec62980912056426a0c4c5b905a617c417684db003606220ffc5b90352075400482d30be207140fc82ed09b608040bd80fd0a4e00f400d86cb140507e607e81a9038a0754044820502f600f42ef8533030f1c34216818683eb25dc28f41ef80360c8c3968d52839f44840c340a39ad2348c6bf8d870146067412285a8811302241d58dff030d07061698bd682cf1484038837b11da008a08ad1851cfa04545e640fd80120b4c01e85b901fa17640fd8f89029217c426a85b31d6211c47d340fd8012006c01e80fd02f6014c0b382d317ae06bc0ff924f03632c8c7ca8b24835b11ec2428af082cf17c407e800905a600f400d85b902f6014c0d481c503aa0bb426d816703520754004801b01fa05ec02985db193e03c408b41a980120666169803d17ad0626008811118be1f2c1ad40538bbe4414423906f2532014c1ce417b9d6200220b3c7b9250d04ae2898b42822f0b4c00d85b92422461472a8115062d03f601e8d9481a3105c8d240438a7a400201ec3210013002401e81d71a1e16bc296900d252500f601e801b06b20024021852f02cd010e0688431066e2d5c218833701a227d40048431007a0cdc068812b022e05ec16480fd02ee010c23a849d094a2e0c0828b1c81fb0b242e483650d5e3e8476c86bf08061aa48da830101fa20da0bdc431066e034452c416799862022095c11701a200f40048431066a0cdc2dc8833100a1d5440f8753059217241a8827d112a145c77c82250a96152435986b1225a1aa435e8295060217741b24117803610c419b8aa301a300f4004801b001a17c42938808807b006c21883370762002401e8bf3043e09042188337003615ac19a80d1174a29c450787d9157a21fc3ed85c91b620b2489686b30d0a1ac435487370d7a439c1808e151e920d9413b810108063f52068c009007a2fcc10f843100360cd4068811714e6220450885c302f61e9a08bc01b08620cd4004803d17e6087c06882410ad616f408b812b02ce4a440bdcdb105921acc35886a90d7a0c040bcc12506c9059e2de88171b620b2435986850dbe1aa439b8f7f21ce0c047148f49019e21e40f280fb093a14d48f08868825710c419a84891051045e3958e371c32100c38c87230d621a2c1b28363015a09c414f8693022e1e9c1a287810dcd045e4df87930f2a499a068cabf1466274441e85bd09060b246d88aa70d661a1436f86a90e6e3dfc18082ff1c52182c55d80fb03ca1274917403d88620cdc59b8431066e0cd401e8b0116c20a1c1dc915708b23b1201ec01b01a23f4c2f287190e461ac43458b2f1532045c5cd8a73124e00f4508411780363f4c2f2871915321c8c345836506c602b400486b10ad61cac71b840302de09c43b08a4f13d600f459840d1801235ac89b864500972f1c2b1403d9ada3e52004c431066a0cdc00d803d03ae012c0068009177a226456a8a2517862a1c0688bb71e921cbc39b86b10d163be41a891f9128103465438a250b9213346ee89411df21acc34286a90e6e46d4873860b06622dca004c01b009600f421883370012059c44d8117001a04ac481805301a1002600d8431066e012c01e81d700120bd408b40098036))) (q (q (ReplayFast.packedGroup 6 0x32c41d283d51fbd01be1c2925680a7014c078835300ba177c037861d01c501be029806f1e1203c43bf909d03bd03c602980f11fce14242af8b351666046c59881ef1ac103c602980f11e12046c6de8b3881e3014c03783a11a1e3c2478285af0b422c842db801f1e5e03c2037c05d0bbe014c0be861d1e1201bc1a980e385962c82057c07f01e501be03785e70e3e2cd408d8635039e2a62037c5df10422bfc845806f015e308a029c1fd1e120324004817b01c6014c1a9810f20a6045c7088531074244fc0e585ad1ba212a41ec82af2069043e0298e1103fa3c24064817b00a60d4c72081850742043c612801f1dc60f74621849d0359043e89f805381c601740fe8f09021e014c9278b2d164a4434594410f80ba3c240fe80e302f603240c2810f03c2178c38b8db90262127462184bb0bfa052427885ad09a23d8424a8b2d164a3bd45944149988606141d0814907ba3b8c0c7413183c2178c38b8db90e3e18d409881590c123f045b44149830a0522087c185249e043c0d6849d188612ec6f185fd0eed06b65968b251e7a2ca20a4d1170975038e0718e1101c60d4c0fe817b1e1200241d0814920a644fc612801f04f1052606c80c881c73c2402e81fd0bce1c7c31a800901c6052427781ad11ee2a5c5968575131105260a48a56835b179c38b8db90e3e18d41c98287029e295c5aa8c091325038e0fe8f090bce1c6437b817b074206b400f80e30c0a13b40c7c5ad031e30920d6c8f716522c94593919d1499038e004805d1e1207f414f81e1035a179c38f86350e321bdc10d81591e72038a0d6c17b07420e7c0648f0903fa0a7c2db8e41213206b461281c5030a0e542fe8bc10976039424e81c0838b05ec1d08e411e1207f414f81ad184a13b20e0c1c5038106b60c2801f01de09740b4417b835a05ec1009181230d08060bd9062835b01740fe817b03c2178c38b8db90e3e18d43398f09001206b41438b55169a3e445a341ad835a35bc037900111d505ee02e81fd1e120324152806f249e08342988353045e213c0bd810b1f6e0a34130820116490836927806f041a06147aa9093093a3c9459642a583fa3c2414f422f845e44fa14fd24f16522cb47948b26850f056477a80e2841b213c3a7817b02163fc43fa41fd9e1214b4602817c8297192425f41319c522d52071c8fd14a6263c2ba8a9c81bb133c29485230aaa43ea06cc32b1b2901be242840480bb03240048f09041a0d3402e84cd1fda30fc77485d9227e036472682a501ba01bc0368e4720a503761cf85b72132038c75240d98bfa17dc1cf85d9099a0d342db8e4520a642cc84c80d901c6402c7188ea50b1a03740fe831c80bb3c24064832500ba0a7c7ae405d841a052c1a68f09019201741aa8dcd050e0a341b782b71ca604c404e82ed1b7e31542538234850f032402e8dcd1e123934192814b0bbe087463580c51a161f7413ecb3516723ce4598405d9e1203241928c39001208340a5805d051a0d347c7813182620b5a02ec325069a08748c7805d09da414c7ee8bcd003e034c725870a826302bc8ab887d0262371210dcb5514ae086c7138862843726444c788ad09923ccc731414b841a3c24064920b064e060c88e8061239a42fc14682d70f92086c0a58e450bfa3f72098c53d0a6e04c210dc36f06d60184875830f0431083613e820d02fa086c78485df15fe2bf479b908884370ddc16a9170841b09f478480c90bbe0834298834b04c2086c58082871c39083613e8f090192177c10d8afd16022084864820d064e387411280c51c9a343210dc34d22e2086c24e8ef3021508d67189247046909f613e82ad02fa09f478480c905d217640fd8fed05564962174c17d1e1209f41468009056e0a9c16b8e67013a0bb40a782e90952101c62a42e982fa07842f087190e3e1ac431a82e905d50bb60c5834d24850bae59684a718aa10642b98b5485d31cac71b849d18aa1064754857321e2264a16bcb351666415c59c42d581821022155cfbd054e0efc2b242a585b246e214fc1a5227e072c8629028850f0d5479f427d9e1205f413e8b3516663ca459c427d81920c94635427996522cb479c8b24846b062c8949226845f043c425421b864e2b720a1c32504260c2c0a14137864e07b409b8f56841b2c045768183064e3eba07ec48908f6215a064c0c901fa27aa100c21f1b8d03f60648f0901fa27cc4fb8f3713e107ce7f08fd0819303240f941efa3f607bc6e341ff9b723202064c0c91e1200342f98eeb0b86178c38b8db90b862cd45998c81167107ce59080c99e12032400692311659032606480fd1e1200348b884a51c5a045e5798117253103262db81f30a623c240068ded1986352c15680c883e7002407e85c30bc23c24006834d03161c640ff81f30d621a6c70480e502c6053c878800d0e321a6c4db833907c23cdc52d41ff8d6249d4358869b1c1203940b1814f1d3e295a0f9c9911e6e265a07ec1f3069a03f20e6c2f106a6073486c82a5046209820fccf37130907ce29685b718a6169c68741ef848623e20ebc2730da9075620c8e3a839f400447c41c58bce1c642cb8637253a10f479e8b16838318dc596843d1d7e2c7a0dec07d00fe06c62ad81668353181c0b481850c3905660ac890482f712240de4159954a2d2c9038b50829328b44648ea9200104c62448896822f) (ReplayFast.packedGroup 6 0x2cc00f82dc816716bc2e880130386069c285841319620abc25782170772193c0314011a00600241a985f30b6a14ac78f8f2f041a174426a840d0426004428f85230aba12b41c885b3016600740e182631d6e193c80c40118a5600241a985f3046208cc05991ef03a20042059c2dd01c21c9406b8181016500461a9801100fe0b7413485b31d6e123c0b242139e5e086c15781f4841b0024106821303ea086e0e881c3029107d6295835304d2098c03f81f484273cbc004828d042610ec5978b3513d6262c59c8b310b920b0c29e84c30b25084e24a83e9055d083624e8b2f166a27ac4c58b391662172416184c30c121cbc375870f08aa39e20fbc8f9237617cc59041f3852e1e6206ec0dd16f507b6146821f0285061e2db822282b30c9464741438a5e47f209bc00912f9030e78080c2821b104c73f808481eb005c04240ef80a6471c077800904fa241c7bb89991f62196a077c183064a17c411782ad0a562c341788e1d081e01fc07a80610426050c188830d01de199207ac325055a103c7ac8311061a0f12029cf1f0a52133c8be91c7064a014c11e8f091fba044c0f681c705b6043410d818680a703d4089844b00a503d607a852903e503d60ac832522fa04dc1458529099e03d41aa8c751c39056629484cf22fa0c940fb9191041a0a2c07a4053a2fa0ca48e38325022607dc1458053249a0564089405380a62cda0acc5db089214a426785b71e8245040ac42d786fe346a00ac0151a1d0b562e885ea859b150c0e042cb846e1b3215ec1d301910ae649d8f45228636f47798633015a05bc13a853d1ed50a868ca82a085070cec4d84237835e03220d1c949036e22d2048c00f012105a64c28eab1491055e2f1871b0b7e2c2a05fc3ef08221d8a025c1c723dd01160b4816501aa1b1201ec3d91d5900ee079800c803710941414015857a184400d81a3046e185c04d82cb035e005425783b902ae2cda00ac2bd00360ae402280110bfe00f41658015009200ec86680bf0c22185c0d7804a83c300244c5404b8c8a2cdc02583b902af2cbc7ca8b308097012c89040bfa26e2fe4386401b82ae1bf41658071034643345bd8ea500920af485d85ff0c32372c0a4801b03c202fc3644157834637a40ab857e85970b2c30b82bc8597068c86682370126026c2198bd4857b068c11b8de9219a155c8ec42b9834600240f142b58b1e46544b14131926604c46f342ab836e2d62139c1b7058a1bca0f6c32503d9044e192808d064a0ca4089419d833a09cc63c42a586a646ca14fc5c522b5088e2f885291b9107b629682bd05720a7c7c781ed1dbe186415c806122a6088a14fc61905720d54111423d96f63c24225839f2499061e0c390d301e904de11e813683ef14b47d58f09089642ec6ff8b7a826f0ae430c911f075a102c60d85691d9e43040fb9153026e418211ec5d91f5207ec92c415782ae146411e90ac85173ef420a808503f613342ec85b71f7a42d48558415225649341c18b7b09d633b48c742878baa17ac2fe8ead1dd217d426685b503f642ac1c1924c81a314ac1f580d102910a0e29389770af508be16c822e84f3262c0db88f884cb0f941ea425d89c2477a11ac6050a3d08be0e185f8843707ec7c4420d85b24242100c5bd156507f6799899083eb08cc0a4406d80e201b413241ef8be2483a0d6c52b2326156c0aa81ac80b707ec847918500b50786008815501de1c2a0efc69b0d62045a068c0d10a3903ce00480f2829342040a441cf81a640620d6d1e702cd063e1a683392489045e128902f21e103ce0798b39035a063c15680f3069a073c19c818306fa07b42fe8117069a36f429a871b0e2e36e438f8b35228e3bd45998b310d2245320e7c71b0e321a6c4f58ff71c1106b6079898a831f03cc4c5914311f103ce079913d022e063c1568d5903160d342799171093a3bcc1af899705060a2c0e781df09620ee40d641df893a3bcc00f84a52032107c882814f0bc21c6438b86b10d4a43c44e48835253e29820e7c52b183a41fa0c7c0f3055a063c6ac41cb8c82324c0b1418f822e13cc1af809302f710d41bb410f9cce043c6df922881e748c4079411782f60d3408b852f056a438c29a8c0113ee170c5a890e5228905ee270834d022e0b3415a8619031e072c369817b21c5072e1828619056a14bc84d418fa23a17c429782b50c320d340c58d590ac216647b1818f05e201f4364418f831e027208bc11703be265c48281cf2046072a0efc11703c24a340f789eb03be262a0f7c9911f6224820f0c2b903c21f3418280f31b7a14d43ad41e189c20e8c88e92310216498c1cc8da4822f149c30c82b9022e316c2c2817b8aae05ea079c0f3132d05ee3e68e1e822f447415c817b1fa6045c0f086190f9a0c14293909a83c330040f04117822e042c61541e1869a149c2f88c530b323564348851e83bf170c619845f1bbd073e8a1893e8397450c46141c5858a1a8a0e0cc951a6e1ba2067cdb90d4a033a0c7c527050607d20bdc527152104c6294813082b317c429d40c7809e031a0a4ce8d220104c604d91ca82370b648e24117932e31f4482410f9cce0f9c04e40f3a2862412078ce6d09d1038e11a82ec8193014c6ee805d8192014c7f5805d1e12038c7f681fb1f7a32c41ec83d5042d038e78480c900a617647f5805d03f63fb47de9259077a)) (q (ReplayFast.packedGroup 6 0x33346508cb304fe080c5f382f518fd0c160d780a3023a002417987190e36042c2f342f38dd6134c1794257a2962d22126cc75176d091e1cc897c848b06dc7398f7884433b345bd41b181922caa0adc009131103460818010810f021c12382491905021e630824518c501ae2fd860306f21c52034c59108d501962e48f1a80af015c03485e300ae16f4032806b00ae16f43d1406b860a015c034845b0bcd01a638c80090d621dd478a878e80cf471c008406580121dea02bc7c500ae0042010c52b02aa088401081b101a1015e043806700d601a4309824d224a0d4c18591bb1ea2019412b830f1a8e05740ad8d2b1a920c346be84bf0796015c67a83dd08ba35e2032c30f00d60194690430fa24a3d7a185ce93194630a48628cc2849b0c2c004824c861b184c0ad912302961bd2126c1030eea093407483050f1d093603280690e7a1ce439d8f150d6a0dcc786824d0e8a07443a8430b991a1f12182cc411e290bf629a849d02ee0a348f3807386a607d492d814880e301c4039809701321cd2007d17d001d03c60788f7a85f339b473c42f784a23824459425f8d22097a0eec1dd05ee11ec58c9075162907760ee82f788f62c7a0eec0c9035e004407e927703a21c6c38c869b05ee07744c98eab14ad0bde4c8845b05cd0776008871b0e2e36e438f863503ba03f217ac02b188d0bce734899085e30b0c3718e0883df0d4c0f742ef9ff20042175c6cb085217bc65c821102223d32174c009067d0b762c585e2859b170c785426384c63bd2150c7f70a5e16d42b0835309c221241cc83a3195217a401b8f34853f401416185c90e5e1a6c38784571c110a2e7c682aa850f170c62641bd8a5606f213fc617085d01be746806e8443135411041ab8a4e06aa083c5cf020d099639582251e621274868814f0a2a126210dc3651c1e46d20b4c5c30c65035e4ef8ae120060044574817d15ce0b7c15e80d704ca3ef40648535035e05a438d90830e3e18d410d4169952623cc0b48d11200109960be8ae704fe055a06bc2bd030e399c13280d7080a36f213fc7190e3e1a6c31a827d0437292451588c7052e400410d85351f7a291213ec2371d5509e611b908284cb2b9c3da8a4911e62c3c06b82251b8e2c2a084d19721c6102c084419d815a0672131c4c31a2908fe2e6853d209108f66d691072001088e73c86e91b723bd210dc53d1f6d085640280e9115d084e366880c841b32ec00841f783a200420f1d0cf09d907460be8c4f0a5a185c0e884b3002e3cb2012c2fb1b2633ec6ca8d1b1ae6358c1e9802483a3185c25b842902f9073626a9218838700244aa41ad806e01120d3c5b724a106966ef899082cb2e3c0b280b70979064e65c80108033077c38c400f803201c4007807303c614ac2914183815232b401486ee83032d8467040258cae0092099c09304fe45ca02bc02700ad017606980390266017207cc2c324d23822077c87d1741017600480f880af015c321865f1d7100fe60a8c130c0d004601f8a99002200244c5805d13d603bc59a82970f32060400481828303004401f8a9901de2cd414b805d13d62ccc8c48a4e81df00244c5803f153201744f582c3002206040068b3301de2cdc527822518e61acc308912d165e37f4146852d1ef215f40d785351a1e1304910418180ba27ac004898b007e2a642938181166e184459c81830f32470c7064183802209040d782791e122cba0c0c009131601744f5801122861b3459780ff835e3c22077c01101fe2cca057c5cd0a7a3ee202ec009131600fc54c801100ba2cdc7c28b35052e02bc5978c7d0ecd02be008803f153200244c5805d166e3e1459a8297065a2c841208d811e5e2ce41438b3104ca366202ec0110482177c02e403f8022090401f85df0012262c02ec0af149e450c38c8b2f0d36474402e40e1864a32ca06bc325051500fe0f08a4f007e2cdc1628b210be63bac1a68011190e14a459a8b39166602fe11280be807f00fc59740bf8a720d0472f86850b0e1cdc640403f966e00440db803f0d3e19bc64a8e9d166100fe5278e810023004447c8b39164217cc01f91bb166a38ac599834d0c2a3b8459784c51d3a0cec1568b31059a0a7c0d781e5042900fe00480af0e321ac434d8a4f13160b1475581af05422cdc01f80af0e321a6c527898b1d5606bc12880e516423cbc59c87171b722cd40598b330a5607343a482f1022601fc0778183035902ce2de8c80807f03cc01f4011802223e4057871915322cdc1a98a4f167224ec0bb81df03c102be59b871b167100fe15e8b2e802323e459081f7166a0044599803f1662132480189eb167245b42e48733190100fe2e88011001200fc0d280af0b5a136426b91a90126026c15180b3095e193c70181930bfa0a9403f9010816702fc24a40af8a16105477b403f8022400c004803f210202bc2d890d705ba12540d380be815f400c008803f21023cbc2e885b5015e02cc0e8919a816702bc8018011007e3cbc6ee85d1001217cc2da8b33165e2cd44f5898b167213142e482c3016616cc21d870f0e5e4012059d0810ba20d4c2d684d71dfe125403f80bf047e097c1038fbe807f02cc01f80af83863e9201fcf2f0ba216d401f84d7072605540118e7500fe097c20982ae807f0d4c2f985b323de123c03f81d120123a6401f825f015e462a059cf2f0012) (ReplayFast.packedGroup 6 0x2b9c90d816703562b9c0e080530b8a3e141418eb3139614d476c8df302ee1cbc1a981de8383487402941ab84c6035a0d1c55f19cd059e0d581a315ce059c06b81b71ca106ae0048167026f04dc4a441a382ce014c0048f851292068c16289b88347014c7c28009048207dc57081a31292130c2e281c105c5059e0d581d715c20024029901f02cd070634f86990c5e19bc22a82aa835700240eb8ae1047e2b9c2618241048a07042a1899109ea06aa0e0c1d715c2130c12280090b8a3d247dc81c10e5e090c3588db112b9075e2e281f715ce14f482481f715ce075c31c87371de9075e029819903ae212494f820d15b5075e06880528333014c0048167991a25aa09bc053065a06644c040a3826e01e45468aeb0c0a17f42fb80a315c23b840298fbb15ce14a457288e9052e3fec06b40a395d601e4546805302ce2b9c2938ae50146150c3128ae28147014c0b38ae7014623a40db8e0d2425059e05188e9036e07cc2fe80531d7a277a051c0110146419c02940a38c0a014c2fb8c7715ce14ac4ef8aeb15ca131414f4079991a014e5748053001201e4570803b02161c6437580a31322091c75a40a395d2014c03c8aeb15c200ec572810b0b7a1c5c35182c5148101e65748053002201e427082cb01ad01e6004899103a207e4573405380222ba40299263238e2ba402980a324c6042c391868b15ce002403c898512d636f47798fc712760d8c29a849d114a05dc14691e700e625fa03ccaeb15d2014c570926302161c648a186b10d36075c03c88d702ce3d146de811709aa087c29a823483af498c546835302161c64358869b1482045e49d8177022d05f6310817109aa4602051c05301462be20b3c00915c22ba43ae88a511e623bc03c88d70b7a015a051cae900a600440b3810b0e2e36e438c80090a4e2b840518849030a23a41a98aeb15c22904358869b0dd6045c12382b509c5059e085871900122b8463e897c80a72ba400481d703b2014c0be8ae680a7042c38f86350e321a340b380c9035e08f402941d983ae0bec27080d715d2002415e88a480a7014c4b541d782fa075c57381d915d219c44ef41e39dea01ba0eccae90012277c06481af03a61b3445241d78022061c546418f8b92077c91a413183b20322086c7a71ada075c87340fd821a063a06ecf791d5626ea00ac01501b902060ba81f08083042c020406f9e92385420182c30d161a0431c836306ca3de46fb80ad02de0862025c4c322de042a01ecd6d1ef1009e0fd8f8101b6453a007c04b02161c6434d80c9035e3aac00784cd0b6e17641718a4d058217cc2d9844d1869003e6ee806f099a14a40f185d9007a10345bd917d02161c6434d80c9035e012c17182c105ce003c2db81c7065647bc07e8221004d01be025810b0e321a6c06481af05ce003c27081dd1ebe4a6c10780270796369c6828da507be0dfc0408d22804f0f2c7788da71a0a36a401383f880970044004899703a2377406484cd0b6e17644c4806f0a5245f409883eb03c64264025406f82160744064898913261c7c31a81dd13223f8c31d8419093a3c4c00f84cd09d6078c0e3806e82171c6c08585e30b822c7a0b3c02d0191042e2f185bf0e36042c0b38b9a82171c6c08585e70e36177c1dc908882172cb42f3871b06120ee408541678bc616fc2f3871b11220c24596405b8656016a03cc8c70012291c5708a491f622572016c1af05721a3c383823d22fa15ac12082dd043e092c12782910532059c016924d05ea04c2016c053035e0ae4398844b0402178c38c869b05c60b9c2c782c7005a01e20b3c05303b2071c29481af05721c1c2b785351f7a07ac0b38a9683d70ae4383844b0402178c38c869b1d5628dc7da8a3e80f3014c22582010bc61c7c33981c705f615b403c864b17a207ac27e86f91f7a49c456642dd835e0ae43478707047a24cc87d853505ba0bd62948f4085bb014c8be81af05721cc4926844b0402178c38c869b1d5649c451f42b99bfa1b7c16e82e280af015c15c42f380ae499a16bc0571cc90b5602b8eda818f015c06342b180ae0f8a13fc0570cc5099602b861e84bb015c7fe421980ae3b5a102c0571df907c602b8cbe82af015c315415180ae188a047c057011d050e02b8bc88237015c0f8402580ae390a007cfbd196a13342db85d90766141c855800f0a5245f4924400f996a176426685b71f7a141c85583b3001e3d7c6c8811b02860f6410c85ed150a1a1c0124143899a13ac7f685fd249a0b543e3411b8796133427083db07ae33ec7f691271b1e1bf416b400f801e0ee408d400f899a032465a85b70bb20ecc1dc8507215600249268d95001e077208dc4cd019217642858465040a050c6ca85b703ba0f7c294917d18760e8408d91ef1bad050e1eb8d9516f60772051c2f304fe185c0a885f10146055c38c869b0d6204dc0db88e9056215841a9877f0286166410f82311ec629041288c1701ca053c380415184fe047412e82f50012261438d87190dee1ac44c88151114a202c4bf826512b90bd612e82f304fe06dc0a888e884bb055c38c8ae515d61bac75a825d0a8636f2179c00912fa0bcc38d84d30e310bce08e810b01d2388213fc009035e0c1413f82f30e32055a13fc305035e0474270800904fe055c38c82f509a6229217ad143130509fe29385f10482158415883a30ad6)))) (q (q (ReplayFast.packedGroup 6 0x3304001801707ae3284636802f0152016431e863f1ce2395c8b38c7f00aa32440c1850d01be3d7c672850f19a5015663680171942335405b807717fd00c65f380470796000c00b86030bf6180427a83d722ca328401780a900b2190c32f8055079200c422e803e806316e47a9811d00622ffc0af815d18ba31140b58eb880ab011c1e5800307ae00bc5f38017194202a402c863f0cb218f4745868309ea330423186030bf6180422d803f18da005c6508307043a085c6d7903f0c8232440ca8c2d048609b41148127019a34d40dd404797ce338400dc6030bf6180402991690036011c01ac45b007d00be0178bd9006a2f3a001c055000501361e583a2805717ec015404192a600ae25d8010800701041e58cb3035e005c30185fb0b6a18042dc916517ce3284670802b00f200fc87c863d0c7e3a2c72b80030da2034c06a8c2d188a049c32a821310c9000e19c8e8b00ea005c6508135185a080c63f813d18ba000c17d80a9023a33040b6826f009a022c0668c4502ba0d5c5ff807b1921022e231912119a61b942008ce480eb005c6508135185a080c63f813d18ba000c17d8cc10b32165428583390dc90106029804117cd0156024801b8b6e0e9a00bc01b17ce16dc00b83a300a601068b48ce0805f00ac0148c68803708446594017802e022c00d8cb30422010401780751796015406d809680ab32cc108807500362f2c0458041005e2dac02a8097978a04945f140758116006c6598041005e01d404b80551832049c62b40978c06301c0b1812101b6306203ac08b003632cc020802f0c06048c094807502c6036c60140758116006c6598041025a048c0178c2700ab180c2dc80db039d0106108802f032631745f3802900aa0acc616816b01b6311200dccb3011616642fd860106e2462c0208c7500350106020809d076e307a020c09704220f2c0c98be7008200a42b580750552387c1fb8cdd0156108204bc02f013216643008c75005e022c1b880970bf6006e60f801b081a1c841f88cc0812f16d40c0401b812a006a045c02f00c2022c04b8010813307746704097812a026c211923902221232045c0970b3216542ce86010022063488d808b055e2f743638ea30cf20032045c0112236063404b82af0b3216542da8601057e2f741ea86c70266022a04bc339196500be04b802f077e03d204bc02f012e0aa415d83bf1c09025e04b802f06d202746ed8099013d02762cc8595013902661b485990b2a0304053827b057d025e04c809705460d7204ccca5005e082c0a683bf055d025e01785990b2a026404b809d813604ca04cc099005e167430185b903f60efc7f7905300e90266017859d0c0616e404c80bd03f63fbc82983bf0139026601783b90132027e8bc80108133030404f80990869022e5db8cc4805f00bc659836b198101062da855f176e3392017ccb3005e0cac6688cc0805f32cc1088be70416081c017808b002e16642da860110ca010467083b5025a376437f8c5d19ca09346ed4041805e180c2fd8601008200fc03cc45b19c101062db85b50b720ea40c48ccc805f022c0508b470116066405080410e3e18d42cc860118ea1c8407080b517fe01e463f828d0ae215cc0528193005e1b3c3ea867a81c302842db8b91002e06642cc860118ea3b1c029848519c102860508599011606643008c750e42038403c8c7f18f6397466e83cb21fa339413b85b70b7e32cc2f18717034606ac0c984f70b6e16e40cb81c10a7a269c7c98211087e11045f380ab04c907062db85b9135208447c98be7087e1104055802904fd06ae50c853d142d068e66e83cb05f632cc0c982111df62f9c73880290c7a353a070c08b0b3218040cc91a5082a1472050c599011606643008c750142339420a8566816b095405a40a18116066405087190081028665986010b3214d428e8c750e42038412a825317fe028463640e18dd632cc30085990a6a147405a8bff192a0286017821117ce028463d83cb104e016205ac5990c0202d407080f28333022c2af8ce5051a06645a28b4b201e2d1a0ccc1990a8614dc5aa4199969a14f45a8408b802e0aec154809f0115064e636820b1965059e66e8be700a61c741e78ccc829b180c300814d06d101e61038cb280a701e40c9805280f301e4571413785860b9434d80d78d7a035c1b24103a3920d9206bc6a70d7a1cbc6fb8e07020e0d8c70a8f4904ee02b424f82d68147119c102407980f204dc06b8af70146014c2f98b0306a63d4206bc103026e292409b88f30012261416282fb19f2035a081c13713ca23cc5818137001226145498053203e2b840fb810315ce32ec424829715b648b4524413782ce068c004813682cf068c0b3800912b9059e0d18167014606ac0fb8ae71dea1cbc39b80090d621a2c452819903a60d4c8a441ab8592068c0b385c500a62b840e081ab15b600243c888a510923acc0828535060242146f941c1898617145738ef50e5e355422a82228357083402941a382ce014c0d581c1034607dc3088ae10f2221240eb826b15b5075e26182c30b8a46d408286a70c722e0c34d86b11aaa1cdc2508f790f9e11146f981b304ea150c34441a382ce13d4573853d0022068c47441c182ce23a40e08ae70a7a13d452181a386a6028c02985b50c2607bc0d18f508383014c2da8283167a290a0d5c0530356) (q (ReplayFast.packedGroup 6 0x2c7d8815a801700ac0fb8045001601541128b2b00123d144d040558056298c0e88b22808b002402a8353149a01144c4405580322374595893b02161c8c3458363015a1d7c38b8db91c5205bc015856b1b7a09c400585490049002e595810b0e461a2c38b8db90e3e19cc38c86b105f616f4015856b0032015403088dd0ebe232c49d83631b7a38a40b78271015a100c02c814318f239bc005819f00c7054c1a140619656042c02a802b00c2005402f85270be200447d888091311018602a8b2b02161c8c34587171b721c7c33987190d621a6c17d85bd005615ac00c8ab714ce246449d83631b7a38a40b7828f052a100c00480591322090c755405f8e321a6c015856b00322ad40048a651342017675582c500610156001802b00aa45fc2b0801080ab01540ad405986820d142c782d1059e054c33586690cce046c27f855080ab0d4c022cb2b02161c64358869b0032045c54b4041857a2caa016c009134100ae594802b164e2cac0158b2d0b7a0064006810b03fe1c5a015cb2900322a5c595802b0082450c596850d005a06cc022875f11961c6c391868b0e2e36e438c86b121e23d1449d8e2906c636f40b98275015a100c63c404596562cb4020871b0e321ac434d8353022e2932020cb2b165a1c6c391868b0e321ac40208009003225c402283530a5601544a7914912c101560158b2d00122cac02589a3009b36f4023c1fb0a6a4422022c019001225c4595871b0e461a2c7e388aa80572cb401580091342006455a850d1656299400bc0171e8900b6595802b005901060d7802b00122cac4c4802d9dca2c8a015c019152e2ca40d881af165600ac0208b2d008a0a5c016876b1379011659582bd2106232a020c2bd0012253c455810b0e321c7c3468635046e08f2015cb2d16560af4004802b0fa6269448d82cd02d21afc398829506ca3d2470a816f0806097432f82370dba0fd409291a680572cac0b48b2b057a002414b82cb115500660158041165e00ac0208a65001226845958b2d069a062c00c871a80531c6c38c86b11b7a00a46d8404196560d3407983250022494c0c880e2805700ac0c380108057011459582bd09c20024596834d008207440c589a512362e1c015871b0e321ac47a1902f068d01165958b2d00123cdc4c8827914cd01065958b2d019206bc0f0908314c500562678014807f14d429e825680731a6434d8db90d7a040c70a40358732014a018c7230d161c64358836506c61eec1a0402f815a0092015ca6903a22992014c5350399007630b80108037149c36540178b7a36f47a190830c66150401982430da9004e056816f0049000e001801b07b6006c001806119c2180c2fd85b50b72414c00983b9076e00744858c1f16c1004e0098ce50036000c00980170bf618042c0806119c216d4014802b01dd00a667085950036000c014805d0b3600bc23b80610026005c2fd86010b0216642da84a51bae14745db848919421dcc66e402f99c2006c001802900c216e47a985b516c22e9c246402b994215b466e401b9966000c00d80bb0053338430185fb0c0200d200ec0130b32165486f401ba2c2004c00b85fb0c0216042db8ce519423374666856d09f5004e0018cb3041e01e467080130006005c30185b50c0216e400d802904d200c4022805f003a2d84837802f226a3c44246401d8026000c30185b900be32cc10486c501a600748298f530072180400b82690b2a16742da812b12a63c4418e802f0e2a35643ee40298b6a00a400d88650006180c2fd8601007e057c02e8c5d024a30b200dc01b002732cc00186030bf61804015813f007e32cc001804d0c02005c301804704d202c403680130bf6116c0208cbc809b083c0014047800603140018cb3005604fc0099154805700ac009c0291966000c00b85990c0616d430085b901720504107813b00c6024401b801304d200c410a802f050a08e428d81708063180430185fb007d00a66598003002e180c2fd86010b7200a40a0820f009a00c409d803704d22ffc6508c6d007e09240234031800632cc0148141009a00c402a8ce10bf612dc0a3405587b6000a026d237006232cc00186030bf61804008848d009a02ec01a404d80060f6c24640318a6a127479280170c06180465980030052083c05c8f1104c205046708031009312244034047900e03a4458402980f232cc001802900a600ac09f8485182100ae00186030b7206b2014ccb3000600a409c813f050100a601580030c0617ec300802900ba00fa014ccb30006005c2ca859d018646fc035401b80c2000e001801b0052012200dcce117ce000c00d80468093000c023c01722e900a621480108007005c01482170006011c02985b707be012488a40478b6e0f2c023915d0006011c5ef83cd17c5011e001804d008e332466c404d87a60f3c1e591611995011e2db804c8053000c0148cdc8063005c6508c6d04863242014c055002e00c40148daf060e3302014c055002e000c5f38c9b006232846368c9100520f2c0b38c7b19ca336c6694029806201545f380170b3218046508c6d005233941448e3e806300c40018be70a0e3374672804718da01561018cb2808f16dc01483cb079e45aa014c02921f2191c33683fc8063005c650402f802e021c5f88beb04862fb2001c003008e108c008400399c200c45f380470796) (ReplayFast.packedGroup 6 0x4a2203cc1af1d5625b416981c903b601e2023c49d0046011c0fa40918046042c391868b0e2e36e4714836506c60bf46de406380ce008c024809100c6042c38c86eb1d6a0e5c1cd8e690b7a1c5c6dc86a308b2066c168809f19022a8204fc10b0e461a2c38b8db91c520d941b18dbd1e52100c056816f04e21efc158406386a60024031409196a2042c38c86eb0d363ad422f825100df00244cb404782161c7c31a828d008e15c2033c00b00460d4c29780910021018e08587190d621a6c52a8991153e045c5a8404d892a002a011c0230093019c07940238092008c03780108093450c46c8023002201bc024810b0e321ac4391868b009a235434d825101ce1bac04f8ee5037206cc3b882c5014e055c3348062814f0d940b58342814b0a4c1b1409f898e117c271404d80460044024810b0e321a6c35887171b72017446880b3119e012c02688cc80bb24ec08b8e2902ee17fc1c4404980920044011806f0076143477281b30bc6429c31987190e2e1c8c056869b0d6236e417b82e1120a3bcc6de816f080609c402e88b30eb246f202ec1e3012e2342024c5bd0b86230a011c0a5119202a405280a7002201240858717001202c434d86eb00ba02ac0118251127e117c75a405d815201240858717014e029400480b10dd610a4029809f07323ad402e40b191ce231445188e10b7a0712055c0ab11610296054801118fa0292053c0a7002102ae01188a2814f17c429388090a1a012408580a9013e31f446c88c900bb1a6c2b5805c809302a427085df000a00ec008907d085217c429380f70c2e0ba44048359013e31f405387171b7236240248c49096d029e30b8429014e3dfc3c691188153138438c872f0216001401d801120fa10a407b86171fa6029c25b8f7f093a183444840a78216417a052c009013f25b44cb85bd013e091c76281a50342263a04fc429004501be037810b0e461a2c0048993114e3f1c4b6406f8bbe01bc174848a80df002401d899300de229c38f87170e46002c31a8db90d16027c2fe80a51f8e44344ad89470052263a052c97b00fa256204fc18520ca12ec20c849d1b66251c70a897a804724ec7b78ef2804305540108022812f002c2e18f0b05f60d8400686b30d7e1cc474f8db106ca38a4938814f043e05dc24e8535092e00442d692090a3e17f4302816480fb0bec006850d00fa4434052809f029e02a4714849d092e16b428680a70a6a025c88680a91c52127416480110b863f6c05540978b86025c6d840ab8a1a087c35c851f1c7217f463740a98b861cbc39887370d621aa4345923a814f0b2488685c30c1641241d7872f0d723c8a052c07d0b86178c38b87231b72078c050c00912bd027e2e18e9f012f3c2c359407d8b86296c0048fdb0bc6429c482871902ee0d4c0ef899680df178c38d85c313ed010674381850021007e00f81a7021214c40208c8d00de3ba40648259198501be0e9801fa4a60d3489e818b055a356419d861b02b2002400f8005074606b40c485e9012e01bc12f807d02f6062c30d814a803f45c424e818b0c360564004913d003e3bcc0798a19111626a46db800b1a622d9a00fc18b0c3605641a6913d00120ab404f859f00de356412f804124a6072c19d88650142007c80b864c8143494c19d8b2a813f0f6c1bb409d9702381a04dc22d21e101be1a9806f0d9102660db828a8007000c0f74097800646c2048c0030229022e00181a8810f000c89d407b8006158203cc00323dd01de0018ebe80eb000c6f6406f8006096a035c0030b65018607d828680671b344fb400580a600cc0028399090a0e8c1ac8d9a80670014029806100122a6c08e80330ef225444d484851f0635dc3958e370e4605bc201868b06c602b413882d6806701ac08e8485001a143402287190e2e1c8c34d86b10d4a1a2c94b8f5b00660b840368a1911722702036c36506c602b42e182871fb20c0c0b6826f021a29ec6dd80150e5501ae00682410a560d4c24280450e321c5c391869b0d6236e4352868b252e0d8c0d7828d04c2087c3e789c10f2e29ec03781e31fb21cac0f482f280c30014029848500ae017e004898c80af016402b824100aa0114391868b0e2e1a946dc88190e8620fc70a81e31fb20d8c13782f280af016402287230d161c5c6dc805510321d0c3fe883f1c2a0d8c71b8d7702de0a54147801588060b5a002c053000a005402b405994323894445405781e6217424280f300ab011438c869b24c1011670c87fa8083000c83f40159c5a0042002c00501e62632005c00b191a005454b402b859202fa00ac00913120054068800a802b004400a89e90016184c42c802b165900c6161869c805b32e458b402b807240c200cc0ad05a90056801800b965a00ac00c8b2b001600342868031005a090400a805f0e3500b6018802d14ca010402a402d80aa00c402b8045008200b202bc0311656006415e8ab480ab00c459580190016003401580151229011659585bd0056420c7a28633035e07b2018c00300562cac00c800b001a149c2f885bd00221584404803111ba1d7c46588ab00ae068448b4031800601140158b2b0032002c00685f10a4e00444048055129e0b244b885610a1a15ac0d089a31efe00c47ca4055a2862caa022cb2b0032002c006802b002217c429388090c2e26f4518896100723dea005cb2b008a))) (q (q (ReplayFast.packedGroup 6 0x3c24002403f80360102015c1771db1005e00d80410036024c010806300aa010c16f80270b92012c00b802b0f5e41240028045043e14a401f40638086006c010809300ce010402a83530022009c01d806301ca03a4073805d030a47b40ef814f0d4e1af439780d70136019485e80a51c2a0a6c29f808080c717241a9824104a2326434c81771b721a9427c818f1dea46ba00dc0110012012400d80630d3e1a643378db909f200840e8800500e201ec013804b036e09cc27380450a4e0ad2031c02103a2001475581b700e201ec025401b8086024c00d8061802201c403d401b80c2012c0fb8005002200d4031805d01d23dd434f867700360a343b580208037006c7cc80450a6a40940104061872a06bc7f380610009018e1ca81d104ce025a02fc6850e6e017a019c5310b5a01d480383868053002c7fa800c80470b0c2e48e38803f03a404c40178082010c024806303e60152007d171191a0024042849d011a0c9400f8d590e1201bc0a78017001e00a44d58032802f024469a869900463e7c00b409180ce0b92042d171010a0a9c61c809106bd02161b88e61054e186c04284130a89025e01a800481270024024406980d22e0a00fd171003e024630d80fd1cce0c9463580850952044a00fc61b01fa03940c5834d02c6007c21390cb191a0174062864c811708ec3984087801225d2029c48700a501f624080528017126c005407987d6002a03bc4a5001501d6227800a80e7111c00540718be6002a037c01f05d9017e77a805e80db382c77c4067858a0b0c00b4063809201860db804a80bf377402c4005800a2d0201fc005007d0176002886480b300145a44057800a1f1a02ac00513e9012e0028902809300144ca4047800a2c72022c005169d010e0028aa2808300145a9403b800a1f0a019c00512cd00a60028956804f00145ab4023800a2a2a010c00514b1005e00289c6801f00144da400d892e002a002c00d057a0012006c00d004221740108b43001e16f47138048801b001415e800d01b200140078021090a11ec029804103ba2d6c229850d003e00ec115801714b90036007800d004e00841fa89ec801b00141a98011030a008c006850d023a003c0108027008a1c6438b87230d361ac4352868b1eb6077c07582e1138201b451a402788b6003c0108a511a4a27b200ac0ad04e20052011c005227a0042002c011001600140118027093a011a013cef30051008e014871b0e321a6c002800f004603240d780dc804700a400281d10066009c52a8a570c36062c0114033805200140e880270066232452b871b0e3e18d402182972002403c29a8fbd14f900ce38d87171b7216f451c8c811475009e014871b0e321a6c01380048053001401480c9035e00cc007402994b6001408587190d36009e13e800e800b009c00780210052012c00280570912208c40c8097107d001602580270052003428680050022003c010907d00aa270450b801713a501560088027000a0614025800f0e363bbc38b80e50d4a0184140404b804e008401480050022003c02c8a19158e41f45d8807d001500a601380110052356438489b70672008400780e31a62454402a885c80530044013800500420adc15382ed021e2c8a013c011238e00a4013804980422942013c00f0022009c08587190d361c5c6dc86b100b900ee010907d20f22d92014c0211535003e00489970016004401d80090052264c024849d094a3cf4025899100be14d485c8c3b07da018c007898e80c700ec8be90b90192493487d8131030e0af400485df1bce024c632806305d2203c6ca4063830a476a02fc03b002200a4024849d1e49012e29c8f24809300244c9804713223ca40ee848922e2111c4068c370019011e0988149038e032201dc00900422632014c0210022074402f402780422d0a011c71b0e2e36e438f86351f8207547f140218042008c01d80110be201ec28680f30482009c83589f316aa1efc55085e30e321c5c3918dbd1de61ac4352868b0806295c74f90e706ca36c41b1816b0339009e01080f3004e27345528023007614ac516910d00522a72013c021004600ec29583530a1a090401389f70b86178c38c87170e461bac35886a50d16296c8d792252291009e38d87230d161c5c3528db90e321ac40108023007649c47798535093a479c013836506c605dc146807313d1009e010910d0b7a008c01d850d0482078c8d780a08043011c03380230a5601c42f885df0092008408587190d36018c52b804b14a60d4c01382c105a60b6416d895f05ca03a400580e5104606f40454027801617c452b804b14a613542ec806b00460d4c295807102161c5c6dc85df089e021c226861d004e475c037839100ea14d48f3920923d608c40a2407580463edc1468e7503e901be5fd8fe90931009e26a80770be21764035849317f638bc01340638042296a023c10b00ce008438b8db914b629540598a568043008c03185f10a56008403a80108043018c033810b0e321a6c0118047165a0044010886709120a74037402186a6000c29580711d6206144cb825101ca33c40b18d17045e01fc010404780ce018c011852b00e2042c38b8db90e3e18d438c86b10d360044005809115420d4c0258a9d0bb2135403c8ea1008e087c11882331dce14d45fd83eb07d2307c04f896d04a240bc60b409f85a6) (ReplayFast.packedGroup 6 0x1e0178001002e14f400381c30a86288429a90fb1e12087c0d78f47138900be00080170a7a001c2a18a21142e00bc45f8079141900be00084c3002e14f400381c3005200bc40e40078012150c27a8535003a00c40038990806314d403d81f7002e00a400085430062206c50a8cdf117a00be0748fa2800f149c0034001801200bc00085430a7a14d44c880470a4e00fc7b88084807f00bc000853d008e150c4c880318a4e007427a8535000f001c2bd402f807600040048029101a00bc29e8031133a0044082807d00d208ec24e86bf06ca05dc0434031800200240178543132213d400e852709b900be00085430012264429e8535005200ec01180258a4e3dc4008402385f620344ce810508fa1fca009c0211a79003622b845505f20b92000c001001a00c426182c30b8a458c5f7869908be3822006c02300a2003400084c30586153429e854f0b8a004c85e80ab005e1af4387846700760252011c0010586153c01f8df700461a9c354869b0d7e3de40128362807f000426182c30b8a0bfc353870f006310f401e400da03e0002003c40718f60f0c1c7851c8003001c00085350a7a01542a180630a4e016c0068031007b017401dc027002100c627a84630125003602a85271ee20132003c0010a7a150c0fb80450a6a43ec10f80070d3213e46d8803a800f03fc7bc40018a8614f40038029001a0b0c34c8dfd0d4a00046fb400d83ee3de40d78f092062224a000c5c50a9e1534000805109ee079c00690bd0d7e1cc41b283631c2a0a540b782c30062382401f86988063047c16b400d85861a9c31c86a90d361c3c39b86bf1ef238240658e1506ca0d8c0da816f052a097415886610886128a003c0010586150c29e8535001a37dc35480070d7e29dc53a8363003a149c8e0400d858615342a785c509ee003435986b11bfa1aa435e90bd06ca0db401e400d8b8a153c2a6800100a213dc01880290082208c6d8800d04863b72020c5c50a9e1534000805109ee00c416185430a7a14d40508e15001a29dc53a8041003a149c8e0809c801b12741618e9f1ada053c35e870f08760032020ca7700ea2972018c2c305c600c436e90270f321a640b78295007f18bc23382d4807b0b0c35986850d6237f435b87370d7a38240658e1506ca028c1b140078d4e1aa434d86b10d7e00f2000c5430a7a14d4000800700aa01ec020400783ee011478f803e80030b0c29e854f0b8a01ac0278001000e020c18186dd0d5206fc35f86750d2e0d8a035c5350a7a150c05380a500d60b0c2a6854f0b8a004c6fb90bd09ee03ec055849d005e1af4387843b08ed00be1b2802f06c5029e16185430a9a14f42a785c50a6a029c05440ab9f4200bc76e40a783ee00a403d87fd0eca029a054c029015202ac78f88030eda029a055c0290fc2029c44340a98052224c3f280a78026381a052c0a516de243478f8b64814b07dc03d8908812b017416185430a7a14d404a83630d7a1a6c17280a701d20292053c02901d221c204ac54d00ba171480f854f0a7a029c0288013217a00bc7d082c306ca1af434d82e509861c3c04a8030805f05b401740138c721aa439b86bf0c1a0d940098362814f130c16185c505fe1aac33984fe814b07dc00e805d0052002403d880d10de21ac3fc8527036e15f4146879881430b0c39787310e6e1a6c354868b025e0b92039cf1700e5027e1048072813708440394099841e01ca04bcd671a3e35740768d84805300a403940958806119c0ba80cb0dd606e40d98e7909460e040a886e0811f07a413883ae804b130c04b81b3037202b404a81b705861724012805106060bc435384570e1d0096056809702de0b0c012808f1dea197c397873102fe1a6c354841c812b05bc16185c908063d2439787310d361c3c3548e09217a047c04a409789860b0c2e490271c2a2e0c70b8fa1036606e4397816d015a1a6c704836d012b031c1f940158062409c36e8e0d0f3205bc027801481270f1c04a817c812313cc1e3408780de12ea039c0730021019e033807100de0042002c005010d000e1758002811b0a840014085800a25ca040d1f7000501fe135800280f73acc0014079a24a000a03bccb9000501d670d800280e717bc00140719c06000a037c613000501ae2e9800280cf17440014063800a2b0202fc005139901760028a9480b700143d54059800a25b202bc005153901560028ac2809b001455c404b800a20e2024c005107d011e0028978808b00145674043800a251a020c00511bd00fe00288e28077001451d4033800609ac088402d800632ec0164029867a000a013ccbb0005008600283588037000c65c80950856355a00bd0030005003e2e285c7162d002e123898c8007000c002c00f0021000e0138009000a01142f880430082006c01f80170092008402b804b06a614ac001861d006605dc0ef86bd0e5e0d8c77a828d00b2176426a800b00b601dc03982a5009a01ac03f80792131002e023910b0b8e39ea002c043008200fc29c800b000a1314024802100960b141a98e5f044e00440148033a1e632640a780e501d247b402e40298076131429c817703be1af439783631902183c14d85c702de0b541fd83ff0a21002e01f850d0082012401080570096017c878814f0a6200cc0148f4100150106021803f052e024c01082c50ed602fc0d781b7008a)) (q (ReplayFast.packedGroup 5 0x2c00f80150046009401d8b66804b002c00f8023003600f2011c5cd058610f4082802e803f005c00a89ed002e002c00f81b713ee17140008f3b1375007e002801f002e00447fc88b6803f001400b8029001600d400f8061116d007e00f8812801b40c436b8035001a118200dc0012401002e00281f70036002c1d18029101a014c00b80211b35006e008800500ea00a4406801700b2006c03b84291ff2001c0018f4d1a9615dc8f881111e2205dc04c80c51a0e227c450821b115100560fb8005805200144338023004e0014004880d005a005c01281af002a1fbc14b876b1045009600b8005004a009c011802d1e1221843fb904d102500b601280112282169c0404027800a012a012c023000a0024406801700960044013886710ba204c42b873f0586172421e80d71f661c3c3fb84c500f22182011c863000b002400280e900450016011845b0009004e23e805c800b009417d802100220474002802505f600ec08c81771a7a0414019899f133a1bb401640058076004401282fb0046039408e8031000a01bc2a94005800a0044013811d004a0bec08c810500a60bec00940058022009c0298005023a009417d802301ca267c4ce803902320474326809b0132027c01b8021012d00e602e82fb023a08fc4548353035a00c608c864c800b04740088027004a0bec08c8067000a267c08280911a7d00160128011004e019c01f8031000207f40028079007100c60338177006241140024031823a0bec08c817700621bb402e4031820a00c201fc9b3135a26740008105011637ca012c0171295008e01280170012252c0088027001200940118991132e002400b894d130e11f4082899301163202011c01100f2008a019c009002e010c082805c804700240128059004a005c4a58033004a008c0088077007300e414b88a6807302bc4c74033804a265a018c4f5000237bc6a240238022005c0128027023a002401181c2804b005c018802500bd00c60088017006200e401289bb006622da018c079007200c4012803f08fa005c4f8853900ee157c6d5403f8076009400b89e68073009400b89f2806739dc7e34031804a005c4fb40258586009401d805d020a173c21e847d005f31c404440259c121a6434d86a50d7a00bc018802f08fa0092018c179217900be70486a10cfa1a6435282c30022009c01784610b1210f41818b1f0033382434d86bd0d321a946dc90bd01f238547a48101080609dc1b1801906c900be22a801100de382434c86d9007201c42dd8025020a11b2012c011004e2c7a003c01d1ee210a47b68073006500060008543002e27c429a8007004a005c000853d13e5) (ReplayFast.packedGroup 4 0x120034033800100162d2c008800500ea10a40078003000e47c429a802a80030024000400b8012005403380170052002c00680010032006c3ef88830026284a00dc3a3006a00a400080211b36014c42f401381d2004a00cc0011695004e09b8018801b0044000807700ad00060098001003e002c00680130002002c00f803501e20014014808d00210036074805305860032000c01f000a0074005807f00020174012801b163d000601180130986002c00f847d087a00040028029004e002a011c013003e002c0118005004a10f42618001087a00a4013c71305de201a000c00120724142012c01d00fe00a442b4023800a007403f8013003e1734005802300ba006c81886990d4a007403f82c3002e00a41808b631ff2000c7cd852714c201b45b84013803e001400e80150052002c012807f0026009c0118b6700360172013c5cd0586222c024874310d600047c58f49075e023c21e872f0e621cdc0f390390d361aa4356868b09963824083836508d203ac07380ad093e0ac2009c2c3000a004c445804910d6033c43b86bb20ed004e009801b08fa2d9a012c02700a60092013c00b003e0b0c00a8029111601240008e0d1f163d241d781af051a1cbc39b81e50d361a2c10b8e0906ca00dc072817702c2053c0328822804b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25926 : (runProg 6 (evenMask 217) (s25926,get4 s25926 0) p25926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h52 h64 h78 h79 h84 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have good : Claims4 f s25926 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4780,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z997 84),(R Z5480 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),(R (R Z6096 u52 52) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z296 u102 102),(R (R Z4888 u48 48) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5580 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2251,(R (R Z6444 u52 52) u116 116),Z2251,Z2251⟩,Z3505⟩,⟨⟨Z499,(R (R Z5265 u38 38) u102 102),Z499,Z499⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5691 u48 48),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u99 Z2651 99),(R (R Z6861 u52 52) u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3824⟩,⟨⟨(R u78 Z795 78),(R Z5356 u48 48),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1668 1),(R Z5828 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2928,(R (R (R Z7695 u28 28) u52 52) u116 116),Z2928,Z2928⟩,(R Z4341 u48 48)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4812 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,Z5503,Z1025,Z1025⟩,⟨(R Z2055 u48 48),(R Z6196 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3318⟩,⟨⟨(R u7 Z335 7),(R Z5194 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R (R Z5605 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2420,(R (R Z6526 u52 52) u116 116),Z2420,Z2420⟩,Z3569⟩,⟨⟨Z548,(R Z5294 u48 48),Z548,Z548⟩,⟨(R u84 Z1422 84),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2769,(R (R Z7025 u52 52) u116 116),Z2769,Z2769⟩,Z3863⟩,⟨⟨(R u65 Z840 65),(R Z5391 u45 45),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R Z5850 u48 48),Z1754,Z1754⟩,⟨(R u121 Z2955 121),(R (R (R Z7796 u31 31) u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z5521 u38 38) u93 93) u102 102),Z1076,Z1076⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6276,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,Z3353⟩,⟨⟨(R u71 Z370 71),Z5220,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z5639,Z1235,Z1235⟩,⟨Z2507,(R (R (R Z6594 u31 31) u52 52) u116 116),Z2507,Z2507⟩,Z3617⟩,⟨⟨Z589,Z5310,Z589,Z589⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z5741 u38 38) u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2834,(R (R Z7285 u52 52) u116 116),Z2834,Z2834⟩,(R (R Z4008 u38 38) u102 102)⟩,⟨⟨Z889,(R Z5425 u93 93),Z889,Z889⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5871 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u57 Z3021 57),(R (R Z4543 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4855 u38 38) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1124,(R (R Z5558 u93 93) u127 127),Z1124,Z1124⟩,⟨(R (R u42 Z2160 42) u58 58),Z6354,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3427⟩,⟨⟨(R u65 Z430 65),Z5243,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1296,(R (R Z5657 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2560,(R (R (R Z6694 u52 52) u108 108) u116 116),Z2560,Z2560⟩,Z3752⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5332 u45 45) u93 93),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1606,(R Z5800 u48 48),Z1606,Z1606⟩,⟨(R Z2873 u127 127),(R (R Z7566 u52 52) u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R Z4225 u48 48)⟩,⟨⟨Z910,Z5449,Z910,Z910⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1004 84),(R Z5488 u48 48),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2012 71),Z6112,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4892,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5585 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u42 Z2258 42),(R Z6460 u31 31),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3522⟩,⟨⟨Z514,Z5279,Z514,Z514⟩,⟨Z1373,Z5699,Z1373,Z1373⟩,⟨(R u99 Z2659 99),(R Z6955 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3829⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1695 65),(R Z5833 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2940 57),(R (R (R Z7737 u28 28) u31 31) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4357⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4819 u48 48) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5508 u127 127),Z1044,Z1044⟩,⟨Z2073,(R Z6220 u108 108),Z2073,Z2073⟩,Z3322⟩,⟨⟨(R u7 Z340 7),Z5199,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),Z5619,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2432,(R Z6540 u28 28),Z2432,Z2432⟩,Z3575⟩,⟨⟨Z557,Z5298,Z557,Z557⟩,⟨Z1427,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1427,Z1427⟩,⟨(R u126 Z2803 126),(R (R Z7080 u52 52) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3875⟩,⟨⟨(R u65 Z854 65),(R Z5407 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5854,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2959 121),(R (R (R Z7844 u52 52) u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4436⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4838 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5531 u93 93) u127 127),Z1088,Z1088⟩,⟨(R u121 Z2123 121),Z6292,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5643,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2518 57),Z6610,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨(R Z596 u108 108),Z5315,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1539 126),(R (R Z5745 u38 38) u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2839,Z7428,Z2839,Z2839⟩,Z4032⟩,⟨⟨Z895,(R (R Z5430 u93 93) u127 127),Z895,Z895⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5968,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u57 Z3031 57),(R Z4596 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4869 u48 48),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1128,(R (R Z5563 u45 45) u93 93),Z1128,Z1128⟩,⟨(R Z2210 u35 35),Z6370,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3446⟩,⟨⟨(R u42 Z456 42),(R (R Z5247 u38 38) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1316,(R (R Z5661 u38 38) u102 102),Z1316,Z1316⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6739 u31 31),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3775⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5339 u93 93) u127 127),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5807,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2877 u127 127),(R (R (R Z7628 u52 52) u108 108) u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4239⟩,⟨⟨Z935,(R (R (R Z5456 u38 38) u45 45) u102 102),Z935,Z935⟩,⟨Z1911,Z6032,Z1911,Z1911⟩,(R (R Z3118 u108 108) u116 116),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1013 84),(R (R Z5493 u48 48) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),(R Z6154 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z318 71),(R Z4897 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1186,(R Z5591 u48 48),Z1186,Z1186⟩,⟨Z2336,(R (R Z6486 u52 52) u116 116),Z2336,Z2336⟩,Z3531⟩,⟨⟨Z535,(R Z5284 u127 127),Z535,Z535⟩,⟨Z1385,(R Z5706 u127 127),Z1385,Z1385⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6978 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3837⟩,⟨⟨Z804,(R (R Z5369 u38 38) u102 102),Z804,Z804⟩,⟨(R u65 Z1703 65),(R Z5838 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4380 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4823 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1053,(R (R Z5513 u45 45) u93 93),Z1053,Z1053⟩,⟨(R Z2077 u102 102),Z6236,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3326⟩,⟨⟨(R u71 Z361 71),(R Z5207 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1221 84),Z5623,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6560 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3591⟩,⟨⟨Z573,(R Z5302 u127 127),Z573,Z573⟩,⟨Z1432,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1432,Z1432⟩,⟨(R u126 Z2816 126),(R Z7137 u31 31),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3883⟩,⟨⟨Z871,(R Z5414 u127 127),Z871,Z871⟩,⟨(R u99 Z1793 99),(R Z5861 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u121 Z2963 121),Z4492⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4846,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5536 u38 38) u93 93) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2131 u106 106),(R Z6316 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3384⟩,⟨⟨(R u1 Z404 1),(R Z5232 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1254 57),Z5648,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2541 121),Z6664,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R Z620 u14 14),Z5321,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2848,(R Z7508 u108 108),Z2848,Z2848⟩,Z4039⟩,⟨⟨(R u84 Z902 84),(R Z5436 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1833,Z5984,Z1833,Z1833⟩,(R u121 Z3046 121),(R Z4636 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5570 u48 48) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 Z2230 99),Z6404,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3472⟩,⟨⟨(R u78 Z472 78),Z5256,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1336,Z5677,Z1336,Z1336⟩,⟨Z2611,(R Z6783 u28 28),Z2611,Z2611⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R Z5344 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5813 u127 127),Z1649,Z1649⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7641 u52 52) u116 116),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4249 u127 127)⟩,⟨⟨Z943,(R (R Z5460 u38 38) u102 102),Z943,Z943⟩,⟨(R Z1921 u102 102),Z6058,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4770 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4807,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5498 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2030,Z6174,Z2030,Z2030⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z326 71),Z4901,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1198,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1198,Z1198⟩,⟨(R Z2345 u110 110),Z6512,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3563⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5288 u45 45),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1391,(R (R Z5721 u38 38) u102 102),Z1391,Z1391⟩,⟨Z2758,(R (R Z6990 u52 52) u116 116),Z2758,Z2758⟩,Z3859⟩,⟨⟨(R u1 Z817 1),(R Z5383 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u42 Z1726 42),(R Z5844 u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 Z2951 121),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4405 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4827 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1072,(R Z5517 u93 93),Z1072,Z1072⟩,⟨(R Z2082 u102 102),Z6252,(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3339⟩,⟨⟨(R u71 Z365 71),Z5216,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1226 84),(R Z5632 u48 48),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6580 u31 31),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3613⟩,⟨⟨Z580,(R Z5306 u127 127),Z580,Z580⟩,⟨(R u84 Z1437 84),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2827,(R (R Z7253 u28 28) u108 108),Z2827,Z2827⟩,Z3983⟩,⟨⟨Z884,(R Z5419 u93 93),Z884,Z884⟩,⟨(R u99 Z1799 99),(R Z5867 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4851 u38 38) u45 45) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1114,Z1114⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z6336 u108 108),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,Z3412⟩,⟨⟨(R u65 Z422 65),(R (R Z5236 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5652 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2548 121),(R Z6674 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u78 Z679 78),(R Z5326 u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5792 u45 45),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2858,(R (R Z7520 u52 52) u116 116),Z2858,Z2858⟩,Z4193⟩,⟨⟨(R u84 Z906 84),Z5440,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1848 99),Z5998,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z3059 121),(R Z4665 u48 48)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4884 u48 48),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1158 71),(R Z5575 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2244 42),Z6428,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3498⟩,⟨⟨(R Z490 u106 106),(R (R (R Z5261 u38 38) u48 48) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1340,(R Z5687 u48 48),Z1340,Z1340⟩,⟨Z2631,(R (R Z6844 u28 28) u108 108),Z2631,Z2631⟩,Z3805⟩,⟨⟨Z764,Z5349,Z764,Z764⟩,⟨Z1656,(R (R Z5820 u45 45) u48 48),Z1656,Z1656⟩,⟨Z2914,Z7661,Z2914,Z2914⟩,Z4289⟩,⟨⟨(R u84 Z950 84),Z5475,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3199 126),Z4775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4781,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z998 84),(R (R Z5481 u45 45) u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z303 7),Z4889,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),(R Z5581 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2252,Z6450,Z2252,Z2252⟩,Z3517⟩,⟨⟨Z500,(R (R Z5266 u38 38) u102 102),Z500,Z500⟩,⟨(R Z1365 u28 28),(R (R Z5692 u48 48) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u99 Z2655 99),(R (R Z6876 u52 52) u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3826⟩,⟨⟨(R u78 Z796 78),Z5358,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5829 u45 45),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2929 u116 116),(R (R Z7701 u31 31) u108 108),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4345⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z4815 u38 38) u93 93) u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1027,(R Z5505 u127 127),Z1027,Z1027⟩,⟨Z2061,(R Z6200 u31 31),Z2061,Z2061⟩,Z3319⟩,⟨⟨(R u7 Z337 7),Z5195,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R (R Z5606 u38 38) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6528 u52 52) u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3570⟩,⟨⟨Z551,(R Z5295 u48 48),Z551,Z551⟩,⟨Z1423,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1423,Z1423⟩,⟨Z2770,(R (R (R Z7032 u52 52) u108 108) u116 116),Z2770,Z2770⟩,Z3864⟩,⟨⟨(R u65 Z843 65),(R Z5392 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5851 u48 48) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u121 Z2956 121),(R (R Z7810 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4834,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R Z5525 u48 48) u93 93),Z1077,Z1077⟩,⟨(R u57 Z2097 57),Z6284,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3355⟩,⟨⟨Z386,(R Z5221 u127 127),Z386,Z386⟩,⟨(R u57 Z1239 57),Z5640,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2509 57),(R (R (R Z6596 u31 31) u52 52) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨Z593,(R Z5311 u127 127),Z593,Z593⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z5742 u38 38) u102 102) u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2836,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2836,Z2836⟩,Z4025⟩,⟨⟨(R u84 Z891 84),(R Z5427 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5872 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u57 Z3022 57),(R (R Z4545 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4856 u38 38) u102 102),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1125,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1125,Z1125⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R u65 Z431 65),Z5244,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5658 u38 38) u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z6696 u52 52) u108 108) u116 116),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3754⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5336 u93 93),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5801 u48 48) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2874,(R (R (R Z7595 u28 28) u52 52) u116 116),Z2874,Z2874⟩,(R Z4227 u48 48)⟩,⟨⟨Z915,Z5451,Z915,Z915⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6014 u108 108),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),(R Z5490 u48 48),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2013 71),(R Z6132 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z4893 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2262,Z6472,Z2262,Z2262⟩,Z3527⟩,⟨⟨Z515,Z5281,Z515,Z515⟩,⟨Z1375,(R Z5701 u127 127),Z1375,Z1375⟩,⟨(R Z2661 u116 116),(R (R Z6957 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3830⟩,⟨⟨(R u78 Z800 78),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5834 u45 45) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2941 57),(R (R Z7738 u28 28) u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4359⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4820 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5509 u93 93),Z1046,Z1046⟩,⟨Z2074,Z6224,Z2074,Z2074⟩,Z3323⟩,⟨⟨(R u7 Z341 7),(R Z5200 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1217,Z5620,Z1217,Z1217⟩,⟨Z2438,(R Z6548 u28 28),Z2438,Z2438⟩,Z3577⟩,⟨⟨Z561,Z5299,Z561,Z561⟩,⟨(R u84 Z1428 84),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2807 126),Z7112,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3880⟩,⟨⟨(R u65 Z856 65),Z5408,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5857,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 Z2960 121),(R (R (R Z7851 u52 52) u108 108) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4448⟩⟩,⟨⟨⟨Z87,Z4840,Z87,Z87⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5533 u38 38) u93 93) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6304,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨(R u1 Z396 1),(R (R Z5227 u45 45) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1250 57),Z5644,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2521 57),(R Z6614 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩,⟨⟨(R Z597 u108 108),(R (R Z5316 u38 38) u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1541 126),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2840,(R (R Z7449 u28 28) u108 108),Z2840,Z2840⟩,Z4033⟩,⟨⟨Z897,Z5431,Z897,Z897⟩,⟨Z1818,Z5970,Z1818,Z1818⟩,(R u57 Z3032 57),(R Z4620 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4870,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R (R Z5566 u48 48) u93 93),Z1129,Z1129⟩,⟨Z2212,Z6392,Z2212,Z2212⟩,Z3447⟩,⟨⟨(R u42 Z460 42),Z5249,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1317,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1317,Z1317⟩,⟨(R Z2607 u116 116),(R (R Z6746 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩,⟨⟨(R u7 Z707 7),Z5340,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,Z5809,Z1637,Z1637⟩,⟨Z2878,(R Z7633 u28 28),Z2878,Z2878⟩,Z4240⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5457 u38 38) u48 48) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1914,Z6046,Z1914,Z1914⟩,(R Z3120 u108 108),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4802 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1017 84),Z5494,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z6162 u52 52) u116 116),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z321 71),Z4898,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,(R Z5597 u127 127),Z1191,Z1191⟩,⟨Z2339,(R (R Z6488 u52 52) u116 116),Z2339,Z2339⟩,Z3545⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z5285 u45 45) u48 48),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1388,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1388,Z1388⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6980 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3839⟩,⟨⟨(R Z809 u79 79),(R (R Z5370 u38 38) u102 102),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1704 65),(R Z5839 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7761 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4393 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4824 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1056,(R (R Z5514 u48 48) u93 93),Z1056,Z1056⟩,⟨(R Z2078 u102 102),Z6240,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3333⟩,⟨⟨(R u71 Z362 71),(R Z5208 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1222,(R Z5624 u127 127),Z1222,Z1222⟩,⟨Z2489,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2489,Z2489⟩,Z3593⟩,⟨⟨Z574,Z5303,Z574,Z574⟩,⟨Z1433,(R (R (R Z5734 u38 38) u48 48) u102 102),Z1433,Z1433⟩,⟨(R Z2821 u102 102),(R (R Z7141 u31 31) u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3884⟩,⟨⟨Z873,(R Z5416 u127 127),Z873,Z873⟩,⟨(R u99 Z1794 99),Z5864,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u121 Z2964 121),Z4500⟩⟩,⟨⟨⟨Z141,Z4847,Z141,Z141⟩,⟨Z1103,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1103,Z1103⟩,⟨(R u42 Z2138 42),Z6328,(R u42 Z2138 42),(R u42 Z2138 42)⟩,Z3385⟩,⟨⟨(R u65 Z415 65),(R Z5233 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R Z5649 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2542 121),(R (R Z6666 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z5323,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5750 u38 38) u102 102),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2852,(R (R Z7510 u52 52) u116 116),Z2852,Z2852⟩,Z4041⟩,⟨⟨(R u84 Z903 84),Z5437,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,Z5988,Z1836,Z1836⟩,(R u121 Z3047 121),(R Z4637 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5571 u48 48) u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2232 99),Z6408,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3489⟩,⟨⟨(R u78 Z477 78),(R Z5257 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1337,Z5678,Z1337,Z1337⟩,⟨(R Z2612 u116 116),(R (R Z6791 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3783⟩,⟨⟨(R u7 Z720 7),(R Z5345 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1653,Z5814,Z1653,Z1653⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7650 u28 28) u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4252 u127 127)⟩,⟨⟨(R u84 Z945 84),(R (R Z5461 u38 38) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1922 u102 102),Z6060,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u126 (R u121 Z3156 121) 126),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4809,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5500,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2036,Z6176,Z2036,Z2036⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z332 71),(R Z4902 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,(R (R Z5602 u38 38) u102 102),Z1202,Z1202⟩,⟨(R Z2346 u110 110),Z6514,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3564⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5289 u45 45),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1392,(R (R Z5722 u38 38) u102 102),Z1392,Z1392⟩,⟨Z2761,(R (R (R Z6999 u28 28) u52 52) u116 116),Z2761,Z2761⟩,Z3860⟩,⟨⟨(R u1 Z819 1),Z5384,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u42 Z1732 42),(R (R Z5846 u48 48) u127 127),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u121 Z2952 121),(R (R Z7772 u31 31) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4407 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u93 93),(R Z5518 u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,Z3341⟩,⟨⟨(R u71 Z367 71),Z5217,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1227 84),(R Z5633 u48 48),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6584 u31 31),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3614⟩,⟨⟨Z583,Z5307,Z583,Z583⟩,⟨(R u84 Z1438 84),(R (R Z5738 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2828,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2828,Z2828⟩,(R Z3995 u93 93)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1803 99),(R Z5868 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,Z3018,(R (R (R Z4528 u38 38) u48 48) u102 102)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1119,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1119,Z1119⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6340,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),Z5238,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5654 u38 38) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2550 121),Z6680,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨(R u78 Z680 78),(R Z5327 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5796 u48 48),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2863,(R (R Z7535 u31 31) u108 108),Z2863,Z2863⟩,(R Z4200 u93 93)⟩,⟨⟨Z907,Z5441,Z907,Z907⟩,⟨(R u99 Z1851 99),Z6000,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u121 Z3060 121),(R Z4667 u48 48)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4885 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u42 Z2245 42),Z6432,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3500⟩,⟨⟨Z493,(R (R Z5262 u38 38) u102 102),Z493,Z493⟩,⟨Z1341,(R Z5688 u48 48),Z1341,Z1341⟩,⟨(R (R Z2634 u35 35) u52 52),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3806⟩,⟨⟨Z775,(R Z5351 u127 127),Z775,Z775⟩,⟨Z1657,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1657,Z1657⟩,⟨(R Z2925 u116 116),(R Z7663 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u84 Z952 84),Z5476,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1986 7),Z6084,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3200 126),(R Z4777 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4782,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),(R Z5485 u45 45),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2007 71),Z6104,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z304 7),Z4890,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R (R Z5583 u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u42 Z2256 42),Z6452,(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3519⟩,⟨⟨Z503,(R (R (R Z5267 u38 38) u102 102) u127 127),Z503,Z503⟩,⟨Z1368,Z5696,Z1368,Z1368⟩,⟨(R u99 Z2656 99),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3827⟩,⟨⟨(R u78 Z797 78),(R Z5362 u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R (R Z5831 u45 45) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2930 u116 116),(R (R (R Z7703 u31 31) u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4817 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5506,Z1032,Z1032⟩,⟨Z2062,Z6212,Z2062,Z2062⟩,Z3320⟩,⟨⟨(R u7 Z338 7),Z5196,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1210,Z1210⟩,⟨Z2428,(R (R Z6534 u28 28) u31 31),Z2428,Z2428⟩,Z3572⟩,⟨⟨Z553,(R Z5296 u48 48),Z553,Z553⟩,⟨(R u84 Z1425 84),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2771,(R Z7044 u31 31),Z2771,Z2771⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5394 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5852 u48 48) u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 Z2957 121),(R (R (R Z7813 u52 52) u108 108) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z5527 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2099 57),(R (R Z6286 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3357⟩,⟨⟨Z387,(R Z5222 u93 93),Z387,Z387⟩,⟨(R u57 Z1242 57),Z5641,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2512 57),(R Z6598 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨(R Z594 u108 108),(R Z5312 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5743 u38 38) u102 102),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2837,(R (R Z7292 u52 52) u116 116),Z2837,Z2837⟩,Z4027⟩,⟨⟨(R u84 Z892 84),(R Z5428 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5962,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u57 Z3029 57),(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4857 u38 38) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1126,(R (R Z5560 u45 45) u93 93),Z1126,Z1126⟩,⟨Z2196,(R Z6364 u28 28),Z2196,Z2196⟩,Z3437⟩,⟨⟨Z440,Z5245,Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5659 u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6710 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5337 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5804,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2875 u127 127),(R (R Z7601 u31 31) u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4229⟩,⟨⟨Z917,(R Z5453 u127 127),Z917,Z917⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6016 u108 108),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4709⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4788 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5491 u48 48),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6136 u31 31),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4895,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R (R Z5587 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2332,Z6476,Z2332,Z2332⟩,Z3528⟩,⟨⟨Z522,Z5282,Z522,Z522⟩,⟨Z1378,Z5702,Z1378,Z1378⟩,⟨Z2719,(R Z6972 u28 28),Z2719,Z2719⟩,Z3833⟩,⟨⟨Z802,(R (R Z5367 u38 38) u102 102),Z802,Z802⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5835 u45 45),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2945 57),(R (R (R (R Z7739 u28 28) u31 31) u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4821 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R (R Z5510 u38 38) u93 93) u102 102),Z1049,Z1049⟩,⟨Z2075,(R (R Z6226 u52 52) u116 116),Z2075,Z2075⟩,Z3324⟩,⟨⟨(R u7 Z342 7),Z5205,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5621,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6552 u28 28),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3579⟩,⟨⟨Z564,Z5300,Z564,Z564⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2809 126),(R Z7119 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3881⟩,⟨⟨Z859,Z5409,Z859,Z859⟩,⟨(R (R Z1764 u102 102) u106 106),Z5858,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u121 Z2961 121),Z4456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4842 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6308,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u1 Z398 1),(R Z5230 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R Z5646 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2535 121),(R (R Z6622 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3666⟩,⟨⟨(R Z598 u108 108),Z5318,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5747 u38 38) u102 102),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2842,(R Z7502 u28 28),Z2842,Z2842⟩,Z4035⟩,⟨⟨Z899,(R (R Z5432 u38 38) u102 102),Z899,Z899⟩,⟨Z1829,Z5972,Z1829,Z1829⟩,(R u57 Z3033 57),(R (R Z4624 u45 45) u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4871,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5568 u48 48) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u35 35),(R (R Z6394 u52 52) u116 116),(R Z2213 u35 35),(R Z2213 u35 35)⟩,Z3469⟩,⟨⟨(R Z461 u14 14),(R Z5251 u48 48),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,(R Z5673 u48 48),Z1322,Z1322⟩,⟨(R Z2608 u116 116),(R Z6754 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3778⟩,⟨⟨(R u7 Z710 7),(R (R Z5341 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5810 u127 127),Z1638,Z1638⟩,⟨Z2888,(R Z7634 u31 31),Z2888,Z2888⟩,Z4241⟩,⟨⟨(R Z940 u20 20),(R (R Z5458 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u102 102),Z6054,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R (R Z3121 u108 108) u116 116),(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4804,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5495,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z6164 u52 52) u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z322 71),Z4899,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,(R (R Z5599 u38 38) u102 102),Z1196,Z1196⟩,⟨(R Z2342 u110 110),(R Z6496 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3546⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5286 u45 45),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1389,(R (R Z5719 u38 38) u102 102),Z1389,Z1389⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6983 u31 31),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3854⟩,⟨⟨Z811,(R (R Z5371 u38 38) u102 102),Z811,Z811⟩,⟨Z1712,(R (R Z5842 u48 48) u127 127),Z1712,Z1712⟩,⟨(R u121 Z2949 121),(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4395 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4825 u93 93) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,(R Z5515 u93 93),Z1062,Z1062⟩,⟨(R Z2079 u102 102),Z6244,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3335⟩,⟨⟨(R u71 Z363 71),Z5210,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5626 u45 45),Z1223,Z1223⟩,⟨Z2500,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2500,Z2500⟩,Z3594⟩,⟨⟨Z575,Z5304,Z575,Z575⟩,⟨(R u84 Z1434 84),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩,Z3885⟩,⟨⟨Z881,(R Z5417 u127 127),Z881,Z881⟩,⟨(R u99 Z1796 99),(R Z5865 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4848 u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1105,(R (R (R Z5538 u38 38) u93 93) u102 102),Z1105,Z1105⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6332,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,Z3386⟩,⟨⟨(R u65 Z418 65),(R (R Z5234 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5650,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2544 121),(R (R Z6668 u52 52) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R u78 Z632 78),Z5324,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1584,(R (R (R Z5751 u38 38) u102 102) u127 127),Z1584,Z1584⟩,⟨Z2854,(R Z7513 u31 31),Z2854,Z2854⟩,Z4043⟩,⟨⟨(R u84 Z904 84),Z5438,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5992 u28 28),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,(R u121 Z3048 121),(R (R Z4648 u45 45) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4875 u127 127),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5573 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2233 99),(R Z6412 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3491⟩,⟨⟨(R u78 Z478 78),(R (R Z5259 u38 38) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1338,(R Z5679 u127 127),Z1338,Z1338⟩,⟨Z2613,Z6823,Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u7 Z723 7),Z5347,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z5815 u127 127),Z1654,Z1654⟩,⟨Z2907,(R (R Z7656 u31 31) u108 108),Z2907,Z2907⟩,(R (R Z4271 u38 38) u102 102)⟩,⟨⟨(R u84 Z947 84),(R (R Z5462 u38 38) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1923,(R Z6064 u28 28),Z1923,Z1923⟩,(R u126 Z3195 126),Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5501,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6188,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R Z3315 u127 127)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4903 u127 127),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R Z1203 u20 20),(R (R Z5603 u38 38) u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,Z3566⟩,⟨⟨Z546,(R (R Z5291 u45 45) u127 127),Z546,Z546⟩,⟨Z1393,(R (R Z5723 u38 38) u102 102),Z1393,Z1393⟩,⟨Z2766,(R (R Z7005 u31 31) u108 108),Z2766,Z2766⟩,Z3861⟩,⟨⟨(R u1 Z823 1),Z5387,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u38 38),(R Z5847 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2953 121),(R (R (R Z7774 u31 31) u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4409 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4831 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u93 93),(R Z5519 u93 93),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6260 u31 31),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,Z3351⟩,⟨⟨(R u71 Z368 71),Z5218,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R Z5636 u48 48),Z1228,Z1228⟩,⟨(R Z2504 u110 110),(R (R Z6586 u31 31) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3615⟩,⟨⟨Z584,Z5308,Z584,Z584⟩,⟨(R u84 Z1440 84),(R (R Z5739 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2830,(R (R Z7261 u31 31) u108 108),Z2830,Z2830⟩,Z3999⟩,⟨⟨(R Z886 u20 20),(R (R Z5423 u45 45) u93 93),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u99 Z1805 99),Z5869,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u57 Z3019 57),(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4853 u38 38) u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1121,(R Z5553 u93 93),Z1121,Z1121⟩,⟨(R u42 Z2151 42),(R (R Z6342 u52 52) u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z3422⟩,⟨⟨(R u65 Z427 65),(R Z5239 u45 45),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R (R (R Z5655 u38 38) u45 45) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2551 121),(R (R Z6682 u52 52) u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩,⟨⟨(R u78 Z683 78),(R Z5328 u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5798 u48 48),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2864,(R (R (R Z7537 u31 31) u52 52) u116 116),Z2864,Z2864⟩,Z4205⟩,⟨⟨Z908,(R Z5442 u127 127),Z908,Z908⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,(R Z3069 u127 127),(R Z4668 u48 48)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4886 u48 48),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R Z5577 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u42 Z2246 42),Z6440,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3501⟩,⟨⟨Z496,(R (R Z5263 u38 38) u102 102),Z496,Z496⟩,⟨Z1355,(R Z5689 u48 48),Z1355,Z1355⟩,⟨(R Z2635 u52 52),(R (R Z6852 u31 31) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3821⟩,⟨⟨(R Z779 u14 14),(R (R Z5352 u38 38) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1658,(R Z5824 u45 45),Z1658,Z1658⟩,⟨(R Z2926 u116 116),(R Z7674 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨Z958,Z5478,Z958,Z958⟩,⟨(R u7 Z1987 7),Z6092,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3201 126),Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4783 u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1001 84),(R (R Z5487 u45 45) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6110,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u7 Z308 7),Z4891,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5584 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u42 Z2257 42),(R Z6456 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3521⟩,⟨⟨Z512,(R Z5278 u48 48),Z512,Z512⟩,⟨Z1372,Z5698,Z1372,Z1372⟩,⟨(R u99 Z2658 99),(R Z6950 u31 31),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3828⟩,⟨⟨(R u78 Z798 78),(R (R Z5364 u38 38) u102 102),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1694 65),(R Z5832 u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2939 57),(R (R (R Z7728 u52 52) u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4349⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4818 u45 45) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R Z5507 u127 127),Z1038,Z1038⟩,⟨Z2064,(R Z6218 u108 108),Z2064,Z2064⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R (R Z5197 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),(R Z5618 u48 48),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2429,(R (R Z6536 u28 28) u31 31),Z2429,Z2429⟩,Z3574⟩,⟨⟨Z555,(R (R Z5297 u48 48) u127 127),Z555,Z555⟩,⟨Z1426,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1426,Z1426⟩,⟨(R u126 Z2800 126),(R (R Z7051 u52 52) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3868⟩,⟨⟨(R u65 Z851 65),Z5405,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5853,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2958 121),(R (R (R Z7838 u52 52) u108 108) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4428 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4836,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5530 u93 93),Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R (R Z6288 u52 52) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3359⟩,⟨⟨(R u1 Z389 1),(R Z5223 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5642 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2515 57),(R Z6600 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3633⟩,⟨⟨(R Z595 u108 108),Z5314,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5744 u38 38) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2838,Z7337,Z2838,Z2838⟩,Z4028⟩,⟨⟨(R u84 Z894 84),(R Z5429 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5964,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u57 Z3030 57),(R (R Z4548 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1127,(R (R Z5562 u45 45) u93 93),Z1127,Z1127⟩,⟨Z2202,(R Z6368 u31 31),Z2202,Z2202⟩,Z3443⟩,⟨⟨(R u42 Z450 42),(R Z5246 u127 127),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5660 u38 38) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6712 u52 52) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3763⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5338 u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5806 u127 127),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R Z2876 u127 127),(R (R (R Z7603 u31 31) u52 52) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4236⟩,⟨⟨Z932,(R (R Z5455 u38 38) u102 102),Z932,Z932⟩,⟨Z1908,(R (R Z6022 u52 52) u116 116),Z1908,Z1908⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4790,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1010 84),(R Z5492 u48 48),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4896,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5589,Z1184,Z1184⟩,⟨Z2334,Z6484,Z2334,Z2334⟩,Z3530⟩,⟨⟨Z529,Z5283,Z529,Z529⟩,⟨Z1384,(R Z5704 u127 127),Z1384,Z1384⟩,⟨Z2735,(R Z6973 u31 31),Z2735,Z2735⟩,Z3835⟩,⟨⟨Z803,(R (R Z5368 u38 38) u102 102),Z803,Z803⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5836 u45 45) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2946 57),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4822 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1050,(R Z5512 u93 93),Z1050,Z1050⟩,⟨Z2076,(R (R Z6228 u52 52) u116 116),Z2076,Z2076⟩,Z3325⟩,⟨⟨(R u7 Z344 7),Z5206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),Z5622,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z6556 u28 28) u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3589⟩,⟨⟨(R Z570 u28 28),Z5301,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1431 84),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2813 126),(R (R Z7128 u28 28) u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩,⟨⟨Z864,Z5412,Z864,Z864⟩,⟨(R u99 Z1792 99),(R Z5859 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R u121 Z2962 121),(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4845,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6312 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3382⟩,⟨⟨(R u1 Z402 1),(R Z5231 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1253 57),Z5647,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2538 121),Z6656,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3691⟩,⟨⟨Z599,(R Z5319 u45 45),Z599,Z599⟩,⟨(R u126 Z1544 126),(R (R Z5748 u38 38) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2843,(R Z7503 u31 31),Z2843,Z2843⟩,Z4036⟩,⟨⟨(R u84 Z901 84),Z5434,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,(R u57 Z3034 57),(R Z4633 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4872,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5569 u48 48) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2226 99),(R (R Z6396 u52 52) u116 116),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3471⟩,⟨⟨(R u78 Z467 78),Z5253,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1328,Z5674,Z1328,Z1328⟩,⟨(R Z2610 u116 116),(R (R Z6762 u52 52) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3780⟩,⟨⟨(R u7 Z714 7),Z5343,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,Z5811,Z1640,Z1640⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7639 u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4248⟩,⟨⟨(R Z942 u20 20),(R (R Z5459 u38 38) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1920 u102 102),Z6056,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z3123 u108 108) u116 116),Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4806 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5496,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z325 71),(R Z4900 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1197,Z1197⟩,⟨(R Z2344 u110 110),(R Z6500 u31 31),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3547⟩,⟨⟨(R Z543 u67 67),(R Z5287 u45 45),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1390,(R (R Z5720 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2746,(R Z6988 u108 108),Z2746,Z2746⟩,Z3858⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u42 Z1720 42),(R Z5843 u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 Z2950 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R Z5516 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2081,Z6248,Z2081,Z2081⟩,Z3337⟩,⟨⟨(R u71 Z364 71),(R (R Z5211 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),(R Z5628 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6572 u31 31),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3596⟩,⟨⟨Z577,Z5305,Z577,Z577⟩,⟨(R u84 Z1435 84),(R (R (R Z5736 u38 38) u48 48) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2826,(R (R Z7200 u52 52) u116 116),Z2826,Z2826⟩,Z3886⟩,⟨⟨Z882,(R Z5418 u93 93),Z882,Z882⟩,⟨(R u99 Z1797 99),Z5866,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4520 u38 38) u102 102)⟩⟩,⟨⟨⟨Z163,(R (R Z4850 u38 38) u102 102),Z163,Z163⟩,⟨Z1112,(R (R (R Z5539 u38 38) u93 93) u102 102),Z1112,Z1112⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z6334 u108 108),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,Z3388⟩,⟨⟨(R u65 Z421 65),Z5235,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5651 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3715⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5325,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5752 u38 38) u102 102) u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2855,(R Z7518 u108 108),Z2855,Z2855⟩,(R Z4048 u127 127)⟩,⟨⟨(R u84 Z905 84),Z5439,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1845 99),(R Z5996 u31 31),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u121 Z3058 121),(R Z4664 u48 48)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4883 u48 48),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R Z5574 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2238 u108 108),(R Z6416 u31 31),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3495⟩,⟨⟨(R u78 Z483 78),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1339,(R (R Z5686 u45 45) u127 127),Z1339,Z1339⟩,⟨Z2626,(R Z6830 u31 31),Z2626,Z2626⟩,Z3803⟩,⟨⟨Z758,Z5348,Z758,Z758⟩,⟨Z1655,(R (R Z5819 u45 45) u48 48),Z1655,Z1655⟩,⟨Z2908,(R Z7659 u31 31),Z2908,Z2908⟩,(R (R Z4272 u38 38) u102 102)⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z6068 u31 31),Z1977,Z1977⟩,(R u126 Z3197 126),(R (R Z4773 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5502 u127 127),Z1023,Z1023⟩,⟨(R Z2053 u38 38),Z6192,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3317⟩,⟨⟨Z334,Z5193,Z334,Z334⟩,⟨(R Z1205 u20 20),(R (R Z5604 u38 38) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2418,Z6524,Z2418,Z2418⟩,Z3568⟩,⟨⟨Z547,(R Z5292 u48 48),Z547,Z547⟩,⟨Z1421,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1421,Z1421⟩,⟨Z2767,(R (R (R Z7007 u31 31) u52 52) u116 116),Z2767,Z2767⟩,Z3862⟩,⟨⟨(R u1 Z828 1),(R Z5389 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1741,(R (R Z5849 u48 48) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2954 121),(R (R (R (R Z7792 u31 31) u52 52) u108 108) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1075 u93 93),(R (R Z5520 u93 93) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6272,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,Z3352⟩,⟨⟨(R u71 Z369 71),Z5219,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1232,(R (R Z5637 u48 48) u127 127),Z1232,Z1232⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6592 u31 31),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3616⟩,⟨⟨Z586,(R Z5309 u127 127),Z586,Z586⟩,⟨Z1443,(R (R Z5740 u38 38) u102 102),Z1443,Z1443⟩,⟨Z2833,(R (R (R Z7263 u31 31) u52 52) u116 116),Z2833,Z2833⟩,(R (R Z4005 u38 38) u102 102)⟩,⟨⟨(R Z887 u20 20),(R (R Z5424 u48 48) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1808 99),(R Z5870 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u57 Z3020 57),(R (R Z4541 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4854 u38 38) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1123,(R Z5556 u93 93),Z1123,Z1123⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6344 u52 52) u116 116),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,Z3425⟩,⟨⟨(R u65 Z428 65),Z5241,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R (R (R Z5656 u38 38) u48 48) u102 102),Z1288,Z1288⟩,⟨Z2556,(R (R Z6684 u52 52) u116 116),Z2556,Z2556⟩,Z3722⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5799 u48 48),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2872 u127 127),(R (R (R Z7562 u52 52) u108 108) u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4221 u45 45)⟩,⟨⟨Z909,(R (R Z5443 u38 38) u102 102),Z909,Z909⟩,⟨(R (R Z1870 u108 108) u116 116),Z6010,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,Z3071,Z4673⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z4887 u48 48),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1165 71),(R Z5578 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,(R (R Z6442 u52 52) u116 116),Z2250,Z2250⟩,Z3503⟩,⟨⟨Z497,(R (R Z5264 u38 38) u102 102),Z497,Z497⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5690 u48 48),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2637 u35 35) u52 52),(R (R (R Z6854 u31 31) u52 52) u116 116),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3823⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5355 u45 45),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u1 Z1666 1),(R Z5826 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2927 u116 116),(R (R (R Z7683 u52 52) u108 108) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R Z4328 u38 38) u102 102)⟩,⟨⟨(R Z969 u67 67),Z5479,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R (R Z6094 u52 52) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3203 126),Z4779⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25926 ok25926)
