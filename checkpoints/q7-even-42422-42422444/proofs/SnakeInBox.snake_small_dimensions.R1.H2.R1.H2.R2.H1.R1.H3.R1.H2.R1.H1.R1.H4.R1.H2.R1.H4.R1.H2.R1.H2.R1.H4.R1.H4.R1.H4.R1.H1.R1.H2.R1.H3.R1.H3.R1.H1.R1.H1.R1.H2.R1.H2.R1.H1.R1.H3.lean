import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s44360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293455) (lf 90117) (lf 90117)) (node (lf 121506840682645) (lf 8412679153700431380508) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120606761) (lf 8855464093750886432854) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 7010456384819777716246) (lf 1794139) (lf 1794139))) (node (node (lf 6198790635083801870468) (lf 810731504870522904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528357437477) (lf 9150548923247225389096) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758931077) (lf 1103500666028621846) (lf 13758931077) (lf 13758931077)) (node (lf 17248821465) (lf 8191327230915257237530) (lf 17248821465) (lf 17248821465))) (node (node (lf 14161191059) (lf 1117019159478976523) (lf 14161191059) (lf 14161191059)) (node (lf 3288670217) (lf 9150422829054728552500) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (node (lf 16040960203) (lf 999892582744703018) (lf 16040960203) (lf 16040960203))) (node (node (lf 1677910025) (lf 8412634115505134338072) (lf 1677910025) (lf 1677910025)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 7305577262904345001996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023543))) (node (node (node (lf 1335431) (lf 3244321) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 7895981175048344272936) (lf 4228112407) (lf 4228112407)) (node (lf 12752216234) (lf 8855464099248444571744) (lf 12752216234) (lf 12752216234)) (node (lf 999920078253867162) (lf 7969741119849947774998) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112710479093893) (lf 954855489039663144) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905424130181) (lf 6715425585324827770924) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430036163) (lf 1103473179177041956) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 7305766425083811184672) (lf 1876069) (lf 1876069))) (node (node (lf 99516339626131) (lf 6715371531134182948888) (lf 99516339626131) (lf 99516339626131)) (node (lf 10994466657705893576714) (lf 8412679166894570913844) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695949) (lf 8191029983444245594120) (lf 1695949) (lf 1695949)) (node (lf 1941677) (lf 891817186803892286) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929289) (lf 8412697165899917639704) (lf 88520954929289) (lf 88520954929289)) (node (lf 97318390276241) (lf 9150548933142830039098) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881943) (lf 7969687071156861091852) (lf 122610110881943) (lf 122610110881943)) (lf 16577650871))) (node (node (node (lf 9463472261) (lf 3244337) (lf 9463472261) (lf 9463472261)) (node (lf 53328528777241) (lf 6863008542915004121128) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015575691422) (lf 1103489669972656136) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690034775) (lf 855766399552307222) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433745) (lf 1035926879402246196) (lf 1433745) (lf 1433745)) (node (lf 88859811120682653817520134) (lf 9150503889449974857772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1777801) (lf 1103500667370799146) (lf 1777801) (lf 1777801)) (node (lf 57731273252903) (lf 972867686445547556) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7822230218758660702340) (lf 8486276976612030644248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 26941055082509) (lf 8855473082258443518004) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7305658325498614562824) (lf 1728595) (lf 1728595)) (lf 1080995317645164718)) (node (node (lf 50031738740763) (lf 6862945485923151052828) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187605) (lf 8855473095452583051340) (lf 3557187605) (lf 3557187605)) (node (lf 53332287348821) (lf 792710507210866700) (lf 53332287348821) (lf 53332287348821)) (lf 2007261))) (node (node (node (lf 1237127) (lf 3277145) (lf 1237127) (lf 1237127)) (node (lf 1008894837687255184) (lf 9150422822457658785832) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161600707) (lf 1103466581033435156) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973726) (lf 7231844337501482516506) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 1384489) (lf 8855473077860397006892) (lf 1384489) (lf 1384489)) (node (lf 42336164282380) (lf 134703462809670) (lf 42336164282380) (lf 42336164282380)) (node (lf 9076870067985174806694) (lf 882796793409601574) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 100615985488019) (lf 7822239225953552613400) (lf 100615985488019) (lf 100615985488019)) (node (lf 1062946280693858444) (lf 8265096208204882935862) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48933972369477) (lf 8781505937789120135176) (lf 48933972369477) (lf 48933972369477)) (lf 974899)) (node (node (lf 981886983818403986) (lf 8043591149838238384156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465886920854) (lf 9150593983432754987092) (lf 104465886920854) (lf 104465886920854)) (node (lf 136904298930391) (lf 7010483405318030360596) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)))) (node (node (node (node (lf 155659) (lf 3162391) (lf 155659) (lf 155659)) (node (lf 990879889489084564) (lf 9150566931048665137180) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 991257) (lf 9150666042126304673878) (lf 991257) (lf 991257)) (node (lf 51683154018330) (lf 6272613643467817746454) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 614411) (lf 1008889888475185176) (lf 614411) (lf 614411)) (node (lf 88255274378863047984037892) (lf 8855419032465845207080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 1103472078994309146) (lf 125908377247941) (lf 125908377247941)) (node (lf 1859683) (lf 7010510433512864399392) (lf 1859683) (lf 1859683))) (node (node (lf 945840594210685075) (lf 6641530511643681980440) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318121824421) (lf 8412634130898297126964) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 6493920521460625080328) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 855780693203468336) (lf 16040878283) (lf 16040878283))) (node (node (lf 2214797333) (lf 8265096191712208519192) (lf 2214797333) (lf 2214797333)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 666609717644263436) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8121147447))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 10805829783) (lf 9150359772062875484200) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 9150666047623862812768) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 7010528442413815775254) (lf 15101305051) (lf 15101305051))) (node (node (lf 918828891648401540) (lf 1035920280117379083) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436549) (lf 8264952087519248678956) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503909063) (lf 1103492970386636836) (lf 15503909063) (lf 15503909063)) (node (lf 55531914428452) (lf 8781505950983259668512) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 99516339658901) (lf 7895963151853741735960) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745468587) (lf 8265123228703135580212) (lf 11745468587) (lf 11745468587)) (node (lf 1974479) (lf 7969687068957837836296) (lf 1974479) (lf 1974479)) (node (lf 15906676941) (lf 972881980096708670) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307817394325) (lf 8486511163792654336024) (lf 119307817394325) (lf 119307817394325)) (node (lf 797232803100295312) (lf 9150620990736868098106) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 8191075021639542636556) (lf 118211661586583) (lf 118211661586583)) (lf 8121147481))) (node (node (node (lf 10000375941) (lf 3326265) (lf 10000375941) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 8043600163634562908200) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228259873) (lf 134699302060040) (lf 4228259873) (lf 4228259873)) (node (lf 6376087631) (lf 8191246163922941165590) (lf 6376087631) (lf 6376087631))) (node (node (lf 1695879) (lf 963870384875814966) (lf 1695879) (lf 1695879)) (node (lf 127004935774371) (lf 9150539918246993887276) (lf 127004935774371) (lf 127004935774371)) (node (lf 12175256455500754599946) (lf 1103489673596534846) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526599) (lf 7010555472807673069606) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 47832447000599) (lf 6862999526919656341528) (lf 47832447000599) (lf 47832447000599)) (node (lf 26391299260428) (lf 7896044233139708969014) (lf 26391299260428) (lf 26391299260428)) (node (lf 5839151123) (lf 8781397851398063046664) (lf 5839151123) (lf 5839151123)) (lf 62129789796400)) (node (node (lf 102815008792731) (lf 8486258964412544385052) (lf 102815008792731) (lf 102815008792731)) (node (lf 16376045716) (lf 8265105231896812109908) (lf 16376045716) (lf 16376045716)) (node (lf 53332287348761) (lf 855760901994168332) (lf 53332287348761) (lf 53332287348761)) (lf 7919747166))) (node (node (node (lf 79790579942186610048679940) (lf 3228009) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3422855203) (lf 9150503887250951602216) (lf 3422855203) (lf 3422855203)) (node (lf 8338874188302428700867) (lf 1103475377126588436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 8191075029336124031002) (lf 1843297) (lf 1843297))) (node (node (lf 10805715081) (lf 1035945568885194763) (lf 10805715081) (lf 10805715081)) (node (lf 3288670247) (lf 7822239241346715402292) (lf 3288670247) (lf 3288670247)) (node (lf 13758980293) (lf 134704670769240) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642343) (lf 8191327237512327004198) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6715326495144419672198) (lf 8412535036313332006936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228259887) (lf 9150539923744552026166) (lf 4228259887) (lf 4228259887)) (node (lf 48384216547396) (lf 8191327221019652587528) (lf 48384216547396) (lf 48384216547396)) (lf 64877763379250)) (node (node (lf 18143888236557) (lf 9150395794262824747036) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220062870) (lf 8855473099850629562452) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043033) (lf 7969741118750436147220) (lf 136903762043033) (lf 136903762043033)) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3293463) (lf 548883) (lf 548883)) (node (lf 1302559) (lf 8486529180390187106332) (lf 1302559) (lf 1302559)) (node (lf 34638576115739) (lf 9150593986731289870426) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510733439179) (lf 7305631311597431685142) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 42333143932933) (lf 1116976279532273688) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517413499043) (lf 8855446054063609479208) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 134700510019610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876195) (lf 6494019613846566944800) (lf 1876195) (lf 1876195))) (node (node (lf 46731190542357) (lf 8043483061248158040088) (lf 46731190542357) (lf 46731190542357)) (node (lf 792726454291169416) (lf 7896161325630509187124) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1827023) (lf 5682272789415183171592) (lf 1827023) (lf 1827023)) (node (lf 130857723248842) (lf 891809490222497840) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 5972893717) (lf 9150539907251877609496) (lf 5972893717) (lf 5972893717)) (node (lf 62125695672361) (lf 9150666024534118629430) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 7305586270103599759372) (lf 48934106488855) (lf 48934106488855)) (lf 7986798679))) (node (node (node (lf 1409359877) (lf 3309863) (lf 1409359877) (lf 1409359877)) (node (lf 12819095707) (lf 7822230227550390878248) (lf 12819095707) (lf 12819095707)) (node (lf 516127) (lf 9150666050922397696102) (lf 516127) (lf 516127)) (node (lf 15101305045) (lf 7453277321781414592534) (lf 15101305045) (lf 15101305045))) (node (node (lf 385041) (lf 1116985074618007563) (lf 385041) (lf 385041)) (node (lf 8412526037914533249156) (lf 6863008545114027376684) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564253893) (lf 1103512761596231716) (lf 14564253893) (lf 14564253893)) (node (lf 1099008066820260036) (lf 8781623044573571514400) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 117110136316053) (lf 8486258962213521129496) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452195) (lf 9150566944242804670516) (lf 11745452195) (lf 11745452195)) (node (lf 1679505) (lf 6493974564656153624584) (lf 1679505) (lf 1679505)) (node (lf 7584211047) (lf 972886378143219782) (lf 7584211047) (lf 7584211047))) (node (node (lf 7969714099905612644488) (lf 8855464059666025971736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1080961229026295952) (lf 8265105227498765598796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 6494001588452941152268) (lf 135804116066455) (lf 135804116066455)) (lf 140754200477940))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 88521223381137) (lf 8855256902879259574312) (lf 88521223381137) (lf 88521223381137)) (node (lf 4765294659) (lf 1103469879031496716) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 8191327228716233981974) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 927837191354318982) (lf 1116992772206690358) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 100617059360931) (lf 9150548925446248644652) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698520779) (lf 134702925938750) (lf 14698520779) (lf 14698520779)) (node (lf 135805726941351) (lf 792724800862027814) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 84023517546408279848181766) (lf 8043591147639215128600) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 95119232770189) (lf 8486340043499488362550) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7969786148149640167432) (lf 14295916691) (lf 14295916691)) (lf 17248952559)) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309031) (lf 9150548947436481200212) (lf 4228309031) (lf 4228309031)) (node (lf 66526426865689) (lf 5903633724897170210836) (lf 66526426865689) (lf 66526426865689)) (lf 17249018097))) (node (node (node (lf 9740061028098951421958) (lf 3285391) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15235063971) (lf 8486457129393218813992) (lf 15235063971) (lf 15235063971)) (node (lf 13758931139) (lf 1103500665894404116) (lf 13758931139) (lf 13758931139)) (node (lf 6510329888) (lf 7453250302382673575962) (lf 6510329888) (lf 6510329888))) (node (node (lf 1319057) (lf 1035947767908483083) (lf 1319057) (lf 1319057)) (node (lf 7046766631) (lf 8412535051706494795828) (lf 7046766631) (lf 7046766631)) (node (lf 121509793849541) (lf 5460866824533992112136) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454227497) (lf 8781650069469870669862) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7896026205551422750854) (lf 7822257240352062128152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468971) (lf 8855401025763917086774) (lf 7449468971) (lf 7449468971)) (node (lf 48384216432660) (lf 5682263784414951669772) (lf 48384216432660) (lf 48384216432660)) (lf 2023651)) (node (node (lf 17594132414476) (lf 8486322014807327686684) (lf 17594132414476) (lf 17594132414476)) (node (lf 8120623157) (lf 8486484176279750525014) (lf 8120623157) (lf 8120623157)) (node (lf 16711885013) (lf 792714905257377812) (lf 16711885013) (lf 16711885013)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 6375612447) (lf 9150666010240467468316) (lf 6375612447) (lf 6375612447)) (node (lf 34088820228122) (lf 8855473103149164445786) (lf 34088820228122) (lf 34088820228122)) (node (lf 122610245066907) (lf 720658410730946582) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000834017446539126980612) (lf 1035913683047514123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119098552453) (lf 9150611973642008690728) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027736550504384708614) (lf 1103490771094913056) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007363) (lf 7969786161343779700768) (lf 15504007363) (lf 15504007363))) (node (node (lf 83417800140907063963435012) (lf 8855139800492854706200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 96768366002312) (lf 8855392017465150701620) (lf 96768366002312) (lf 96768366002312)) (node (lf 16040714443) (lf 7010438362724686807048) (lf 16040714443) (lf 16040714443)) (node (lf 130857051963562) (lf 999895881279586352) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5972893705) (lf 8486466127796380549144) (lf 5972893705) (lf 5972893705)) (node (lf 91882494582086001678942224) (lf 8486457139288823463994) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 4353827965996922093590) (lf 6051225687487578062860) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 16712130775))) (node (node (node (lf 4630618117) (lf 3244331) (lf 4630618117) (lf 4630618117)) (node (lf 14966841503) (lf 8412526037910170271784) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 1103472077786349576) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832803997) (lf 7231979443291280621590) (lf 14832803997) (lf 14832803997))) (node (node (lf 647215) (lf 963869285364187188) (lf 647215) (lf 647215)) (node (lf 56628540153895) (lf 9150404810258172526636) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564253833) (lf 1103500667102363686) (lf 14564253833) (lf 14564253833)) (node (lf 1099008066820014244) (lf 765702103586127908) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 1417261) (lf 9150593965840568942644) (lf 1417261) (lf 1417261)) (node (lf 1843345) (lf 720650714149552136) (lf 1843345) (lf 1843345)) (node (lf 16175194287) (lf 999917871512141912) (lf 16175194287) (lf 16175194287))) (node (node (lf 972865490711117960) (lf 9150666008041444212760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3959873587) (lf 9150593979034708475980) (lf 3959873587) (lf 3959873587)) (node (lf 9076770979996205891734) (lf 7969759128750899150860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2105589))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (node (lf 725166411895472272) (lf 7896044225443127574568) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13624713411) (lf 1103489670241091596) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099727) (lf 6051252716781923729434) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288473613) (lf 1008922873824018516) (lf 3288473613) (lf 3288473613)) (node (lf 8486285992611741450374) (lf 8412724198492798189612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 981897982156300482) (lf 134703328591940) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1108016365720846502) (lf 7969849215037097885734) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 118207768879251) (lf 8855247886883911794712) (lf 118207768879251) (lf 118207768879251)) (node (lf 792728653582860428) (lf 8486421108292781178934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 7305766411889671651336) (lf 14698569923) (lf 14698569923)) (lf 17248952497)) (node (node (lf 120409073868947) (lf 9150359765465805717532) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 9150566961834990714964) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 6051225691885624573972) (lf 14564384981) (lf 14564384981)) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (node (lf 1017906985415508131) (lf 8265105207707556298792) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125907840311491) (lf 1103472078725873686) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 8191147086930162090010) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1812111379) (lf 1035953265466703883) (lf 1812111379) (lf 1812111379)) (node (lf 57727649128485) (lf 7822257255745224917044) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832738445) (lf 6493884492663606050824) (lf 14832738445) (lf 14832738445)) (node (lf 13282160193960349040680) (lf 855777394668585002) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 48929945346069) (lf 8486340027006813945880) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879702699) (lf 8486484158687564480566) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 6272559594774731063308) (lf 117112149942421) (lf 117112149942421)) (lf 2040053)) (node (node (lf 88521223397517) (lf 8412670146501176623132) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120623129) (lf 8486511197877514797142) (lf 8120623129) (lf 8120623129)) (node (lf 15101272217) (lf 8191327227616722354196) (lf 15101272217) (lf 15101272217)) (lf 3162383))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 121506840682637) (lf 8486466129995403804700) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120606745) (lf 9150611998930776129622) (lf 8120606745) (lf 8120606745)) (node (lf 52232909840411) (lf 7969687076654419230742) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 106507) (lf 819738704125280280) (lf 106507) (lf 106507)) (node (lf 55528894308389) (lf 8265123222106065813544) (lf 55528894308389) (lf 55528894308389)) (node (lf 15369674949) (lf 1103503964563554326) (lf 15369674949) (lf 15369674949)) (node (lf 15101272225) (lf 972862188887408666) (lf 15101272225) (lf 15101272225))) (node (node (lf 10403111059) (lf 1117024658043895920) (lf 10403111059) (lf 10403111059)) (node (lf 7046832169) (lf 7822338320538517733428) (lf 7046832169) (lf 7046832169)) (node (lf 6375989323) (lf 5682263782215928414216) (lf 6375989323) (lf 6375989323)) (node (lf 16040960171) (lf 7305766433879904206896) (lf 16040960171) (lf 16040960171))) (node (node (lf 48929945346057) (lf 8486421091800106762264) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226795) (lf 8855446061760190873654) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 7453151215494289850380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991351))) (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 6375596055) (lf 8264916056523206393896) (lf 6375596055) (lf 6375596055)) (node (lf 12752216218) (lf 9150612004428334268512) (lf 12752216218) (lf 12752216218)) (node (lf 999920078253801626) (lf 8191102048734865047574) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 112711552966797) (lf 963862688294420520) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499013) (lf 7527082324569524437036) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777987) (lf 1103486373316771876) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 7969849211738563002400) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 117108525670547) (lf 6862945483724127797272) (lf 117108525670547) (lf 117108525670547)) (node (lf 10994520702001000833034) (lf 8486466143189543338036) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15101190349) (lf 675614717875765256) (lf 15101190349) (lf 15101190349)) (node (lf 16175177957) (lf 8781541996272953114686) (lf 16175177957) (lf 16175177957))) (node (node (lf 119307817394327) (lf 8486484142194890063896) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 9150593969139103825978) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415303) (lf 6051252709085342334988) (lf 135804250415303) (lf 135804250415303)) (lf 1117028512710705334))) (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (node (lf 53328528777233) (lf 7527091329569755938856) (lf 53328528777233) (lf 53328528777233)) (node (lf 860289795624386718) (lf 1103490769484300296) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338139) (lf 8781505945485701529622) (lf 6510338139) (lf 6510338139))) (node (node (lf 1695889) (lf 1035926877187244043) (lf 1695889) (lf 1695889)) (node (lf 88859811120685952419553286) (lf 7896161321232462676012) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760544960648) (lf 1103489672657010736) (lf 118760544960648) (lf 118760544960648)) (node (lf 61029808136231) (lf 8781623046772594769956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7822230220957683957892) (lf 8855211858086892765208) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 26391299309604) (lf 9150620987438333214772) (lf 26391299309604) (lf 26391299309604)) (node (lf 5839167571) (lf 7969741112153366380552) (lf 5839167571) (lf 5839167571)) (lf 1974385)) (node (node (lf 85231410240267290920763402) (lf 7895963154052764991516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557072917) (lf 9150621000632472748108) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882133) (lf 7305766414088694906892) (lf 66526426882133) (lf 66526426882133)) (lf 1941725))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 8412634124301227360296) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1103469879568367636) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708908190) (lf 7305631313796454940698) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 10805715085) (lf 1008923973335646294) (lf 10805715085) (lf 10805715085)) (node (lf 2751782949) (lf 9150620983040286703660) (lf 2751782949) (lf 2751782949)) (node (lf 5167988748) (lf 1103512763877933126) (lf 5167988748) (lf 5167988748)) (node (lf 62129454243941) (lf 7969885243834116915238) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 118208171532435) (lf 7896026202248525037592) (lf 118208171532435) (lf 118208171532435)) (node (lf 1433647) (lf 8412670160794827784246) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 8191246156226359771144) (lf 48933972369429) (lf 48933972369429)) (lf 811091)) (node (node (lf 981886983952621714) (lf 8264952078723155656732) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135252682399910) (lf 8486529211176512684116) (lf 135252682399910) (lf 135252682399910)) (node (lf 123709622509721) (lf 7969714097152671875092) (lf 123709622509721) (lf 123709622509721)) (lf 3350935)))) (node (node (node (node (lf 286731) (lf 3211543) (lf 286731) (lf 286731)) (node (lf 990879889489084556) (lf 8412724189696705167388) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8120508441) (lf 8412724223781565628506) (lf 8120508441) (lf 8120508441)) (node (lf 50033282596890) (lf 6493974572352735019030) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 1155085) (lf 1155085)) (node (lf 95119098552483) (lf 9150566937645734903848) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289221) (lf 1103475377529241626) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040483) (lf 7969741125347505913888) (lf 6913040483) (lf 6913040483))) (node (node (lf 1220629) (lf 6715317487938654404632) (lf 1220629) (lf 1220629)) (node (lf 92919941079177) (lf 8486421107193269551156) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 7010429355525432049672) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 8781505959779352690736) (lf 16040878251) (lf 16040878251))) (node (node (lf 48930482233365) (lf 8412670144302153367576) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040583343) (lf 9150611981338590085174) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (lf 974951))) (node (node (node (lf 873787397950718084) (lf 3211559) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12819112095) (lf 6715425583125804515368) (lf 12819112095) (lf 12819112095)) (node (lf 4228341815) (lf 8855473108646722584676) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 7010555464011580047382) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828892453732493) (lf 1080956277062172683) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 6641602578041397330052) (lf 8412526040109193527340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044291) (lf 1103500666968145956) (lf 127008023044291) (lf 127008023044291)) (node (lf 57181383196708) (lf 891800694129475616) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 117108525703317) (lf 8043537104443686584344) (lf 117108525703317) (lf 117108525703317)) (node (lf 102815948431523) (lf 8412697181293080428596) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079631) (lf 8191047997842755108872) (lf 16175079631) (lf 16175079631)) (node (lf 15906676909) (lf 8781623061066245931070) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280490633) (lf 8855446045267516456984) (lf 119307280490633) (lf 119307280490633)) (node (lf 1080961229026328744) (lf 9150666026733141884986) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068487) (lf 720652913172807692) (lf 135804653068487) (lf 135804653068487)) (lf 8121032793))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631641) (lf 8264961092519480180776) (lf 88521357631641) (lf 88521357631641)) (node (lf 401441) (lf 1103512759717183496) (lf 401441) (lf 401441)) (node (lf 6376054863) (lf 891795196571336726) (lf 6376054863) (lf 6376054863))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 1433759) (lf 1433759)) (node (lf 100617059377319) (lf 8265105209906579554348) (lf 100617059377319) (lf 100617059377319)) (node (lf 13893214411) (lf 1103490773108179006) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526567) (lf 7305703377987562766374) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84022336846697872777953286) (lf 7527082313574408159256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318390292645) (lf 8043618185729653817398) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 7010528434717234380808) (lf 14430150867) (lf 14430150867)) (lf 7584202800)) (node (node (lf 120407194837147) (lf 8855193845887406506012) (lf 120407194837147) (lf 120407194837147)) (node (lf 134152566636692) (lf 8412679184486756958292) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526426882073) (lf 8191327223218675843084) (lf 66526426882073) (lf 66526426882073)) (lf 7919747134))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 7896161319033439420456) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1103486372243030036) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 720660609754202138) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879456905) (lf 1117010363385823239) (lf 11879456905) (lf 11879456905)) (node (lf 26940786663433) (lf 7896026217641687826484) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738507) (lf 1103512765085892696) (lf 14832738507) (lf 14832738507)) (node (lf 62129454243881) (lf 972868785957175334) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7895918115861830975622) (lf 8486322012608304431128) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449485359) (lf 8043744286519220420662) (lf 7449485359) (lf 7449485359)) (node (lf 48384216547348) (lf 972852293282758664) (lf 48384216547348) (lf 48384216547348)) (lf 2023669)) (node (node (lf 15944730714125) (lf 6863008536317934354460) (lf 15944730714125) (lf 15944730714125)) (node (lf 450613) (lf 9150621005030519259220) (lf 450613) (lf 450613)) (node (lf 15101272277) (lf 747678908983590932) (lf 15101272277) (lf 15101272277)) (lf 3260681)))) (node (node (node (node (lf 548899) (lf 3326231) (lf 548899) (lf 548899)) (node (lf 2214846491) (lf 9150611967044938924060) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 8486529214475047567450) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 7453205264187376533526) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 42334217805837) (lf 810733703893778460) (lf 42334217805837) (lf 42334217805837)) (node (lf 125905692565667) (lf 9150593959243499175976) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1103472079396962336) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 7010528447911373914144) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801155093) (lf 8264843990133075312664) (lf 46732801155093) (lf 46732801155093)) (node (lf 96768366002340) (lf 8265096207105371308084) (lf 96768366002340) (lf 96768366002340)) (node (lf 1958095) (lf 5903633718300100444168) (lf 1958095) (lf 1958095)) (node (lf 130857723248810) (lf 8191327243009885143088) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 2214797321) (lf 8043744270026546003992) (lf 2214797321) (lf 2214797321)) (node (lf 3288702993) (lf 9150503897146556252218) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 8191029985643268849676) (lf 52232641372183) (lf 52232641372183)) (lf 7986798647))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 14966579355) (lf 7896017203845363302440) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 1103463281693196296) (lf 4228341815) (lf 4228341815)) (node (lf 15101305037) (lf 7969786155846221561878) (lf 15101305037) (lf 15101305037))) (node (node (lf 647185) (lf 1035922479140667403) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 7527091331768779194412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277897) (lf 1103486373450989606) (lf 13356277897) (lf 13356277897)) (node (lf 1099008066820260004) (lf 999887085186564128) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 99516339626117) (lf 8855193843688383250456) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550791339) (lf 8412724202890844700724) (lf 12550791339) (lf 12550791339)) (node (lf 15101173905) (lf 7010483398720960593928) (lf 15101173905) (lf 15101173905)) (node (lf 13503521126143398363182) (lf 8781623065464292442182) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 972865490711134356) (lf 9150611964845915668504) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1080961228892078224) (lf 8486466156383682871372) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571270) (lf 7010510422517748121612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153058410315284696))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938201) (lf 9150404808059149271080) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 972859989864153110) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187857) (lf 1035930175722176523) (lf 1187857) (lf 1187857)) (node (lf 127005875298467) (lf 8412697176895033917484) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 1103490773510832196) (lf 13893198019) (lf 13893198019)) (node (lf 131407143297191) (lf 8781442903887011250214) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 84023517546408279781031942) (lf 8264952076524132401176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 130303739125925) (lf 8855274924974350483510) (lf 130303739125925) (lf 130303739125925)) (node (lf 14698602707) (lf 8191147077034557440008) (lf 14698602707) (lf 14698602707)) (lf 141303419363505)) (node (node (lf 102815008776339) (lf 7822194192156302082076) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228309015) (lf 8265123246295321624660) (lf 4228309015) (lf 4228309015)) (node (lf 66526963769369) (lf 7010438369321756573716) (lf 66526963769369) (lf 66526963769369)) (lf 17249018081))) (node (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (node (lf 11476983971) (lf 8855392010868080934952) (lf 11476983971) (lf 11476983971)) (node (lf 14295802051) (lf 1103503964429336596) (lf 14295802051) (lf 14295802051)) (node (lf 53332622901280) (lf 7969759136447480545306) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1450129) (lf 1035951068658057312) (lf 1450129) (lf 1450129)) (node (lf 57727112241161) (lf 8486322028001467220020) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 5682227753418909384712) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500738601) (lf 7969786166841337839658) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1253401) (lf 7896044216647034552344) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 9150548930943806783542) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 5903624713299868942348) (lf 119311307530437) (lf 119311307530437)) (lf 2023635)) (node (node (lf 15944663597068) (lf 9150404801462079504412) (lf 15944663597068) (lf 15944663597068)) (node (lf 450601) (lf 8855419057754612645974) (lf 450601) (lf 450601)) (node (lf 14564368537) (lf 7969849205141493235732) (lf 14564368537) (lf 14564368537)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 2080595991) (lf 6641602578033813061672) (lf 2080595991) (lf 2080595991)) (node (lf 32438948806682) (lf 9150621008329054142554) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 8781370837496880168982) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 86321394720901) (lf 1116978478555529244) (lf 86321394720901) (lf 86321394720901)) (node (lf 125905692598437) (lf 8855473075661373751336) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504854511622) (lf 1103500666699710496) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007331) (lf 8191147090228696973344) (lf 15504007331) (lf 15504007331))) (node (node (lf 86321931657363) (lf 9150287705672744402968) (lf 86321931657363) (lf 86321931657363)) (node (lf 96768365985928) (lf 9150539922645040398388) (lf 96768365985928) (lf 96768365985928)) (node (lf 14966972615) (lf 7231799291609604079624) (lf 14966972615) (lf 14966972615)) (node (lf 1974509) (lf 8191237178713918963774) (lf 1974509) (lf 1974509))) (node (node (lf 88520954929301) (lf 8855401009271242670104) (lf 88520954929301) (lf 88520954929301)) (node (lf 97318524526761) (lf 9150539925943575281722) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748167) (lf 6272586616372495335436) (lf 119311441748167) (lf 119311441748167)) (lf 16712130743))) (node (node (node (lf 2483200005) (lf 3260715) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 8486313014205142695976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192430) (lf 1103473177297993736) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832738461) (lf 7305766419586253045782) (lf 14832738461) (lf 14832738461))) (node (node (lf 81605370723245044590002182) (lf 1008905279020367879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 56628540203047) (lf 8412553061706957799468) (lf 56628540203047) (lf 56628540203047)) (node (lf 1777861) (lf 134701315325990) (lf 1777861) (lf 1777861)) (node (lf 1892455) (lf 7969786163542802956324) (lf 1892455) (lf 1892455))) (node (node (lf 6641530511650192507012) (lf 7895981166252251250712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941055131685) (lf 8486529193584326639668) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974417) (lf 6272640657369000624136) (lf 1974417) (lf 1974417)) (node (lf 132507192058031) (lf 1071978764487688286) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1269787) (lf 6346436651858344083484) (lf 1269787) (lf 1269787)) (node (lf 92484965266054652776169490) (lf 8486529206778466173004) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798002144061472918) (lf 765688909446594572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105581))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 1008894837821505688) (lf 8264979106917989695528) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14161584323) (lf 1103492968776024076) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 6125039693076896153626) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 2214731785) (lf 1026937272333533268) (lf 2214731785) (lf 2214731785)) (node (lf 8486322021408760414342) (lf 9150593961442522431532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 1103512763743715396) (lf 1679437) (lf 1679437)) (node (lf 1071983720075411622) (lf 8191210143922015158310) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 100615985504407) (lf 9150395792063801491480) (lf 100615985504407) (lf 100615985504407)) (node (lf 1062946280693907620) (lf 9150503894947532996662) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 7969849198544423469064) (lf 14698569875) (lf 14698569875)) (lf 1153054011731837104)) (node (node (lf 837756402579759250) (lf 6715425576528734748700) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802505322663) (lf 8412724220483030745172) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043093) (lf 7010456383720266088468) (lf 136903762043093) (lf 136903762043093)) (lf 3195139))) (node (node (node (lf 10268844169) (lf 3219847) (lf 10268844169) (lf 10268844169)) (node (lf 1351717) (lf 8412679160297501147176) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 1103475377260806166) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 7969849208440028119066) (lf 15101321377) (lf 15101321377))) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 2751766537) (lf 8264979113515059462196) (lf 2751766537) (lf 2751766537)) (node (lf 15906480269) (lf 7010393326728413020168) (lf 15906480269) (lf 15906480269)) (node (lf 13282196222757368004648) (lf 7969876238833885413418) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 18143619768329) (lf 9150422813661565763608) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702695) (lf 8855419040162426601526) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 6493920523659648335884) (lf 121510599237781) (lf 121510599237781)) (lf 2007269)) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 86322065875085) (lf 86322065875085)) (node (lf 434217) (lf 8855446079352376918102) (lf 434217) (lf 434217)) (node (lf 136904298930329) (lf 972858890352525332) (lf 136904298930329) (lf 136904298930329)) (lf 3211535))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 286725) (lf 286725)) (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 335897) (lf 8855473100950141190230) (lf 335897) (lf 335897)) (node (lf 51683154083914) (lf 8781343815899115896854) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 221195) (lf 954846692946640920) (lf 221195) (lf 221195)) (node (lf 55528894341157) (lf 8412697174696010661928) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 134700241584150) (lf 14295801989) (lf 14295801989)) (node (lf 17248821409) (lf 6493992592248802672672) (lf 17248821409) (lf 17248821409))) (node (node (lf 14161207443) (lf 6198808653873847435288) (lf 14161207443) (lf 14161207443)) (node (lf 57727649128457) (lf 7896125296833490157620) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 5903624711100845686792) (lf 7449731147) (lf 7449731147)) (node (lf 15906660523) (lf 7969849220534656024624) (lf 15906660523) (lf 15906660523))) (node (node (lf 5972893719) (lf 9150503878454858579992) (lf 5972893719) (lf 5972893719)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 7969660049559096819724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147495))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 6375858207) (lf 8412490009113151242280) (lf 6375858207) (lf 6375858207)) (node (lf 104466155389082) (lf 8855473106447699329120) (lf 104466155389082) (lf 104466155389082)) (node (lf 990912328639266970) (lf 747680008495218710) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 774704907479523460) (lf 1008898684568207400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229502117) (lf 7822230229749414133804) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101703) (lf 1103489671851704356) (lf 14430101703) (lf 14430101703)) (node (lf 57181383442500) (lf 8191210140623480274976) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 117110136283283) (lf 7527028270378879615000) (lf 117110136283283) (lf 117110136283283)) (node (lf 10994520702000933650442) (lf 8855401024664405458996) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16174932173) (lf 5903651732698609958920) (lf 16174932173) (lf 16174932173)) (node (lf 16175177933) (lf 7969903271426765963326) (lf 16175177933) (lf 16175177933))) (node (node (lf 119307280507017) (lf 9150566928849641881624) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030833297) (lf 9150611983537613340730) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804250415255) (lf 7010483400919983849484) (lf 135804250415255) (lf 135804250415255)) (lf 2039929))) (node (node (node (lf 11074084997) (lf 3178809) (lf 11074084997) (lf 11074084997)) (node (lf 6509830173) (lf 7822239234749645635624) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 1103500665089097736) (lf 516145) (lf 516145)) (node (lf 6510338135) (lf 7453376400973216923670) (lf 6510338135) (lf 6510338135))) (node (node (lf 1302663) (lf 1116991672695062580) (lf 1302663) (lf 1302663)) (node (lf 88859811120685952352403462) (lf 8265096202707324796972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1103490772168654896) (lf 1663051) (lf 1663051)) (node (lf 4353927054535982596166) (lf 7010528451209908797478) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 7822230220957885309060) (lf 9150359763266782461976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 26391299309580) (lf 9150666023434607001652) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 8191102041038283653128) (lf 6107603027) (lf 6107603027)) (lf 62129856913457)) (node (node (lf 85232590957989897410068490) (lf 8264898035527627112476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 29140413874196) (lf 9150666036628746534988) (lf 29140413874196) (lf 29140413874196)) (node (lf 48934106603545) (lf 7969849200743446724620) (lf 48934106603545) (lf 48934106603545)) (lf 140753864851676))) (node (node (node (lf 1630343) (lf 3178857) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 8486421100596199784488) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1103472078591655956) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926440472734) (lf 7453205266386399789082) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 11879456909) (lf 1026938371845161046) (lf 11879456909) (lf 11879456909)) (node (lf 22542605918217) (lf 9150666019036560490540) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336164282380) (lf 134703731245130) (lf 42336164282380) (lf 42336164282380)) (node (lf 66527500755045) (lf 8191246172719034187814) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 118209782145171) (lf 8043600154838469885976) (lf 118209782145171) (lf 118209782145171)) (node (lf 3288719403) (lf 8486457137089800208438) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 891787499989942280) (lf 46734814781461) (lf 46734814781461)) (lf 811059)) (node (node (lf 1286173) (lf 8412526031313100505116) (lf 1286173) (lf 1286173)) (node (lf 135252682399894) (lf 8855464092651374805076) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885015) (lf 7969732111551181389844) (lf 16711885015) (lf 16711885015)) (lf 3178761)))) (node (node (node (node (lf 548875) (lf 3227927) (lf 548875) (lf 548875)) (node (lf 990878240020267148) (lf 8486511165991677591580) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11511308763640348606488) (lf 8486511200076538052698) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 122610379350219) (lf 7010483406417541988374) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 42333143965709) (lf 1035911486239457304) (lf 42333143965709) (lf 42333143965709)) (node (lf 99517145063587) (lf 8412724196293774934056) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311429) (lf 1103489671180615706) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778806339) (lf 8191102054232423186464) (lf 6778806339) (lf 6778806339))) (node (node (lf 46732801122323) (lf 7822122132363240767512) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318121824393) (lf 8855355988668131672116) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695947) (lf 7969660047360073564168) (lf 1695947) (lf 1695947)) (node (lf 16040681643) (lf 7969876242132420296752) (lf 16040681643) (lf 16040681643))) (node (node (lf 1677893641) (lf 8486457120597125791768) (lf 1677893641) (lf 1677893641)) (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 5903633720499123699724) (lf 52232775721031) (lf 52232775721031)) (lf 974935))) (node (node (node (lf 1089541) (lf 3227943) (lf 1089541) (lf 1089541)) (node (lf 14966595743) (lf 6862999535715749363752) (lf 14966595743) (lf 14966595743)) (node (lf 516155) (lf 9150621013826612281444) (lf 516155) (lf 516155)) (node (lf 14832853197) (lf 7231916392896497319958) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453707908) (lf 1116985074618007559) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8412526040113757855906) (lf 8486313016404165951532) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466157489704943750) (lf 1103503965503078436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 125909316706469) (lf 8191327234213792120864) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 99516071190661) (lf 8264898033328603856920) (lf 99516071190661) (lf 99516071190661)) (node (lf 11611234467) (lf 8486484157588052852788) (lf 11611234467) (lf 11611234467)) (node (lf 1843405) (lf 693629116385280008) (lf 1843405) (lf 1843405)) (node (lf 15906480301) (lf 1071961172301643838) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307817394313) (lf 9150593950447406153752) (lf 119307817394313) (lf 119307817394313)) (node (lf 8855234388183685070992) (lf 8486457149184428113996) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 7969732107153134878732) (lf 122609976533143) (lf 122609976533143)) (lf 66528373178456))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 8412535045109425029160) (lf 123705863954589) (lf 123705863954589)) (node (lf 4161142816) (lf 1103463281961631756) (lf 4161142816) (lf 4161142816)) (node (lf 6376054815) (lf 8781541974282720559126) (lf 6376054815) (lf 6376054815))) (node (node (lf 1695903) (lf 1035927978913873974) (lf 1695903) (lf 1695903)) (node (lf 127005338443943) (lf 8412679162496524402732) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410282221763) (lf 1103500668712976446) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7969786164642314584102) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 84023517438318590189256710) (lf 7822230218754297856024) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318390292621) (lf 8264979114614571089974) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 7010555456314998652936) (lf 14698586323) (lf 14698586323)) (lf 7584153648)) (node (node (lf 102814874558611) (lf 9150341751067296202780) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 8486466160781729382484) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 972854492306014220) (lf 66526963769429) (lf 66526963769429)) (lf 7919616062))) (node (node (node (lf 9740061023700435124228) (lf 3342697) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11208532131) (lf 8265096200508301541416) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1103489670777962516) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510329944) (lf 7010510430214329516058) (lf 6510329944) (lf 6510329944))) (node (node (lf 1187977) (lf 1117010364392734806) (lf 1187977) (lf 1187977)) (node (lf 57727649128487) (lf 8043600170231632674868) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480331) (lf 134705073422430) (lf 15906480331) (lf 15906480331)) (node (lf 66527500754985) (lf 8781623047872106397734) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7896026202252887867526) (lf 8855256894083166552088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3154468903) (lf 8412679167994082541622) (lf 3154468903) (lf 3154468903)) (node (lf 396363501956268052) (lf 999873891047030792) (lf 396363501956268052) (lf 396363501956268052)) (lf 2007267)) (node (node (lf 18143888187405) (lf 7822239228152575868956) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691421737) (lf 9150666041026793046100) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930389) (lf 7969759133148945661972) (lf 136904298930389) (lf 136904298930389)) (lf 3293449)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 8855473069064303984668) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293674) (lf 8855464095949909688410) (lf 34088820293674) (lf 34088820293674)) (node (lf 121510733373595) (lf 7969714098252183502870) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 80999653353768227677749252) (lf 819740903148535836) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229436579) (lf 8486529186987256873000) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027664488512300269574) (lf 1103475377931894816) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789603) (lf 7010555469509138186272) (lf 15369789603) (lf 15369789603))) (node (node (lf 46732801187861) (lf 8412417942723020161048) (lf 46732801187861) (lf 46732801187861)) (node (lf 792726454291169416) (lf 8412670159695316156468) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 130857723052202) (lf 972874283515314224) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 48930482233353) (lf 8265105198911463276568) (lf 48930482233353) (lf 48930482233353)) (node (lf 7583703085) (lf 7896161328929044070458) (lf 7583703085) (lf 7583703085)) (node (lf 4353854988144777773126) (lf 8781325796003048243212) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 7986667575))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 12819095703) (lf 8043591156435308150824) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309487) (lf 1103464381204840456) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 8191147084731138834454) (lf 15101304989) (lf 15101304989))) (node (node (lf 385055) (lf 1116987274648551468) (lf 385055) (lf 385055)) (node (lf 8412526040113757855876) (lf 8043600165833586163756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1777863) (lf 1103489671985922086) (lf 1777863) (lf 1777863)) (node (lf 1099004218327990436) (lf 1071944679627227168) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 117108525670533) (lf 9150341748868272947224) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550758563) (lf 8486511179185817124916) (lf 12550758563) (lf 12550758563)) (node (lf 16174915729) (lf 7969714090555602108424) (lf 16174915729) (lf 16174915729)) (node (lf 16175194343) (lf 999907975907491910) (lf 16175194343) (lf 16175194343))) (node (node (lf 972861642219094152) (lf 8855473066865280729112) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421747) (lf 9150548943038434689100) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 747674510937079820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905708437720))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 7527109343968265453608) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033746499) (lf 1103478675124649996) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 8781623039076013375510) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1140957193) (lf 1035940071326973963) (lf 1140957193) (lf 1140957193)) (node (lf 127005875364007) (lf 8486484153190006341676) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698537163) (lf 1103500669115629636) (lf 14698537163) (lf 14698537163)) (node (lf 135805189808295) (lf 7231979452087373643814) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 87421443301523) (lf 8412526029114077249560) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318390243469) (lf 9150422830154240180278) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 792708308187611144) (lf 14430134467) (lf 14430134467)) (lf 16175194289)) (node (node (lf 120407194820755) (lf 8412490002516081475612) (lf 120407194820755) (lf 120407194820755)) (node (lf 3691307031) (lf 8412697198885266473044) (lf 3691307031) (lf 3691307031)) (node (lf 12691792317210438565912) (lf 7969669061156398088212) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 17248952545))) (node (node (node (lf 10268778629) (lf 3342703) (lf 10268778629) (lf 10268778629)) (node (lf 15235080355) (lf 9150539916047970631720) (lf 15235080355) (lf 15235080355)) (node (lf 15369543875) (lf 1103512760522489876) (lf 15369543875) (lf 15369543875)) (node (lf 6510280736) (lf 765696606027989018) (lf 6510280736) (lf 6510280736))) (node (node (lf 1204243) (lf 1035951066443415563) (lf 1204243) (lf 1204243)) (node (lf 3288670245) (lf 8855256909476329340980) (lf 3288670245) (lf 3288670245)) (node (lf 14832738501) (lf 5903588682303826657288) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642281) (lf 792726999885283370) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13745439023113) (lf 8264979098121896673304) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449468967) (lf 8265123229802647207990) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 6051198665889813790732) (lf 119311307530389) (lf 119311307530389)) (lf 1859795)) (node (node (lf 17594132365324) (lf 7896161312436369653788) (lf 17594132365324) (lf 17594132365324)) (node (lf 450585) (lf 9150566962934502342742) (lf 450585) (lf 450585)) (node (lf 136903762026649) (lf 8191210134026410508308) (lf 136903762026649) (lf 136903762026649)) (lf 3260685)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 4228112411) (lf 6715389554328785485864) (lf 4228112411) (lf 4228112411)) (node (lf 279255615845777434) (lf 9150666044325327929434) (lf 279255615845777434) (lf 279255615845777434)) (node (lf 120410684874907) (lf 7010510428015306260502) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 95118293082253) (lf 810740300963545128) (lf 95118293082253) (lf 95118293082253)) (node (lf 99517145063557) (lf 9150620980841263448104) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 1103503965234642976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 792721502327144480) (lf 1859779) (lf 1859779))) (node (node (lf 99516071190675) (lf 6346436649659320827928) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400875) (lf 8043744285419708792884) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 7305586267904576503816) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 7969885257028256448574) (lf 1941733) (lf 1941733))) (node (node (lf 84122774184073) (lf 9150548914451132366872) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 8412679170193105797178) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 7010456379322219577356) (lf 119311441748119) (lf 119311441748119)) (lf 16577781975))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 1318945) (lf 8855247895680004816936) (lf 1318945) (lf 1318945)) (node (lf 105015844192414) (lf 1103478674856214536) (lf 105015844192414) (lf 105015844192414)) (node (lf 8265136760400524181660) (lf 7969849206241004863510) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1187975) (lf 1008905281637974068) (lf 1187975) (lf 1187975)) (node (lf 88858040197222780681601030) (lf 9150422824656682041388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613961) (lf 1103512761730449446) (lf 1613961) (lf 1613961)) (node (lf 61029942616135) (lf 792723701350400036) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7822122132367603810436) (lf 8264916047727113371672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 16175079569) (lf 6494001586253917896712) (lf 16175079569) (lf 16175079569)) (lf 16040911055)) (node (node (lf 50029725442067) (lf 6641584557038233780252) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 8855464088253328293964) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 7010555458514021908492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105565))) (node (node (node (lf 581639) (lf 3244363) (lf 581639) (lf 581639)) (node (lf 1008894837821505680) (lf 8412553059507934543912) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 1103500665357533196) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 6493974574551758274586) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 3288473609) (lf 1035944469373550603) (lf 3288473609) (lf 3288473609)) (node (lf 8486322024707362447494) (lf 8486529189186280128556) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 42336231399437) (lf 1103500669249847366) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108012517094375590) (lf 855775195645329446) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 118208171548823) (lf 6863008534118911098904) (lf 118208171548823) (lf 118208171548823)) (node (lf 1062946280693907596) (lf 7896161326730020814902) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8043744303020015894674) (lf 8191210127429340741640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 974947)) (node (node (lf 981871590655615122) (lf 7822230220953321111580) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 135802505322647) (lf 8486511196778003169364) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441764505) (lf 7969687075554907602964) (lf 119311441764505) (lf 119311441764505)) (lf 3252619))) (node (node (node (lf 11342585993) (lf 126452897726475) (lf 11342585993) (lf 11342585993)) (node (lf 55528894275619) (lf 8486466136592473571368) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295867589) (lf 1103489670912180246) (lf 14295867589) (lf 14295867589)) (node (lf 15101305049) (lf 8191210137324945391642) (lf 15101305049) (lf 15101305049))) (node (node (lf 10134659219) (lf 1080990361923141643) (lf 10134659219) (lf 10134659219)) (node (lf 7046766629) (lf 8412553066105004310580) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 7969624018563054534664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860044840) (lf 972870984980430890) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 2214797335) (lf 7822338305145354944536) (lf 2214797335) (lf 2214797335)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 7010429357724455305228) (lf 119311307415701) (lf 119311307415701)) (lf 2007253)) (node (node (lf 121506572230805) (lf 9150539909450900865052) (lf 121506572230805) (lf 121506572230805)) (node (lf 434201) (lf 9150593984532266614870) (lf 434201) (lf 434201)) (node (lf 16711884953) (lf 5903651740395191353366) (lf 16711884953) (lf 16711884953)) (lf 3244303))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 720662262378037388) (lf 8486484144393913319452) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 991273) (lf 9150621006130030886998) (lf 991273) (lf 991273)) (node (lf 51683154083866) (lf 6125039690877872898070) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 352267) (lf 963853892201398296) (lf 352267) (lf 352267)) (node (lf 88253503491431971867082756) (lf 8486484150990983086120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543813) (lf 1103469879971020826) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005191840) (lf 6494001599448057430048) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 14161240211) (lf 6346382606463792283672) (lf 14161240211) (lf 14161240211)) (node (lf 7046766601) (lf 8265060178308352278580) (lf 7046766601) (lf 7046766601)) (node (lf 6375989319) (lf 6124985639985762959368) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 8191210149419573297200) (lf 15906463915) (lf 15906463915))) (node (node (lf 18143619751945) (lf 7896161310237346398232) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226791) (lf 8486529194683838267446) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147479))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 10805829787) (lf 8486276985408123666472) (lf 10805829787) (lf 10805829787)) (node (lf 12550750362) (lf 9150621011627589025888) (lf 12550750362) (lf 12550750362)) (node (lf 999919527894007962) (lf 8781397859094644441110) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 918820095555379332) (lf 1035920282332479528) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125905692565637) (lf 7896017206044386557996) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503843527) (lf 1103490771363348516) (lf 15503843527) (lf 15503843527)) (node (lf 57181383442468) (lf 855771897110446112) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 86321931657349) (lf 7822176175558769311768) (lf 86321931657349) (lf 86321931657349)) (node (lf 102816082665643) (lf 9150548929844295155764) (lf 102816082665643) (lf 102816082665643)) (node (lf 1843407) (lf 7305604282303086018568) (lf 1843407) (lf 1843407)) (node (lf 16175177901) (lf 8191327250706466537534) (lf 16175177901) (lf 16175177901))) (node (node (lf 88520954912905) (lf 8412724187497681911832) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030800529) (lf 8855473085556978401338) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631495) (lf 7969714092754625363980) (lf 122609976631495) (lf 122609976631495)) (lf 8121147497))) (node (node (node (lf 13221568645) (lf 3277113) (lf 13221568645) (lf 13221568645)) (node (lf 6509830169) (lf 7896026211044618059816) (lf 6509830169) (lf 6509830169)) (node (lf 516129) (lf 1103503963624030216) (lf 516129) (lf 516129)) (node (lf 6376087639) (lf 7969885235038023893014) (lf 6376087639) (lf 6376087639))) (node (node (lf 1433735) (lf 954863185621057590) (lf 1433735) (lf 1433735)) (node (lf 100616656707747) (lf 8486457131592242069548) (lf 100616656707747) (lf 100616656707747)) (node (lf 99739700883462732043010058) (lf 1103500667773452336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 4353927054535982596134) (lf 765703203097755686) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1237015) (lf 6715425574329711493144) (lf 1237015) (lf 1237015)) (node (lf 24741830492172) (lf 7822257256844736544822) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107619411) (lf 747672311913824264) (lf 6107619411) (lf 6107619411)) (lf 7584202856)) (node (node (lf 87421711769747) (lf 8412471988117571960860) (lf 87421711769747) (lf 87421711769747)) (node (lf 16376045732) (lf 8043744303011894837332) (lf 16376045732) (lf 16376045732)) (node (lf 66526963769431) (lf 8191210129628363997196) (lf 66526963769431) (lf 66526963769431)) (lf 7449862207))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 8855355982071061905448) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1103473178103300116) (lf 15235375299) (lf 15235375299)) (node (lf 1004422578034032798) (lf 7969714100451206758426) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187981) (lf 1035945571099918422) (lf 1187981) (lf 1187981)) (node (lf 57727112241189) (lf 7527091336166825705524) (lf 57727112241189) (lf 57727112241189)) (node (lf 5167939596) (lf 1103503968992739416) (lf 5167939596) (lf 5167939596)) (node (lf 57731273498665) (lf 891803992664358950) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 118209782210711) (lf 8264961083723387158552) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719399) (lf 8855392018564662329398) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 8781541966586139164680) (lf 48933972254741) (lf 48933972254741)) (lf 679987)) (node (node (lf 18143888236565) (lf 8486313007608072929308) (lf 18143888236565) (lf 18143888236565)) (node (lf 135252212498582) (lf 9150611997831264501844) (lf 135252212498582) (lf 135252212498582)) (node (lf 14564384921) (lf 6494001592850987663380) (lf 14564384921) (lf 14564384921)) (lf 3211529)))) (node (node (node (node (lf 286739) (lf 3277079) (lf 286739) (lf 286739)) (node (lf 990879889489035404) (lf 9150593952646429409308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1531963) (lf 8855446081551400173658) (lf 1531963) (lf 1531963)) (node (lf 122610379350171) (lf 7231844335302459260950) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 42334217707533) (lf 1035911484024225803) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905424130211) (lf 8486511172588747358248) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182341) (lf 1103500666297057306) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023779) (lf 747685506053357600) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004497941) (lf 7895909108658213191704) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318121808009) (lf 9150503893848021368884) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695943) (lf 666607518621007880) (lf 1695943) (lf 1695943)) (node (lf 15235375275) (lf 7969885249331675054128) (lf 15235375275) (lf 15235375275))) (node (node (lf 48929945329673) (lf 8855392002071987912728) (lf 48929945329673) (lf 48929945329673)) (node (lf 3288703017) (lf 9150620988537844842550) (lf 3288703017) (lf 3288703017)) (node (lf 52232775720983) (lf 6493929530858903093260) (lf 52232775720983) (lf 52232775720983)) (lf 974903))) (node (node (node (lf 872488965) (lf 3260711) (lf 872488965) (lf 872488965)) (node (lf 10671579287) (lf 7527082322370501181480) (lf 10671579287) (lf 10671579287)) (node (lf 516151) (lf 9150666049822886068324) (lf 516151) (lf 516151)) (node (lf 14832853149) (lf 7305703369191469744150) (lf 14832853149) (lf 14832853149))) (node (node (lf 253969) (lf 1116985075625295912) (lf 253969) (lf 253969)) (node (lf 8412490009117514285188) (lf 9150395803058917769260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630405) (lf 134701181108260) (lf 1630405) (lf 1630405)) (node (lf 130307497435301) (lf 972865487422292000) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 117108257235077) (lf 8412471985918548705304) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550774955) (lf 8855419039062914973748) (lf 12550774955) (lf 12550774955)) (node (lf 1974477) (lf 6125039683181291503624) (lf 1974477) (lf 1974477)) (node (lf 1957999) (lf 8191327255104513048646) (lf 1957999) (lf 1957999))) (node (node (lf 720660063086346376) (lf 8486529178191163850776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080961229026328720) (lf 8855392030659290234956) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068439) (lf 738667311682322444) (lf 135804653068439) (lf 135804653068439)) (lf 1153058410315284696))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 123705863954585) (lf 8486322021404397453352) (lf 123705863954585) (lf 123705863954585)) (node (lf 1597507) (lf 1103464381473275916) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 8191264178321450680342) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1695919) (lf 1035927976698888203) (lf 1695919) (lf 1695919)) (node (lf 127005875314855) (lf 8486466138791496826924) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980291) (lf 1103503967247908926) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 8191147093527231856678) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 84023517546404981246148614) (lf 7896017195049270280216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 130304007577771) (lf 8412553067204515938358) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 7305703361494888349704) (lf 14295916739) (lf 14295916739)) (lf 132507192107185)) (node (node (lf 120407060603027) (lf 6641602571436743295004) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309043) (lf 8855401042256591503444) (lf 4228309043) (lf 4228309043)) (node (lf 53332287332377) (lf 8781623033578455236620) (lf 53332287332377) (lf 53332287332377)) (lf 7382745150))) (node (node (node (lf 9740061028098481635332) (lf 3162479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11476967587) (lf 8412670153098246389800) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565910645915652) (lf 1103492969312894996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332622901280) (lf 747682207518474266) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 11879587985) (lf 1117010363385823243) (lf 11879587985) (lf 11879587985)) (node (lf 2751782921) (lf 8264961099116549947444) (lf 2751782921) (lf 2751782921)) (node (lf 13758980237) (lf 134706147213416) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642341) (lf 999890383721447462) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7896026205551489900678) (lf 9150404799263056248856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243499) (lf 8486466144289054965814) (lf 4228243499) (lf 4228243499)) (node (lf 46734747664404) (lf 5534689831825006821388) (lf 46734747664404) (lf 46734747664404)) (lf 2007251)) (node (node (lf 17594132414484) (lf 8043600157037493141532) (lf 17594132414484) (lf 17594132414484)) (node (lf 3691421721) (lf 8412697199984778100822) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 7969786154746709934100) (lf 123709622493337) (lf 123709622493337)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 4228128799) (lf 9150620974244193681436) (lf 4228128799) (lf 4228128799)) (node (lf 34088820293658) (lf 9150612001129799385178) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245066955) (lf 8191075027137100775446) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000833945388945089052676) (lf 963856091224653852) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413531813) (lf 8855464068462118993960) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736546106338197510) (lf 1103489671583268896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 7305703374689027883040) (lf 1892579) (lf 1892579))) (node (node (lf 46732801122309) (lf 8486204919017992585240) (lf 46732801122309) (lf 46732801122309)) (node (lf 92919873962120) (lf 8486457135990288580660) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 129757540335786) (lf 8781623053369664536624) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5972959257) (lf 8412679151501408124952) (lf 5972959257) (lf 5972959257)) (node (lf 7583703081) (lf 8412670162993851039802) (lf 7583703081) (lf 7583703081)) (node (lf 4353854988144777773078) (lf 5903651734897633214476) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 16712130791))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 14966579351) (lf 8264952085320225423400) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309471) (lf 1103469878763061256) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832804045) (lf 792716004769005590) (lf 14832804045) (lf 14832804045))) (node (node (lf 647199) (lf 819754097288069172) (lf 647199) (lf 647199)) (node (lf 1368103) (lf 8412535047308448284716) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 1103490771497566246) (lf 1630345) (lf 1630345)) (node (lf 9003074083391570215076) (lf 7969759141945038684196) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117110136348821) (lf 6641602569237720039448) (lf 117110136348821) (lf 117110136348821)) (node (lf 837765199746654370) (lf 8855446060660679245876) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1974497) (lf 8191075019440519381000) (lf 1974497) (lf 1974497)) (node (lf 16175194319) (lf 8781650087062056714310) (lf 16175194319) (lf 16175194319))) (node (node (lf 972865490711134344) (lf 9150620972045170425880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3959857203) (lf 8855446073854818779212) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 7010528436916257636364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140754200461528))) (node (node (node (lf 73735) (lf 3293511) (lf 73735) (lf 73735)) (node (lf 123705863905425) (lf 7822257249148155150376) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277955) (lf 1103486371706159116) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162911) (lf 999881587628425238) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 2214731789) (lf 963886877550231636) (lf 2214731789) (lf 2214731789)) (node (lf 6715398561535624495238) (lf 9150566939844758159404) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698504387) (lf 1103503967650562116) (lf 14698504387) (lf 14698504387)) (node (lf 1108016365720846534) (lf 7305766428382346068006) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 100615582834835) (lf 8486313005409049673752) (lf 100615582834835) (lf 100615582834835)) (node (lf 130304007577765) (lf 8412634131997808754742) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 8781442887394336833544) (lf 14430134419) (lf 14430134419)) (lf 16175177905)) (node (node (lf 120409073901723) (lf 8486276978811053899804) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 8486484175180238897236) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 8191029990041315360788) (lf 123709622509781) (lf 123709622509781)) (lf 141303889133792))) (node (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (node (lf 15235113123) (lf 8043744278822639026216) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 1103469879702585366) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321433) (lf 7969786158045244817434) (lf 15101321433) (lf 15101321433))) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 26940786647049) (lf 9150404814656219037748) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758931085) (lf 6124949611188743929864) (lf 13758931085) (lf 13758931085)) (node (lf 13282196226605860044900) (lf 7969849217236121141290) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1677910037) (lf 8412553050711841521688) (lf 1677910037) (lf 1677910037)) (node (lf 7449600047) (lf 8412697182392592056374) (lf 7449600047) (lf 7449600047)) (node (lf 121510330785989) (lf 6124985642184786214924) (lf 121510330785989) (lf 121510330785989)) (lf 135256306630866)) (node (node (lf 88521223397525) (lf 8265096193911231774748) (lf 88521223397525) (lf 88521223397525)) (node (lf 991287) (lf 8412724221582542372950) (lf 991287) (lf 991287)) (node (lf 16711950553) (lf 8191246162823429537812) (lf 16711950553) (lf 16711950553)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3211553) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 7822194198753371848744) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 8486529217773582450784) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 7305658333195195957270) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 95118293049477) (lf 819747500218302504) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229469349) (lf 9150666016837537234984) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165251) (lf 134700912672800) (lf 13893165251) (lf 13893165251)) (node (lf 1859747) (lf 7231979448788838760480) (lf 1859747) (lf 1859747))) (node (node (lf 117108257235091) (lf 6641584554839210524696) (lf 117108257235091) (lf 117108257235091)) (node (lf 90067113590792198824411146) (lf 8265105214304626065460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 7969669054559328321544) (lf 16040845519) (lf 16040845519)) (node (lf 1941709) (lf 8191246185913173721150) (lf 1941709) (lf 1941709))) (node (node (lf 119307280507029) (lf 8265123213309972791320) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 8855401027962940342330) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881991) (lf 7453178237092054122508) (lf 122610110881991) (lf 122610110881991)) (lf 16577781943))) (node (node (node (lf 4630814725) (lf 3211569) (lf 4630814725) (lf 4630814725)) (node (lf 2214830105) (lf 9150395800859894513704) (lf 2214830105) (lf 2214830105)) (node (lf 105015844126878) (lf 1103486371437723656) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826911) (lf 8191210135125922136086) (lf 1826911) (lf 1826911))) (node (node (lf 1302673) (lf 1026919680147488820) (lf 1302673) (lf 1302673)) (node (lf 88859811084653856798556166) (lf 8486421102795223040044) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564237449) (lf 1103486373719425066) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616103) (lf 7969849213937586257956) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7822230220957885309074) (lf 8412490000317058220056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069697327248) (lf 7010510420318724866056) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 16040911023)) (node (node (lf 50031738724379) (lf 6715371533333206204444) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187621) (lf 9150611993433217990732) (lf 3557187621) (lf 3557187621)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (lf 2007277))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 1008894837821472912) (lf 8855274917277769089064) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624729795) (lf 134699570495500) (lf 13624729795) (lf 13624729795)) (node (lf 8265145767599913156766) (lf 7010483408616565243930) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 3288604689) (lf 1117009264881107028) (lf 3288604689) (lf 3288604689)) (node (lf 8486322024707295297670) (lf 9150611975841031946284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167988804) (lf 1103503967784779846) (lf 5167988804) (lf 5167988804)) (node (lf 1108016365720617126) (lf 8781505954281794551846) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 118209782161559) (lf 7527091320773662916632) (lf 118209782161559) (lf 118209782161559)) (node (lf 1062944631225090188) (lf 8043735279319965663286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 855758702970912776) (lf 1744981) (lf 1744981)) (lf 974931)) (node (node (lf 981886983952629915) (lf 7896017197248293535772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135801968320663) (lf 8855446078252865290324) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 6051252713483388846100) (lf 15101272279) (lf 15101272279)) (lf 3260675))) (node (node (node (lf 11342651529) (lf 756688309341978648) (lf 11342651529) (lf 11342651529)) (node (lf 29140078370853) (lf 8855401018067335692328) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 1103490770423824406) (lf 15369609413) (lf 15369609413)) (node (lf 15101304993) (lf 7969885237237047148570) (lf 15101304993) (lf 15101304993))) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 57727112224777) (lf 8486340042399976734772) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 630578721601978376) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860028456) (lf 8781623050071129653290) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 48930482233367) (lf 8265060162915189489688) (lf 48930482233367) (lf 48930482233367)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (lf 2007221)) (node (node (lf 88521223348365) (lf 8265105201110486532124) (lf 88521223348365) (lf 88521223348365)) (node (lf 991285) (lf 8486529212276024311894) (lf 991285) (lf 991285)) (node (lf 9150593986187843240088) (lf 6493947550754970746902) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p44360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217e425885e9f2f01147cb40818086020285cc4c1036542de0138490a16b08cc85050b381fe00aa858c7ab16a942be11480d0a15b00a424850ab82ae0422854c26d055d429e25485b8906f20dc192508996f60fdc60e47ff80b6422205dc7ff01752d462168b50a14b03cc851c50f01a14286079909f8a22034284dc1a50b6527ae21789ea901b1474068480781d60342040c19d01011ff643888068ff3015c05d80570ff21ff443c88770fca2034034909b02954276073820ea1370b841e682d6a133021c8185097909e1f9284ac0e70155424e07380a4a1231154264500da01a02ea7f2c36d1fc9423e079908aa11b214442dc87b10b5422e1bc80d0a1130f44162508780ae02ec3fc88790fca01b40029068a10b0e940685083809a029a807c0f32101214e05d900f029901ae05d87f90ffa21e443b87e510a601ac0038494a103018c1bd80d0a0f70874042907aa0ff012c056507d87ae20c283dc0fb20f30f5c81850778a62034283ac0c3076141ce0178098a0e31fa441c506f8a6a0342401c803017541b602b817b02991f7602b87dca0d71fe405d407180ae01c2834c2b5057d419e0c08830948310b45204b49885e2d22832c17b01b60bac1b38830a0c7015c035501b80ae00d40354ff38e860ec2418c0572036218c41882bd001e00147f9501b80ae1fb4408901aa01b4034161483d90c620f242cc84b10b1418613782aa8ff71fec05d48058062015c06d81e700d6201408c505f809e09b4155505b80ae035482d505d817e0ea282dc09500d61fce3f487f2a0b303ec0a5431f88260c7a82bc5470c82181a7edc0631fb54156043831ea0a70dec1d4483b90e220ea3fbc83d10c61fda828c0e506aa0ea2816c0e506aa40b2827c37b05ad405e05f80c5202d3f6e1bd8fdaa09b404441c4801900202ea825c3b7082d41263c690478c8a1f32221c2310885411607f81e2a0870e2c21f5041877210cc20b500781c6401a402c80510f61f9a81fc0e90342020281ecad70c8e2b4281dc51301a140e628f8662905303844145037817e3f7a7fbc05f01da020241bc0bb1fee20da41ac879106940d633b85b8a06709ac36182c4905b21dc416482190421fa643b87e8a063016405d900f02a540be078868304bd20fe41b883f07311fc643d87f0a05b012c052502b85160c4a80fc08700b609ac80f8321105640a643d8836a01b4034416500980b6407a4ebc04d015120a602080a48fc7275c4f3828514211f8642c80bb0fc6200a3ecc82910621f643f087e510ae4022813c7fd01751f7605d87f90ffa1f643ee87e510a64026804806ca04b02ec24b87fd204721dc42950219062218c42b501f84d60afa80ec4550b26127280dc0690006052a41fc87b107d4066115843ea02f010c04050158a1a0342809d00f0175402e80580baa02321dc406500f901a403643b87fca0171ffc7c7814aa013001c24b500783fe3f7a404c8791011401602c803301b605ec7f0c06901763f843f2500390e22062800c231087d3ffe1c1843e9fdf3fbc4144ffd8436052a7fdc87910513fe602f8080902b21ec40a4fd7817e3f5a427c879109d3fde43d87fa903b20741244ff581fa05a2407c80f10e220ba7f9c14b00d23fc64048fef90f21f927f6c87b10093fae1e1803b050d3fa63f088309fcf0e1c1f342b5906202ec3f08800855b0ab400d82b49fcb09ac15e4fe38206078a7f0c8790ff13f7e02480a49fbb018c1c38fdb84da0b5a7ecc063070e09b416c4fd7818210fa7eac7830f9510f600e8029055510ee21e80cb08753f4e3d0815f07c93f463be847d0c6e16023d9c77d0bb61eca7e7c2750eed3f3603f83189f9709043374fc9821606d27e3c15f07cd3f160df81ee9f871e0c3e64fc182520f263bf83c89f7f14ec06847b58ef217943da4fbd8f363e827ddc79b1f693ee63bc87d10f5d3ede1ff8aaa9f6b1de43da4fb39f1200aa7d8c78d0f993ebe02582ae9f5b1e3c3e64fab84a204ac1044fa98efa152c2ee86390256160a7d3c77d02620f227d2c7790f2e1ec27d1c0ef07513e863bc87ae9f3f0e0c19b4f9d8ef61ac43e185809f3709bc2134f998b5a169c0844f9780be03ac18780808b77117c2dd4f9581fa04ea5ddcbbb177b2ef437186ef17852ef65e286e517812eee5df8bbd0dd22eea3dbc7d30f6d3e4e05f80c30cc53e4642a8f8f90e2203a7c6c22d0cc53e2e064802a9f1309c43bb4f878a3e03427c2c1010ab937de3b887750b6d375e6fc8dd70b2237da7c1c22d0cbd3e063cb87b49eff190c3384f7d81fa04f2130c0bd018a097212dc261017e096a7bdc5f70f6d3de63bc87b69eef0ec47bac0cb04b93dce07783ae9ee30474148802a8d0b0dfc3a045bb8a2a13622dac5bb0ee616d233fc6850cfe1f127b7c77f053e1ae27b4c4af0b69198622c8f688cbb1984066865c9edb08b433d8f6b8a22198a7b4c4e91ecf143426c4f658aaa155c3b783c71ec70aa414a802a9ec318ec3e24f5f84e60cda7aec6330f893d6e3b9822f04620f927acc6d31e8d3d5e080810704113d56293853901a13d4e08381dc9ea31dd43b986dd0dae0e2416b4f4f9e9e2f7c2e18bfa9e9f171c2e68bce9e9b153c2a8802a9e970e543a64f49877210ac20a4f4784e60e0416f4f458c823d0e2a386049e830fdc2038a4b0b8e291a79fc3f7080e294279ec3950685) (q (ReplayFast.packedGroup 6 0x138c46a43f990fa102c12083f9080622a444c88cf118618bc3d0877f02660f1c30f877708ce43d21f8c3f1119e46c63d0815f235f179c2db51ad8a8215aa8d5c6450cd946760858085010646740f98898a3531e840af85dd0b6d469e0e8862089c33f442c088d508d613828d2c4831f39468e8ce8898a343190c3045191810a02242a0854d2321467e042808922f1467609b9198a3371a54349802aa3330ffc4615197847a19d28cac54d0c3d462e0418087231542161ce9084a3271dac3e251918c1623c212ac255049a03428c7c12b0b054636459918b872a0d128c4c29f078d461e1978712a2fb45f444c441b876e106a8c2c32f0841460e2f88fb8a303022404184e2a2ff04dc1e5517d810a020c0f8c24503e145ee29e80d0883b1dcc317862103a2234c3d088cf08660ee40428087083945e62a2860a88870e0c20f8442a2ef016c42b90231fd2409c00582bea2eb0224282886ca2e7038c068517180320aaa8b7c62d0c49448e0789122a2b7115430cc497212e01b22d3c51b044e169c8ad861904aa197a8b6c22d01e2427a8b5c0590b263dec7c88152a2d31dfc3bd82b0a2cf00d406e830500d9026634b87108073036426e80390131459631a820ea2c7425c83151618082029a32cc6590aa6187a8afc22f0206076a8aec72d09f9456e30c8f5284930f4c0a54119812a046412451598f6e09728abc22107ae052a838c0dd05d60db41359070a2ab154c314864f0c3d454e07f822703ee076a8a8c3c90559453e3d586fca2071c74881514d83b6077c083861ea2970cec133883ea2770db4135841307ae44ea8a4c22904bd431e34f90c68d931b243678776a28f18e43e2514586fa0eba8a1c46308c21dda41bc08706de104c41b51418d8201bc89fcfef057d41661eb9059101e0af289ec03300dd41368268324a27741ec19251398ee21ec207cc0f9007544de28d84aca26b018411a80d0a2673fec8945131846e05a2897c71f0e2d44b600c8ff8a2571a44358512987a23f92857c061215d1d663ac87570f89449e34586a8a24b00bc83151238cf60972890c6370f89447e209821d03854476213843ea2370df411c90a09f0f08e47c35119878e051288bc7410d2e1c5a88ac5d90a963f42889c4510929444639b80d0a19303f40b8481f846a018486440978492025c08cc7f1103d00ee01d83c30231443e0098496a21b147c87b510b879a0b0a884c3dd0eed441e1b386bf220b1d143994f8787163e1a881c6910e2d44061ea8ffd101e0b0a87fc71b0e2d20864108248a1fb0f547fe50fb876e105227cc6370b050816073820509f2029a411cf89055d11be15f882b1066208c42c886308de12642e186faa1f3164c0a9481d90da207287bc38b0e8143d6090828d005543ce22b84aca0e30cf40179070a1e3162c35d84aca1df3e2415950ed9fd21fb4038507ba0f620e2875c50f095943a611a90e781fa05a2872c38b1019438e23f86b0907f0d9441f8320a1c31c7c3e250df804a0f2415950dd87aa3f944078ffca0e30c848388068a1b71c841ae50d9831a01a286bcff100d1431607180a7218a097286ac45d08b61dda869c0691fe23ff2868c38b0881433e3e88f78a14b03a40d380431ff120660f58818a12319ec12f507b905a3f92839c17b1ff941b60b5906b8f420f8a40cc0f9103141a61619065a042125a3fcc0630ff119261128648a0b7016c834500d80b640323ecc05d0fb1401610a90049ee304b47b8481986de206218fc087063d40ce0449090a03f0dcc83d501d80ba40ca7bdc5032039201607c88049eef020c82d487b81de3dda43cc065214921de10a906c90eb08548324873810641ca438c36d203d21be3bc8f7a80db015c036406980ae01a2037c05700dd070e04281c2857b016c15e409981060262190c0870641071604281c48933017424c449780ba125a04ac0830129125602e8494893b017424e449b80ba126a160c05b05810b1602d82c4857f016c15f42c380b60b0a0a9c05902a5053602c814c829f01640a7415180b205420a5c0590295131e04484c6812f020c04b4325810e0c92264c08909910c8e04383228f5f1de43d7408180c20202434c87710d121b643c906a90d721e4437484b909621d2431c84b10d921864318872909b218c435482790c6209a1ddc8710775211e4388860908721c442347db90f61f6a411c87b10991f7e43d88228777210c1dd40158fbe00523edc7db00293f9602d8fe49ffb03ec02c8ffc9f5718e47d550cd81c201047fc504f80c6413a81fc05f207d1ece3cc87b28f6f1de43db4f818ef23e02359c77b0d653d660318f5885af018c16b42df80c60b7a16dc06305b50b6603182d885bb018c16e45838efa160a0b4c06102d105be030816e82e301840b8416d80c205b20b5c06102d51ac63bd86b08d731dec35c46b58ef61ad235bc77b0d6d16263be85888b0b1df42c245818efa16022c3c77d0b0d0f2e3bf83ca8f631de43d850cb8f2e3ee21e3c77f078d3d1e0318f46a1930e2c81d4ff5845201840cd8ff4a18f1a7401550c589f619fa861c061045206840b450c18e5a0d6a3d7c5e50f321eba40cc087043a104c40c81c2a0b3087402d83d720b1192632386492061419e33c825a895b0194256483b85d6419a40cc32510762062833c0dd20cd42fe10d90bd87aa20c285dc47108d1) (ReplayFast.packedGroup 6 0x3c3fb40959036400c41e87f5063e001404a52b98c0607123fbc3650fed4ade10d80fb02a54ad607181f901494ace2aa92b188ce1dda957c19b02d54ab61b682c4a55708840a952a9880a0ff451f52a78bbe47dc7aa52a5881225b2951c20b208a4592950c5530ec218840dd8416a53f4a7c9508915022627e2950c10f022a262a94fc95513ca044458a529d80c2034294dc96b0dca25a294cc09303e94a5e3c287aca52b152c949c7a10eed43ae87584c2a52317c47e8528f845647c2946c7830f594a2e3b185650d514a263e1820b04120124054528789a213f2942c68f0d614a0e34883290e254a0604984e6a4ff1e842d9527d8c86181293dc72d01460d7293cc475090e00aa85bc019216d49de140838f069149d62f788e8a4e701340565271871a1d22937c64524d144fe89f806ca4db01fc18d4e279c860f44713526b8d161da2934ce3f07aa3b6a933cdfd03263442932c1491c2e064c69045f78bee3e822f0c5e1111d498e3b183cb24c3042c2b7525f8e461f1292ec07f0369496e3978718a4b317cc2c152578e5e1f2a92ac07f0bce12a426152538e6a1d6a928c07f036d493e085820ca49b1e748534c65822a3192925c6310bae46e2924cddf03d235d2923c6f10d4d49162e792438a8a15aa920c5430b8a15aa91fc795029217142cb523d805e01a291bc72706b9456e280915a9b3b48dc6ce523b9be607ac6e25237a46e37840f58da49b3b367472f52398c86181a6edce7b1d4607a46e248738aa618923f9c02f20c61fcc4394d9d9bb607b46ce523783ce07a46be523583d6369a919c38104e60b62918cff10295414e077830920a548be1bd826d06120b62916c2770eed48ae0438365100148a633280bf0a7d489e2808455093a423684684c8a44b19e4332522381e614fa910c50508aa1b0c24e521f8d86126a90ec0fb10a5486e1b98225204d486606c80df19e90b961728265050d485e09683caa42b060c0a8521381ca0d3405452118462107c0ed520f8f161f2a906c0ef04560342905c41909b148260779207845a0342902c3790696480e13783369aab009c8f28f4d0279351e6a38d5505de3b42900c0e9008a3fe26a3c30305d20c046a351ff8aaa16ac2318776a3fb128401551f780c247da8d3c553234d458e8b18494a3f736140c18d6ea3f31c6438f84d8a3ef01942da4e4d9c96393435f8e1e8fef0cf43fb5055809e05023fbc0950fee41528fac6d305bd47ce3f98094a3e30e0c06851ef8b7647b638f8712a3d703dc07d8d7090a7016442951e9867a09ac82a51e780a600aa8f2c69923c71e7c3bb51e186ca099c19d8320a3bf142435e8496a3bb08bc0818170a02708548098150a3b7107c7cf51d98852475e18e84208767039405443ab876603041d551bd8c76028c10751a1a34246f451f86f1167d46f637a86ef147146865a28a3d0de62cf28ccc51f0d0946462fd87b6a31b0f4c710517d8d161a9a480c5430b8215aa47ec7310f9523d60c38d5a91e310bc7d648dd8c621f12469c6310b01233e3cd84e18fa21ec220cc5530c41051607f81da827f051400c813e83e7022404181f311ea14b446741f3a2fa234c47a863503e6106447880850112020c8bc88dd23221382469c089010a10648d088f0916716043ba86b083e7106447881f31202021404488b311ea17b48bc88dc9167021404491a0883322cc47e8083010e46348cc841911a523e62a68fd08833074420c80850106021c47c832f1b35462e1c18440a30315342c048b38c5e475a20cc62f03e624043bc8419237a23f220cc62f010a021c459820d03a2106446948b3a31622cc051918091f318bc0fd88f8a3af07cc4808779237923e60f989010ef223e48dec7d11ce31c6c3e248f9810a0224043918109a21c7c31286231ce21dd438883850a3e1d0246ac0e70a7d230e3e887c49153039c054488f8f323e820f9c8a903e6235446e888f0b7e23a44788085011218c48d088f4915307cc46a88dd111e16fc8c88582911f230c47c87830f5a1bbc47e888f0a6e23d2447c8c311f21e0c3d686f31152235446e81f30812223c2f991bd047a23a447891d38c8619ba474c62b0a9a160a46ad1d311aa23a446188f90f061eb4377852f11f923a68e988d5010a02242e685c311ea23a48ea917911e147562689154a3a7230c47c8089010611b427251d1888e19ba8e7c1d1084d47362a68586a397057c8e4c7a10b79471e3d083e4a303460446a51c5890647062a58584918707cc20383ff1152470446151c3890616228e0c29f079546fe3ea87c4a37b07cc8ddc07f037146e62a58582a36b18fc7e151a38bd6160244cc4890d6d0fc615283c683e70fc4478810b010a0224041917903e6468c46e43f1a36a0fc447a810b113146de1978426913318a4042808303e622648cc88d3233e07447e1863f0c4146d608585410a9a154c46e88e92367170c2b551ad8d221c428cfc429233b07442115199810a021c20cc42d083121f62148422883b18b4268861e87f318bc8d343f1a33a23742e6866d0c8a23a431f8675021646b48cf88f10f061eb41fc888f0ae211ac8d9887d11f2107409683f1118521f6377846d11fa14bc46a441d883a04748cc441d8ef621f401586950d6a0a547c4841d028546ce23591b30c3e1f0c31688d508da23e434986b0a367022404184cd119f))) (q (ReplayFast.packedGroup 6 0x4e5e3ec81b6a72b0fac4685393885a10525cfc42d173d4e462168ba4a71f10b4824538da26a06ca9c5c3ff27130fac5c5448d891a4e1e15386b6a70b0ffc6175383943204545f65381880e28f29bfc731241d4df611380d0a0270164809537b8ee21ac29bcc2450ce94dde1cb874ca6eb06cc25f81aea6e7091c4845371896a1b6a9b7caf507ee2d124c3c5c7130d4db612281eea6d7256c1fb8946a6d317342e08b26a6cf0fdc45b5365844e0972982c5cd0b9e256a410c0db10414a8e31a92a2812b0da404a411981ae046287ac29d21e945061799140906f087441b50bf85de42fa86fc0fd21bd4b4e2839304806f035c01b46c58f161b1285ec2ef21793a3e9698e8ea6c7154c8d8521b80b6486a914c511245145ae111916aa0b30dcc82c483b86ce20ea2ccc7870b314c263909308a6c303bc8a452e380b64b8a95cc21f25714aa620492a8a50f18b494352958efa4a52172c03305c9487e284921ea41b0df4906523f8a8648fa912c22d244909261108248863f0dbc18f501d8a0240ca7bdc3712039201602e8f7a830f061c4024f77805e3dda8d1c63123454d6e317935aa63308cc98c468184661a02979d24b25e54a0e3909282a55f08a4957521981ba48629afc6e322f947d61c491f4a34f18bc8d35123845a448a437c7d310dd46b638e91ac8bc31f4c2f04205809208127afc3811ebd4d763618618a6b7074431153598a3e4d5e1c280d0a6ab00a416f53538bfa3de29a8c11324814d3e1419246a69b1e343e4534b8bb216029a4c5eb0a9a234a9a3c5e70b694d161bd82dca2c7009400c82b080d701ac000800d22c50b6e13682daa6871e7c1f353418d221c7435951f9a3f21c4a466c3d511991b7e0bd86dea1b30f540c082ef01ee00c486c814b016a02bc1618fef00d1436601882ef10223e3c7f487eb058602c486c4fdb86123f6a99fc45109311f660b790c90371186630c87d8a67b0604037533b84ca0b8c15e53398a3e4cde11c8662a55b09ac956523b809e050a4a4c40907fe25222ccc5c30a86166291ad23b1cf536866d092351ccd4cd66988d1f02ee3432999c6310b0534060c88d00a66303941aa83aea65f1e7c34786d6a65b0c3c07583b094c7101c531532b97d611b45e151f3805e47ca994c0b9016e0af44078150a2c303848b049d5808603f40ce813c93a327444ea846d13a54c9e13782aea64b1534310532384660512990c77721aa4c7e34d802aa63b17343d651f381aa47cc034531b8326036c03453198a2e186c33153178e3e1a742678710a62b03bc12c825f07520ec4989c63525b31f5496c531180c20f7c7e7877708ce00aa987c6db0dae0f7c3ce8170a61b08d4220530b84da0b7a984c32f06b5375668681811ba94c1e2e285c90b962f82982c08500ba163410f87e122254c0e98188d90b8e235a981c5cd0b86238a980c3b50ed14b1636192c4a5ff18ec10752fd8ede1dac2de52fb83f2029a04bc5450ad100de01b8096a5f319dc300865ea5ef1cd436d46818c36077233ec67d0d014bd610a80df10a51a0634087c49b4307b40f38da0a5e7018403285b5019203144748662a5e3088c977c59302994bb611086dea5d70d9c05d52e98f420fa204bc1ed012d4b9e35887750b0d4b9636082ed06ce037c8bb849d001a004c96552e381060d9c06c8802a5c30194031879d0db94b7e1eb8874904305ec41080688d8b1cc436252dd8e6210bc90752db84d6416a804c36d20114b6639387c4a5af21548118f8f204e00240a652698d1e1aca932c7750ee216e290ec85b10551b7e1b9907c8db71b7c3b886da9a4b1e0c3e44d0589a21c42681c42d1f8533d610d921c99e733cc6828cf103d2340a679ccf319ea07ac6924cf383da079c6794e23818a02f40b9825f1c45186600980050c313cde39186b09c47018402f8e229de3150c2b44d6380ca018402f8d691a4216446b14edb885e3b6a452c8a51f6a229479b879b0f2e031c062806300c23de43e884411de2233479dc42f24d13cde06480c500ca018433286630f32154c2dc4d13830a344a711cd311c460624746c17d1a01388e0308d3100be374668981771a0934c60c9818d03023742479c2c5101e054a452cf3b0fa24b5c06280c90bca199471185bf00ca018c02f92d525b223cc79b87550632499445282b91a623a32932c173018a02f412f48f3818a0324332806100be23ca79dd2d7018a03242f286650b7e018402f8ef125aa4b64479c8cd11e6239c9328673847a19ca711c06300c2017c6a281811c453bc606480c700ca018c35d87411dcb3cdc7778ee50d7a3bc279bcf3b1e6a1afc79b4f3b8d821b0c79d52d78bfa4b5a96cc06500c61e5c34b86dca5af4b544788882a5ab018c030879b07cd34c612388ca9a5f34bc1768d30a5a70bcc1828e869d1b018c02f8e8d1a6e0bcc75952d186960ea26f8c62f0f8934266f88d0905e6379a967c06300c20f9a937c68f0db9355e1778d56914b228c45280c9018e031403180610f621e6c44f84410cca10bc93752cd8e1a1c3c36b52cb86ce416a85ec18121791f663ec82bea5931dd413c52c784ca4b161ba82bea587050409d86390b014b0600e802300523d342c24e8f9d3a0bac74752bf92360ffc48452bd8e7a4aee34b86d689e713cc3fbc45909b11fd6077825d04b219e40da409588260cf404a81c30006) (q (ReplayFast.packedGroup 6 0xff41f583fb124156963b98fb4ab47049c050820cab430a0448f559f87fa56761f5896485730ae4363559b88fa542283bc52120ed2036032880cab3316fc33755978376415aacac27b078d564e5378405131556461f58b5cab1f450c256558d88da025aac5c5b70b72146c331558988d63cdaac3c209041601240a0558581861992ac1c0f3019e0ebaac0c5551ec555fe2038a42aafb0fd4525557b820a05b2abcc0f104be55de066853eaaeb15542508468aae7190c7e155718b8246aaab7c5ff21d555962e79564aadb0e443a4556b8aaa1ddaab4c5450b9a559eab1856aaacb091c337556382160f22ab0d53d2abf0134106555d87d62deaaadc423231602fc1159288a317109c8c58422aab30e543a45557890e1ad2aaac42926fd554e3988748aaa309b436e554f86f210823dac7990f6955363e887aea1c71ca487151d1a3a23f0aaa0c79d2a81552e34794aeaa931a3c35a554789524f62aa2c79f2a81550e3919268aa8312a436e553f8a8a181aa9ec209041a038c05452e982be4ba2a9dc77b0d1e478aa9cc545247154de15086b8aa6b0fdc2038a2aaa671e243c28b64aa630fec49a536baa2e4daaa97c5110cc954b628b8664aa57017c03081b6aa53018402f81b49f5718e40958fab13ae0832a93c95b07ea2bdaa92c1370791548e3dd86b0aa4319143218b1caa3f10244a9551daa3a254c2e58b1eaa3b174c2e3894eaa2b5454211951b84560822a8cc9450b922b42a8bc3ff07d60ff44b7551584120834071825eaa271ca4358551187fe543e1f583fb14a55436210870b0eed4d2e2a586392695542e2a5934aa69b19149a655098c7204ac2f98588aa0f1e7c167868f0db154163cd85f11f69540e323934caa031e6c2fa8fb4a9ff1cc43748746a9fb0ffca2c54fb890652d2a7cc5172632198ca7bc239084553d61c486dca7ab1ca49ea54f38ef61ca47b054f18c8a3492a77c78d0f9553b61f583fd12cd53ae1fe89a8a9d310a4a2f524f8116493aa73c5fd1f0153963cc8fb4a9c71dd436c54e181264f02a6fc73129bb0e543a554db850a1aaa7e5c6451f95536614286a8a9071e2c3989482a7c7152c9f154d783ee0772a6ac7230d71501e3219406a9a710bc8244a23850a0a0c51153e38bb64f8aa68c3fd1349533e3b283c4a99b091422654cb8f3e1a6c3bb54c98c8619b2a63c04901ca0292a62c6470c862ff2a61c40912ad52ee3ba8773297553062038a32a91f523c07f8426a97f10bc3e654bd819e5022a5dc2d30dc152e63238bf6a96f1a5414786b2a96b1c8c94254b38d2a0a4c35954b187d62ae20f8c09303e152be3ce8776a95b10d421054ab8c561534029804f0b0d52a62df867490fb06ec43e54a78ef21e6c3bb54a5864e49eaa51c3a306c152862a2949f8a862fd2a4ec7832639526e3c587c8a8bf0b3ca2f549987821da2a4bc3c125161da2a4ac3fb1515524e2038a34a92317345bf548f884e50840ee548d8f321ddaa45c76b0eda1b5aa44c5931b0d521e4268856a90b1314a1f54838c8a1f22a40c3ff13e551fe2e68b34a27344e4358547d8f323ee2a3dc61d0eed51e659c9049164d51de3d0815f0b6d51d61d3839f01a151ce3ce84a90b6551c63cf87b0a8df091411f8952a8db154c2d944e3898a138a958c465256151ae3cd87b0a8d3170c2e68bf6a8cf0fdc55054658fa23e92a31c72f0db551861da83c4a8bf1e7c1f1434781260d1aa2ec09309c950be02580a6a7e74fcca178b1aa7e70ffc9f9545b885e2d823b3c767078950ae1ff942aa8b30fac5c2542d8dca4a5a9d0d3a107fe50b2a2bd41d13d151561d1829b06b5514e1228427084206ec21481f1089a022c1c6835c8ecf1d9c2b7545181ce029aa27c38d089951363228fc2a8970fac5ad54498746511e18d916106c151161fd8a68945f101c5175443a4f21ac2a20c55b03b21882a1fc46d09bd50f62368570a877150c2b554398a8650de2368568a86b0914a19c6450cdd50c62e38bdaa85f0fac5b4542d87f62a4aa15c3eb13e550a61f58b7ca84f28fc1f98af6a84b077421354238a8a150c5f749ff8b8627faa10c4370841507e3c1878b185950761fd89cca837190c3e65419884e505e210823103b95056122823f134d504e1228eaca8233d342c0858308b2048c015540f8d121ac2a06c78d0c8e1f32a05c3fd136550260668440a16716042c184592165501e3228beea80b0e0c800540387f62a7aa00c40714614ffe00e82b0a7fb1de43e987c4a7f7155401553f98ae215a41e1928aa7ef057c9a353f58f1e10bc3e553f387ee2ba29f8c3f715d94fbe078824b01a14fb61158422a7d7072410553e981e2082a9f3c40912a94f963ce85b2a7c71e642d953e185c61b1a9efc3a306254f7622c86b0a7b7155c01553d98f3a1b5a9ebc7750ee216ca9eac47f25094f4e14d86b2a7a31cc47ea53cf845e4f3608181dca7970fdc57753c98c8219ba9e3c1bb08454f1634793aea78704549e0c24503e94efe14d86b8a77b15142b753bb8f164ee639887c8a76f03cc1d853b5848a19c29d9c43707c94ec618c834b062d4ebe3cb86d6a75b0fec1f58a50978f190c3228bc6a757151493e53a980564e9e2ab8776a74b191c5fc53a381fa0f9a9d0ca37080e2ce29cfc55702ca47229cec2450cdd4e6e1f58b72a733101c51c48c38ef2230a9bbc6f126ed) (ReplayFast.packedGroup 6 0x5c163b98108acd700ac08d81cd0aae59aa070c0e1015111ee349847b0d612f4e5e98f0508963a8a04ac0d901294f2ea7e93caae0710b43e656558c5e5952a8bd36b2a2d5c063d085b8adff0f8418486b32dfb1dc41f256fb858e09e2b7cc2cb087d5bde3c19636adeb1b443bb495d885a2572b79c239087d5956b2a86250cb208cc06856f18f3e1b72b77c15d036d5bb62a6855103c5545631c8f4d2a2a00aab75c22703c55ba6107820b01fe41525e3d4c5178e3042b73c22b040d5b9601581cd08455b8e2aa8468acd70564084556b8f4255aa855c11b215554c6a9883ff2cd55b860fb96df884608ac8c55445a88a2c3ab6ec2ab2db709b4aed56d98c9e1062b6bc12b24e95b5639a8712a74f1e749d34ef38e461aca75bceb71de636fc19f8eba9d6f3adc19d83411b713ade6d6833d1d6d2ac6217842d15615b4e2168416ada304a412f550f839e543ab67c55325255b361bc837f0e255b2e348872324d21cd4b64d2050e255b1e1bc8336ad8b08bc0b556c380a61ac2b60c72324a54176065905c87533f5c1be83a89bab37540c681771a3d5afe117810302d145c60129170ad7b116401556bb81ee0532b5cc46509b15ade1f383e32d6b08d40b555818ef64a4c3bd967b2b0159863e68fad2cc1585e05f9616ad671cbc38956b1953a0fec5a156378f1a58dab57c12903695ab60af95db2d57471cb54c38705b154b6a968624ad4f164c67a56a58d221c8c8d6871704de5a32b51c413124542fe0c090bea0db41b41f056a18aae0422a4fd613293e2f620e5c1cb0c415456b3c8123039a042410481a32a295a7e0e484370496056c11d568fad1e3d8ab4ec37b0db129062178a40ad372c9cb4cc3fb150150061ff9400ad2f3c1475f833b1ded5a562168b9aad270f9cb48c1050eed5a3e09083c8ad1b1c5c39c8336ad1704840155689846e06da2d2c5a50b3a1ddab43c15703613b3e2a996549aa73c246af82eb1db935166a98ecf060a35126a9c2ed05e6354ab42c38905b15a0e0fc81fb037153061ff94c0978f19145fa4995978e2652b40c1cf0c4928b61ff8407145959fe0e5824b0411071e0e3811b0496081ab3ec1c7040d59ee3d093a6acf318e47a6802b0246160a8dfc635237d59de0ad81b0aceb1f3c9078c1b0c86309ab39c24b047559c61f58b54acdf04a41e54b49885a2d22b36c5cd168d59863c58b8e9e0f4fd4b3087ca97a711142238e98932b2f243238bd29327264c4cf8647132929de322864314ed3a6e74d844508963a9274dcf07088e3a6a035c05d00d558d63d18776aa6358d49549530acd74aa4203891eacd359a41f983f5126959a64b7840514a55716ae28b68accf10241fb84071241599653a83fb1635598e2179661885a2d52b2fc62f039618926a3cd47060e0c0c1788d3c9457569c51583f5123d4ff631a93fcacbb04043bb561b8f06586ab2dc0c3019a097ab2cc22d0cc9457631d915cacaf3d6c10556558c5e187ab29c25f040d20de1358836aca310b49bf564f84aa034404e92a2aa1f156c31053ddaa6a509a246c32f239e1a44390832f0e261c5c28c848d27ba1362a79c3f315e9509ea879426a4f72d141cb8a3e891b1a44390832f0e2e1c4c051863b29e6123493d84cf06be0dfc3a9829b05260ec405e80ef00560734105553587fe54d2b26c0170046017c03284910985592e2e5898eac932fb44dc85c518115646ac88b1095872b0c2e185d112752b0e56185cb1271591e1ff8b10ac8b1e7436c564395922b442e28944ac8316e489885b2ac7f0f842148fc2ac7b1b943778b40a6d71e94204936aac771dcc2c05639849a07dc8c556378f16301ab1ad2a912b558ce06080bf088158c65718285168558be1428283145145ee295917aac5b12a42ef84c2ac570df422056298f3e1b62b13d5e7078d58962aa92b308d1588e32791a6ac432b941428b44ac3f0ff458d561da72a2312b0dc78d0f1e2dcab0cc7970bed585e06186668bf71f4c2fd8fa0ac2b1e6c2fbc7d30bed584e2a2854717a114ce299852301a1584631c8582ac1f269c2e58bf6ac17171cb054faf84de3ebab06c5d31315582e2e98996ac1319148e85607a8d258162e38bcaa4b304ac92c56038152082ab00c3fd135957fe3ce8777263f1a6498f55fda78e181aafdc69b05921b72afcd4cb005557de16395eaabeb174449655f388ee161aaf6c10b2bd957c62048936abdf171c2e68ac2abd701fc18b552783a257ac8d35517aa2e549aaf6c46b0b1157ae32d918aa9a3534459855e98bb246e2af3c28d053a00aaaf2c79f059e1a6425186dcabc70fdc52455e187ee2912aefc44107160e1c36d55dd876a1e3c3b455db8f423f1aaecc5550d3252baaebc55523c957561ff8b32aba710244d34af187ee0ffc57855d187fe2c52a2cd4591671519e1ff9466a7e30ffc9f855cf80fe130aa25d44b161d50a6a148b30ab9b1b943798a8eab970a1456855c98ba2170c4ca55c78e4a3d82ae2c3f707ea2642ae1c4292819570618e8342aab706ecaad52ff81424bfaadfc3f512a556f62ed91b8ab7718fc3e654718fa251c2adcc04f215156de3af8606ab6b0e5c37887488bd317a4a7255b382ea38caad8c46b0d5156be3cd95ad8bfa3ed25f9c6430c8a2fca8ecc395089a4764aca8f3cab571e343c78b6cab5304ac2fa85829327190c3228992ab4f)))) (q (q (ReplayFast.packedGroup 6 0x4c82d57818c8a243e1238245121d41d61bf90750d09358e38e8d62aeff13448b7577d81fa05b2bbdc3f707fe2b9abbcc10b03715dde0af81b6aeeb04c41e55773894e44d2bb8c38926155dbe2d985b9046e3efabb6c05305655dae0159769823a0f22bb3c4b706315d9634c84ab0db946ce2a191b2adb75b6cb5657638dde5d863d6875d0d4d5d7e09885f30b093dbe391829f296e3dbc35983cb08ba014408e802aaebb18bc4615643ac8624f42e68938aeb72b2456d85cf1289590e2e985d115892b0e5619642aeb31dfc8f25757859e1e7cbaac6970db15d4e7a68580aea31cdc389574f89ae187aba6c4a90b695d167a38312ae87014cb5e48d589de2352b1fc0610846040c015561d971e0fac5a1552b844e03c480a5413844e076a9e9c453007e00529b3c3c905554c9618592f384da0b5a967c507222547be076805f0472427a87cc45f23de1a5c25650d987020342774c50108aa125213bc33704ee1c4276dc21b0299388e11190f89baf1c8434893d29ac71a4438948e18c564c92449c0dd00d9221e3f5906287df0fbc2a4806300c20ffc1fb83e7116d221634b918687df22141f788ed110e007c00b85f10bfa0502443c3ef11da221471185fd110d0fbe449854907de052432288a487df231496783ef11a1224e449854911c2018c03083e72c3923862fe88849127375c0a4488581920314332814900c2017c44281b5112623846b18dd791225cfc4524d638b923752470c06100be06d471188869127018402f81b51126221c2e98dd49127018402f81b500ca018c2e38dd52e7e358c7978ee91ca2375cba190d8910b032406286650292007c00b88850286050444986451ac62294b9780611ca2018c774817300be06dc17783d503ee07fc7408dcb1137035401790d29127152445c806300c20f9c1f588c8910b221447088a525e6221447088a5019203143328149017a018402f8d631126226c448812b2c7d226e2e481811ca1224e1ff8d63114a052403088c50b8e394444d889302565d1244dc14903ca4d9a442c14901920314332854d0c56188444288a52a56358c44d88c50b8e3b6c449936784c2504a76dc0611ca2463c0fb974d1101226e6b188a50a9a18ac310806107fe4d9c44d8edb231e07dc72888912e9b05ec7565367803e005c9b3563f84ba06daa95c8a525e74bcc47648858292007c00b8645117222149b3c1e50276018402f8261036d22162a68645112e463c1fe973e8a9315243cc88a502921e6c47186452e9d15260a4854926ce171c44292f387fe22e2442d63f04c205242a493670ba617342df801f002e54ac09d92f3110958fe2a493670ee658fcba0c1490ba6171c2df9303231e221ab1fc1490a924d9c2e985cd0f420fdc4638fa911054d9e46281490a9216fc030805f26ce0984b1f88ed0b9206dc44853678a921dccba68edb8b7e0524b9785c9231e22422a4d7510a924d9c45287811db65d0446f85430b293b6eba89367114a1524064858b018a1994ba98edb00c601840a4904908520f8276dc0c7018a018c46884411db55d4e9b388a50a9223149ca87810f3e23fc36187c8ae8315249b397512e8217cc2a49367114a23141fe8890ae8303242c580c50cca2294ba057518a924d9c452974ca6cf15240a493672e9a1e6c3cc88e32e9f0fac45c574d918a23b4b1fc7a127294d9e32281488a930ffc2a4814926ce1e8432288b88a93018c03083ff07ee58fc45b40f781ee15242cb574b898a1c428c7c639231d5d260df9056a4b318e492c57478be623a2ba2c18111015d0e3618d24ae83019403180611dd2394479787810f9a1f241eb86c311a21e7c47f48e18292191432188e0ae7f1914443573d89063cda471c6451191232e34586e50d4922260a181b482932224471814911965cde3d092ceae6b0a7c18b57338be65cca8fbc68b0dca1a9a47bc06300c223663b883e6917b0edc3b4414982920fdc47b4889829223dc444814911ee22f48fb88d903525cd246cd1f70b7e018402f81af021604c4a1d88d8ae6b018402f81af1f8209828fbc14911ee47dc444c409111147de030805f036e06d48fb812904c147de0a488f7117b0ffc45e41498292018c0309735114a18fc8fb88e300ca387c2c68e210bfa5cf44444149a5aa232c452863f23ee238cb9a806500c6164c2c781492e6e3b8ab9ad73507aa5cfa8fbc5e523ed5cfe452863f018e031403280612e7a222496a88cb2e7e17f49a388e3088216342178e3cae7f4b5446580c7018a019403083d1088238eab9ed2d507ea232ab9dc31d06b55ce63cf92ceae6f17f444451878e42461ab9ad2d511955cce2419180ae63120c942572f8b164c0c46f85c111ed5cb63699684ae570f24158483b87aa20eab6ac71b2da94576051915cab5318e4ad457298e564efa44cc72911314a1e38f9286adb318a4b6c550f8c5e543aa59c72b296546063159180a55f03f495745fb8f3617ea6aac0291aa91fd611587f4a017016480552d780b24b5a832c6c320ca4b1267ac08519e95c9e35894b724f15c96078903aae4717bc9995721872a1132b8fc297078d5c762a2971b822215aab8cc37f24115c5e03f815f0bce06d2a07c56b0ad20f04235940f0ed15c563218facae27059493257118f3e0b3cb87c16507cd5c360ab83e6ae170c2c1f35709873e0c64b83c3890eb5) (q (ReplayFast.packedGroup 6 0x1df44948a6b0ba22a0246bc5bf0ef6228446b94270b9a1744a7a94d9125e1bbc3728933253a24c2a7ac8a10ef61de43bf94f5022a468451c929d0dca28eaa7ac77b138e1bbc37289cb253a2722a6cc10b0ed61dbca6c85b900c21dec3bc964d2f5e14dcae68a8ca9b31f043bd87b929b2094c34385ad29e9536654684a92b99509e46b85bf11421dec3bc877f147e2a640898115126a5f6cbd78a9d0d165f8ca1384af096e3104a6c91f2a84f1dac3bc877f0ede16e40af9426afc71de429784e714d15f6e3bc85bf11421dfc51f8115139a044c49a88af2c9b042c3e0876d0ed61dbc25485b90b661b5cbed86dc91af16fc450877b0ef21dfc46b86e70de61bc4b2697e1253a468408989b8a53b1dac3b684a90dae1dbc2d9851f0b7208dc39d853b25395f863bc877f136e044c5a157df81ca083abeec38901a1593645086e70de61bc408587c10ef61db43b587790efe1dbcb2689032f5e468425481150b7216cc36b86dd14325f6e0ae851107125f569f7909da13a0342b26c10b0ef61ee43bc877d0f7e1dfc294853b0a5e5934bea8b43022a285cbee80d12fb61d6c840837d25d2509abeec76b0ede057412594f50b715f6e3bc877f168603441c4838b25d20fb45c757d58eda1dac3b784a90b721b5c0ae97d4afb31cecb9257d78e761d6abeac73b01a1235e46b87790ef61dfcbe9c3fb167d53d625b81b091af16fc45085cd0dda1bd446b84a92fa5235e3b7876b0b7e16cc2dc82370ef61db446b8511253a53d4be9c77b0ef21df4bc588db8a6e5eba46bc53b0a723082450c77b0eda1dac3bc877d0ede2284bea8be711b61bb437a8be311ae5f4c5f257d58eda1dac3bc877d0ede1b9c37986f117d6237cbea8bec91431dec3b6876b0ef21df43b788a114de29d437786e514e629c4beac4a92fa716e436b85b3046e147c39d8fbe91af1dec3be84a917c522e63bd877d17961bcc53548978efa1dfc46b8897022a22e2be8c78f08661f2abe7c7212f9b1a5c38957cb865e0cd415742b98f260ae2be4c09d06c1451e3be9146af8f597401557c58efa0f8c1f382352d264a540b557c3a2de4c8e991861ea9eb53d436b57c1809202b2bdfc72b054a49a2bdec29b2f771cac35957538c6e12242c05719acf600aab6ac51f2e314d6e268935aa9ef147c28b8098a8f708cca7b52e58aa65ae2969c62d0c3d4b0e2f584909a3b015c02c805d1a394abe3e1820aa353152c3d0815f0b7144c63be862b0f89430e314863503b942c631c975281c30104070506d809622a21a7c34f075541ae2a591a8a0d3492c31885d7204301442c04f03a8f6109a770c1d908453b4634b96d49d8f1ca435c4ec581fe04043104e9f8c72161a74bc735013139d61e88e749d2b0e14b924e938f820822485c91b07ee242a748ce6d1d4d3a1e60389b70b8a2faa73ac373058539be1619021267d0e4e076819d010203f41858393046e41b4898439381da01140ce84b7098202041858f97097a430c1c98e6f1cdb112c2238f089cc31dcc1f1439381fa0e4c0b68fbb1cc22f4c3d58197133a112c74d84470b1a3c0a731c6c11cc539861c98e609cc70dcc8344e6181fa05b47dd80611cc63a6c5e987ab0b1a3982731ce97088a3a82730c99d07fa2c9caf3829f2bca300c1f18c070dc61dcc3b88c0908d214dc26b8bc6872703f4030858b0f6a41acb5f81690196084474d8ec5255e39b473783931d221114749439385c2545c14b842307263a1c2228e8887270db47308e5f1d3e3a547518ea10f564b4c360839315c539861e88fe51066216473a8e63259e398273ac3d1082642c45e94e6f9d3a11147534e6da55e41ac3da858b05c239b4a8b95e7089e39d47378ee11d8e3b9c7688edd1dd60dbc06f92d29ceb39d496184471e414b0e283849510ae408c7f492c31df23bd406f921aa587016c1b68fe5204e0f4406f8f089ceb021c0428e749cdb41ac73652af84de00ac2aa92c3052e3b5621183369d8b1e74afd9765005539b62c595172bce0a3414b84230aaa0cdc2d9879d1cda111c7628f1d1e0a141c9724ec58f56065c4db844b0d823c0a736c4471dae3b547648e6d1d8a3b6406f836525a5430e07e90c320d64aba9aec50926b95ee606a806caf6f0b3c1894de38c6e16226eecd851bba07a46f150658a124192bdacd7f1aee3604284826520cb114483257b388a209ac2849064af5f2a6cbd78a99153e1b8c54e57b1953228fc1428a28985709fc1408b3e953730ac54d8a970dd22a5254dc6e50dde2a6a615c6ed0de61bd461557afaf5e30bc3758c2caf5f1b9c3788c309b6b0bac6da579f80665e7abd6c30500e15eae0be8193032e347abd4c6910e3a5b3485057a7a45a0cda8a6c231083e4532bd2c5170fed5e8e30081dcaf4348b47cf4d119a2234a40bd8e029c03085c700579f85ee01a2688c19502fe3442bcec5eb26655e6e0828170882f0ee420b57998466076a746c189047a34c47464d9b810e02146cd46ad8d5a5db289dcd7d1ade35c46bb913b1af15e5e02282b105561cac3584a0d941a091c48b579592a619144a7514981d245227b5c2371ed55e4e8618019207d5e46139838105ad5e3e07e901702d15b1608196c49f2b010c7ca414180860502bc6c0e904bd5e2e60f8be30b9a30b2bc4c51508be12b2bc3c6bf258e20cc43186f8af0b45dc24b9783801a) (ReplayFast.packedGroup 6 0x26c01e8031189100f603f809b189216fc04d88a1007a043408b856705c205cc03787e5109e336494e8ce101e214fc77484e919c9045e08b810b021a16fc03f9636822f042c08697170b7e00f404d876b0ef21df43bf876f0b6612a49f987790efe159c08b85cd2795045e3bc877f2c3a42749c4410d8ef200f403f817305c2026c3bd877f108e235c2b385cd26d223ac4778c03021a045c35586a504fa1a343ed87e700de312246bc7790efa1dfc8a048478ef21dfc5fe83ff163d00f633d803c8bab1de43bf88d6807b3efc1b182530b7e14e403f817301361dac3b7852d007a12bc8418c4919c2317c67685b30a0e0354035821f044608946488c8519a2457c21a91dc807b026c01e856719b100f6334807f02e60b8404d85d5108e1fac66c8c49007a01ba7dfc5bf04a6093c7df5141ac8e2f427dfcfbf1ea9427634586a49f7f593444b48a18a6e2282749ce930ed61dbcb2694771f8e19541c380d09d271f043dc824f04721a1a659d3cd2315235e59387790efa2f4408a8a049143026c29d817305c201fc2948c49006201bc3f288091142235c6598cbf8b7e1de43be80d1213a4c0c4764cb3842208a4b5d8c8491af1ee43df9708914301fc2df9778849b4fbc06882331d25026e2df88d711421dec3bc877f1f7e5f54980809b049a5364bf0424d8ef61de43be97e28137026c1b185bf2faa4c043b587b90f7e14dc1cf875b0e5e0e141c5838908424a9c31f95cd196632fc8a083e3049945063bc877f0b9e044c59c4cbf8ef2526c4db4cb3996632fc1358cc9095e12f46658c3f031e00c48a055cd8ef21df42b397eea54f16fc3b5876f2ece16ca126c7790efa2da42198b9a813716fcbea930101360934ae685bf0a764274b26876b0ede0334bb792a70b5a08e41f497eaa54f16fc29d909d0ed61dbc2db81672fd54a7e3b5876f045a08a42db509dac9a14a4068424d8b7e593429b929f213a09541268655254d4276b2687c10f721a1c32b8f54813716fcb2697d52602042c3b5876f213a1294bf682df013605942db81090466034429d8f552b994c063bd93010ba2583429b97db135e1ba44d8560d8ba21734bf486e5134d4c063bd877d260214dcbf886e52c1a2f6abf8cbdd0ba62632bf7c19113215366a6c8b3f0dc62d12bf6c2c72fd71de43bf95168137427425284a10b7e5f54b26876b0ede0b7c015809b01a2059c2db8239238d5fa62e685d11351026e08587c10ef614ec94f809b041e0954ae693012fb617442e689a6ab9b1dec3bc877d2fc61de43bf94d9260a2ce294fc77b0ef21df43bf929f2fb6573448d97e793fa044c4f457dba6021bbc37297daafcb17342e889aaafc72f9c5f686e317d553663bd87792fc2044c4dc86e3136542763b7876b0b7e16cc2dc82372faa5934085877b0ef21df43bf929d01a25dbc7aa80f1213a4a7ca6c95cd123627f42e78a0ea9b31b9498094d92fb717444da57d982d2009416f57d5ac9a1dec3b6876b0efa1dbc25486d70dba16e42d982cf071208dc28f81690032009c068807d098641dc2484fbf91ae22843b6876b1f7e5f5425482cd0db95f5608588a111ae5c5c3bc877f2faa1eacb0e57d58216228446b97171f7e1ee43bc87bf0f564e2437197d92faa2e42becc8a11f7e042c46b971727121b8c3dc87790f7e1dfc1f58b452fab0e7cb4ec7390eb54e263bc877b0efe4e2459f4fbf8b7e235c94e87ab1f7d53663bd87790efa1ba4377978aa6031dec3be93010dd21bbc5f153018ef61df4970cbe50dca2fa294ec76b0ede129428885b29f7f228403f85bf11ae5934085877b0ef21df43bf8fbf17ce2cfc08a8a1327de06c40ae92e09f7f228403f85bf11ae5934085876b0ede4a74a6c8fbf095216dc0d8822d0ef203449f7853b26013efe2df94d9094a12a4b26815d0b5a3efaa6cd64d02161db43b587790ede16e42d9815d0a224b849ec976f26014a762df88d72c9a228494e94d8ac9b1dac3b7806100ca16e2a6cc5bf0ed61dbca6c851d2c9a16dc0ae8fbfad3a3efcae6569d8ed616fc3b785b702ba042c3e087792d3a1b8c06880f101ce14ec1078a18ad3b1dac2df876f0b6e057408587c10ef25f5450b564da9b201fc08596378b5a06d2980d3012b9b1de43be877f2b9a1b8c5f68115168957363bc877d0efe2fac08a8b42a9b31dac3b785b30a221dbc3b5976f0e814c0650b86e314314b869f7909ca53b235c2df876f0ed612a42dc815d114201fc3b692e102165c940dc509d8f82427246bc8a10b7e042c3bd876d0ed61de43be877f0f562c9c5e88c0311da044c08a85670ac62674502807f0372092c46b8c090dc6301c94e93ef094e5c9436b529d8ef21dfc593876d0ed60b3436c838b07c64e6a46bc77900fe06e4476877b18061dfc593876b0f721efc29493ef073e57343ad8c0707160e24345963707c64c045b948b9873e0b2c18c48a18b7e1de43be88d70ace228445c48d78ef61de446b94f5253a53645408a7b0b9a1bbc53c853714fd5366085877b0ef21dfca6c8b271806045437386f1140a301c60495cd8ef223b43df876d0ed61ee4294852f176a573412597d927de5a743ad55cd8f82083c04584e6a9b31dec2e686f50de62fdc29b8c00a53b53d4a6c929ca9eb1de43be88b991722f42a6cc77b0ef21dfca6c8b2702262672a6cc6f3284f17444cb529d8ef2))) (q (q (ReplayFast.packedGroup 6 0x5e940d74c7980a61242629c0d50fe52996532834b191129966558a6500ae0e8c1d2839d0e4e0ce41af8c5301060354017819102e6418c3f98f770fca07943aa8ca7224632c46528cad09ba142c654850d215e31e4111886d06ee0dd46518ca10456018c8f84fbf8092050a655c34d19131db439387550e2529961d1839d14ca036c06a8c9320a23142636c051028529963b687270eaa29946718c9294cb329c3aa80150eda1dac1d1839d0e4e0ce453286d90dae018c2879085094612d46448ca519aa41441369169032a31640278f7703da31b2644c76d19120d343894c89806a019c3bc877f191209b47ed9169009e59dca984c898422018c033877d0efe0ce4655835f18a60654139979120c63ddc01583cd0fca07940f48055101204fc644815b216a31e4656858f02a129963aa876d07461c9c5328e8fa4661c4a532c7550e4e1db41d18ca714ca338e1a58712996f0ffc51d4a658ef61df46578cb11942329435f82f3152a29c4297846d14c9329e3aa877b0eda1dac3bf83a3073a14bc25786d7196e0b6494e8caf1962329c650837505e64d7265bc77b0efa006c8564c8586ea0bcc8434015990a03f43bf83a30ed61de41d2953127ba046c1f28cb70746321407e877f0ef254c400a8067036e0e7401283a30ed6321407e877f0ef24f741f382d90eda1d5425a86d699b33e3c65ec7eb00dd32de115853704b932163bc877f074654c400a80670ede32140aa8109044e06ba642c01f190714a484248478ef21df43bf8c83108e17042e38b1a908f320c3bc877f2d3a211a641c77b0ef2320c42385c318460a0c5494c838ef61de43be85c10b8e3efa37bc76b0ef21dfc747401587460e9437b8191073a0052625c5910b1a320a450c3e50462042201fcc070de629f200ac1730efe1dec8b1801f004a1db43b5876f0eaa12dc25e85370a5214bc26086d701a20b6410881550b72005466c8c7d19a6329466a8cb5189616441738a7c802b1dac3b785b90eda1b5c3bf877b22c603d43bc877d002a32bc63c8cab194e312c2c8978b29ea11b45d940158eda1dac36b803f11422b646778c8519c232ec1e680590296114413286c31f1e07cc00a48a18d462284625cc4b0d7e1b046714c4b997a1af465b48a18ef61de43be8a952f160b9c65c46f7874600640c881730efe1dec8b180f5004e00943be839d0e8630e456c83cd02ae30d43aa8c4918965f8c61b8215029620447f4884d0a6e14bc2488c410d461bdc16c8c3b0d7e0b9c96346f798921dec3b6876b0efa1aec36b86f7096a12a4622946928622282bf1cad90322055c00f876b0a525e9690683e4aeab0f949ee569d8b862ce2802c50b20093a3e1f393dc9d1b075c2114db58e6a5d526d8c011092934be2138231084133fe127868699f333fc6978cf905da33da697c2f3060a36c267fcdc11b6a33fa307c2330c1e077a687ce8f1a5e34e24e2c9c51a1d37ae2a286049bcf10b42178b4c938b091c11f89c49a1f24b412289049a1303748a54d079a12341c68782eb1bd5341e6f382ed1a0d374638d96cd2d3934c66988e8d1ba113c6278860d2f495f861228fc4afb7152ca5757d5895e1ac2763c47f1d8d503e049811503e937762a1940e9b4336846ee57998906542abbcc7a52a61379e17983051bcd492621687ca9cb30b3c18c4ddf805e1bfcbdc88630fdd37669248dd89b47368c72c81eb1bbd5dbe2a386069acf1b046b357678dfa5d064318832ae1335d43518d7ead77199442ec6290c49131e22a850109ba131c42e9023092d56c62a087632b623a7ab4cc11f02b217740da564d804e15648b797990c3d591e1a6837d084e08c4068563786561082770cee1005558363488027065e461c88184270a32076426c53878e56123c9c355cd865e4c24a6cc35f01ca029aa4dc3c70792013cbe5409b8b8e026aa3bc34d10514f3661b844b18794e2628c90f6849b093458d530384f60c6a15bc2b70d8d4c0620483ff12a94a9e37289b4a53b014c1584fc79fe2053a511c77b0efe225eb1e8b3b0dd22cf2346c26d2e5917561ff9698849b11b45874031821616fc018868d0136175444b8a23049a4a7c3bc877f27ba09740af80e9036909363b587790efe1dbc12893dd02be3f4c7e394770b720e1c28d824c94471754018877911af1dfc46b8a2327421734b4c48978baa16fc3bc876f2c9a225cba088ec94471de43be877f14462c428a0c4a50b713a4e30d8f828bab026c3468257006216fc3bc877f0baa4f747498fd29f7f2f9c1418a748bab026c346825300621dfca6085d495b31de43bf93dc81371a342df810b013606e2511d369163d23be51b8b3305022aa2475ca2315b209fc546409b8d1a00c42df810b0ef21dfc0d9809b11ae057c9ee48d78ef21df43bf8a6b17a21004588409b8ace026c25e8cd891431dec3be877f14d62f2c1418b10908f1dec3be877f17b629b41418b128d1b00c40c8c7790efe54c2018c191013600c42b3868d02260ffc3bc85bf133a1dec4d997d5213a26da346c5bf0ef61de43bf868d164e2cfcbea87dba13a2d0a346c77f0b7e1dec2e8894f12aa5f5484e8956832300c43be877f0d1a00c43bc877d03220ffc4c8468d83222532018c5bf021601fc01881b884fb425c03741178986043607384f7210500f62578cd88063042c3bc877d0efe0434b8b93f300fe) (ReplayFast.packedGroup 6 0x20cc43186fd1ff61f9463ac4092f5931ce3a286bf05da0d9c639800b057e20cc425873298e70d9c02d880110c21cca638c6bf18d23212635c4b719e131a6000800b227d319e41d8d6e98c708b428d84a918c319ec3324c59815e08846b785ad2d8a05cc0d08c5180e233c261ccd6f23f641f25a8c4491af92d3e18590a894cb215c3f691df000e01b24e9c44b1ae527463a28d7b06fa21e2489c6c308a2142424e47df813a083a0d3c583231e051201dc6d30a3a00ec2569789034d00eeaa6803b0eea154c3ef90fe921b243448985cd1235273e1e383c9107f013c09e403b807608e441f84b50d45252e20489ae828305041fe8409161d235e3e587832ce920fe46b86d3071220fa483c5d10ba62f6a46bc03b0da60e2416e82350456545c44ec5e724a100ee3a8803a908f10b452b47fd885a2e5a2d1c42f085a2d3a2cdc42f16a10a262d1859b0eed026e3fe82dc80771b4c04d97890e3600ec88a91310b75044e0898d3503023852089c1991a2500ee1c486d301365e2438d87090512044c01d883fa6160f1a412d663103310b46f3842f2cd90a26359803b2615044e089809b0da65e241c4803b05b9044e369809b2f12044c32d87de8227026c28e86d307125e2408985bf051214bc25b92e50d461ff6985831a8feb590cbad47f3a53625ba144c6d301365e2401d830d013614742df86d307125e24aa6806323ea006c012951702ba06dc14493ef02851f9e2d887768227026c08987df8a5e16ea144c15d0369044e04d86d307125e2405f8553083a072c08983a3096a1a8c8fa930b0036029c1ac41138da6026cbc4855303960e2420e82e1017e1d0c0558755096a12dc25786a323ea4c2c00d802504c63adc0a1811302e605740d8822705121f7c6dc8cfd1b7e34246d647df8fbe3bec73981eb13a11f7e3ef8d291032356a3efc0d523e620fc0f58e768d47059c340c7a10b6d044e75b8113051337b46868de51bde361406a914a82270a2434089d30226273a340c10f02222a92144c939120e045449b41cb8c5e072a04dc6d30a3a026c25681a788c643fa0c8c6e50f5905064c283ff1295026e38d809a81f3104c192409b8da60e2438b827505be00ee0b391c6802b1dac1d1803b002a2b6404d83e700c203e461b82291905026e00a803b01f230dc1d18ad90ed60e941ce80630a5242bcbd240158ef21dfc1d193dd002a03e43bc877f074654c4260814103420a24631809b1935050626083a30efe1de4a9880150ed606cc1f2805f0456320a00ac05f01f200543b587790efa1dfc3b783a30282069c0ce81ab0a6e326c9ee83e707ca064464986810b6e16e4252823921090a1e22891de8323011429540f9850e03e401d876d0ed60e8c1ce8755032212d436b82dd09820f642238c3e83230a1c25a8755050e03e401d876d0ed60e8c1ce86d7245e0b740c883e500c61dec3b5876f223646bc26084bb189230d46218c39188e310417e86a30def164c53d428781f21db43b583a30e4e0a1c3aa84b70dae3a3a143c23d0746064414381b68a571dec3bf826d0561026e04d93a081f303e4143c3a3032201843bc877f050e4f7226ed32b1859026e3bc877d0efe00c404d834d8b825992144c0610f821ee4343852b046e421207cc3a30ded00ee1d181910efe1df400a84dd00760a241a68a650ef20e8c1d2839d067205cc9ee82fb0fbe068c857822902be22740f281f904a61a046608c71191e099c7f580f90ffa20923efc77f0ef24f743be828900ce1f043b5876f07ca0f9c11590810fbe1fd480c942509aa187a3efc22b03f24472144c1ff1f7d00ee29b84dd00ce00543bc877d0efe0e8ca9893dd00763efc0d78061050f056c641403b87461dfc3bc93dd079a54c40b98a6505f613741a6803300ce0ce40f280a30fe616fc01d81af021607ec4238267050e321c63b8cd91ff90a1e17d80330ef21df498d87e70fbe0a2414383ff14d250f453a4847991631ec64a80db21a500ee0b982fb0066067c03787e50fce3fec7f687df108e31a47f5800f0075211e1e682fb04ce3f947f58c6718c60f642238c6a8fe70e8c3bf87792a6229949ee84dd069a019c1ce9683036e109c0ad815f0d02326c223843f19991a063bc884711ad13763bc877f07464aa43bc877f074654c43938a6504f60d7c00a877d0efe0e8c1d2839d06721a046308c510286005c0288c5901aa1fcc7bb91250fca13749088c7503d2327c6398c9698eb32346398c9089bb035404180570eaa31d426e8c7319ca327c6778cd10a1a07a41bb82172116324443682330a1633b2639c77b0ef21dfc6394c758106332466d8c97042e0ddc0f4886d191a142c85a8cd698b31dec3bc877f18b2317c639c2ff0d462a64637c3ff147131463e081e504163ddc6288c6f088e315a637c231083e10fa630c1a9033631bc1158c6103ca094c7bb8c5d108e14a465f4c618efa1dfc0a1801718c131be3b587790efe5d52630c22b23e22276295825c8d031c9c532827b06be015c00a83a5073a0ce444e8c4d0eaa020c06a8f77224a31d40f287e50d02318c8918c730a1631bc630821f10da0ddc1ba8c6b18ce08ac031917b04b931be29b93648d03079404181e918c24844635821706ee21b48ba850b18de1a04639489d8e4e299413d835f07460e94033876b0ef21dfc9ee83c305f614a444e908b02b6)) (q (ReplayFast.packedGroup 6 0x323e25e81ad08de0b2c25b8d811cc63624185830d1af6017c6bf84511cde35bc1148c8e9cdf06b4237830b1aea35fc25b8d8100be32546be83cd19263ba2237cd89096e360473184c11b0a06b464a8d7d0f5611bcbc98d6f0b220f4c52987b5148d11be6c48e63098236143d584b71b0212f46bf81ad192a35f402f83cd08de35d4b848c931ade40fc1ef801b1f6a2a64aa49685153a1af46c54c93844216448438c93102635ec42c837b259e45b46c3446f879a12dc6c08d891cc613046c284bd1afe11440d68c951afa0114136903f2e5635bc3508221210e2044409884d10b211bc8ef86bb2d0a362a731c1ad1b120b8417e83031aea35ec022826d245e414cb958357097a4a1263bc7c71b1521ae1869062835b21ac0d682e11aee3624074805f097a35fc28984b71b02114463b8d79251e0e146be916d215e361c6b7850707ae398a63bc86b0a2606b417080e900be31dc1bf8e6f1af531de18e85132e4a42bc1158227227521ae25e8d891aee362c35f81ad05c2423c2608d8520fa0c3c6bd87ab0dfa21947fd886b1cea414463b8d7ca11f36246bb86bf035a0b843a28d7b061e35d4b8492c71066218c2378ee989823612237c7ab0df506b66bb8d8901d23ba46c5846f1af606b47cb8ff91aea011c17384b72f6906b62378d7b1b121afc1ba81ad034236146b782f10f560f54161883310c612f435f8d7f0dfa1bec3a1970907560d2c25b8d792f663602237cd890d7e0dd417687450982361423781a11ade1eac1ea9767058511be2378d811b121d141769201096641f66ba97092f0d3ba66bb8ee91af611bc6c0851d1cdf03a402f907d01a20e2c64f446f9b120bb42608d8506ce1b0425e8d7f08de06846b7859107aa39ba237cd8905da13046c284bd1afe1144360836701d23fe4900802d1aea5c24132846e9dd30dfc0748755076132566c4909701d23ba47fc81ad1b0a40fc6b783870456017c84787ab01a2360427f859122da12f464a8d87268e21541118f8f210e0f3499282dd2e1255247c08c029dd30e1c11580e900be0b841868d7b1b12423c0688d810a26017c6c586bd0e8a45b4260850d1b0e36146c187ab0b1a3ba4a4386fca12f0e1c115805f008a011c6bf909705c20c346bd8d89211e36042288c8fae4a362c3a28c8ea12f0e1c00d82d707b235bc1e682d90d76017c074822b01a213fc0238d7f211e3604228849722da21542608d871f1e36141119086a11f017c074822b070e428a843c591030a054283ec22b193d418e2228d7aa0b71b0435f8d8121ca362a828c0df1ae60ba405880d300be40241618d7907a20f546be8d6f251e207c2878d8b190636027f6c4491ae523ce110805907ae002c8139031105a003c162400b8012002c4794feb86c60dec1be8d771afa09ac1eb8fbf858a203c95b4efb842a085c74acd6f07b235f273bce771d1f03b46784e779b12034c01982ff00da1f9441a80f323c235ea739cd7d079a58ca6f6c6bd1b1131461c38c4d004a31443bb967b0f3a0b7a628c0f5004a051c2c5838700c61b2c16c82df05c20f346f6814f10263e3c42c87eb18a236043848ee91b053146118851d01a203b40698c509bdb35bc0c281811b0a37962608cf09b73034c07880ed096a35cc6788d851b120654bd64d0d8022004c0a6880f057d342642a88571f1e3fa40a6800f057d201e02f880699db111c6be4ce5860e125c84b807099a3021c1b7902698c3056c0308173079a13fc6768cf11a1233946308d810a1233446c597dd1aed3186030815f19da34246728cf1016613fc0ad8173079a3184bc490f31b0635fc6c48505203603441838d8b0fca0e241c28ffb1aee3f946bc4c6180c233b468481b919e202cc0ad8173079a34346c585050a16360c6c38c6122da0b546bb4d0d8d763a543698d791aee4ab417790ec9a1313fc0af815b096a36042838d0d1b0d31860338d0918c23602684c15b02e60f346848d7d198201840788cd098c30f340b9815f1b72361c27f815b096a31840dc4db9816602e428585071b163604bc484b70d761b4c2578cf11aee36246bf82f320363fbc1614dad86ce0db46bd908f1af1344e2898d0d8cee1992684c15f02b6018427f85070a12361c6c58f870cca19dc6724ced834233046be84b71b021424650838b1b153396078807b0371334605980b909fe14246c580d1070a0dfc6bc8d7b04d60bac87682bc9983111c6b94cbfa1aa479a658c6c11b1132b6019915a995735e46ba8d7b06b20cec17c8a24995335cc653c44b1af532967c39488994709b418582d899270bd46494ca18a0e47bc6c34c93992635dc0c28ca110aa21647c787ef029e054400180af0442088c0348d7d1b0e33c41c391ee9943324c6bb8185194233c406e979f0fca20240a78151002202dc24a4ca1992a14242838d8b1b0e0e248f78c9f888a35f264ad113097a35fa649c18506ce0f54132933b265220bc4198f8f10b236c40a74c918d820bb415f4c8f8d7a5c248ef94870df13236183806e9917016c401905b10be004c2644c898a2a1b6a643c08725b5320e6c48745190a1b0c28484c11b0a1eac37e8865109e3fec6414c8585da3622641c49700264b12425c0af0d7e0bb48048833109631da63dc4b71b0131de88385090a1636046c3806518ee09ac6bc838322da274a63bc7450d7e0bb41b382bf18d6) (ReplayFast.packedGroup 6 0x35c4117823100411b7e179837518e1003e0048d7705e61b7c6c580b304ea361c2838d81001e1f9403884b521c909d60048d77042208dc11c822d1ade09d46be46df816602e40048d770422142c8478d87046e08e4010cc391af9003e7fd8809017200246bb80210d76402415f82c31af2003c36f8d6f07ae35f411582391ae6361c43b858f210d1b7e11b8d870a0603e63868d828043202441a80b3001235dc10880f91afa00846c38237045a35bc13ac6df1ae503e61158235046208e46b98d6f23d6361c43b85030b165e246c14021816602e40048d770422140c6c184b5187208bc6b8870d1af209ac07c4009804200246b981ad0452425c6784009801221ac0c9802184ea20240108d7d198208a42378ca681f7037c06e8d73035a33c2010c27510121bdc0048211046a08c46518d6f23d6360407d814d1b1600848fa4ca5889611146b9822b1af9328e1088235046208e46b791eb25de361a13ac0090fca328c13a8cf0994736240048ca3138235ec184913d1ae9270606e97ac8def002437b8cf113820c246bd8d8901ba32943f297ac994b1bdc00489c119e20c246bd83cd1949270637b8cf1079a328c6ba803300de1f9440489c11afa0f344048cc1194f08a41138d6f1ffa35c2652c809193e27061158235046235cc8398d6e8def002413ac1ad194e35ca004d107194635bc13a8d8b0dee329400446f7896e360477486f7079a06b46b982751b1635bc10885091382011c6bd80df06d640fc80949c1817e006c7fc84c11cc500266b78ca3042233c485c89c101b600246c29113242a43ce7c787eb00e109d66b7827521e63ba482dc18119e13ba66b781ad192b05f46b942759ade328c05f801b04ea09b47748ff91cc6179c25f8c951b121ad4b848a7a9dd335bc678905b19e235bc11e817b001236140d88ee8a0b706044e0cd73045635f41168d87138243cc63b49c19ae608ac6be82271ae2328c06680cb018a09cc6bc84250826248c9f781f5138100266788ca301b605ec0048d8b21e609b46ba803300d21f944048ced042208c401091eb02990026678817b01b6328c108908f194a002400080030066402c6ba836b06e233b46bd905b1af100260bd8ca3194a036c108912500d200249185125a172015c651821101b632948698fe11ae20ddc1188d7ca22736142c79124a07f32546c2859118f5325625c8d810b26361c11c8c951af9398e0d681b28def328c05f80cb05ba0b5cbc89325003612dc7fc8d811cc635bc0d69375036632542f38d7d1b12552411c97090dee361a731cd79046a08bc11b815d034a35f46b884251b0e3614209858d14b1328e065911319464c947314ca3a226328c81f8d6e994744ec6519112a2770b8406582d704da398a651cca305a6051c6c48047060635ea651c0cb1946398e7318d74a22736241838cf0a1e7032c16c972d1b020b5c1e686bb0422444c6c38507220e35bc2c990f2a20f08d41149106a24b361c889c239045a441e6768d729dd333c4108826d1aea00cc77491071afa08ac11a8231047235cc6b791eb1b0e036c2c780691fe20532883ccf104da3ba41398d790852441c6b982271ae21094b515107885233b2879c15121db204c42c87f8a1cb36148fd8195045235ca85cc1931ae608a484bc1811add423e2848e77896a36023fcc593093503ee17080fb045635cc3fc817b10d7329c67840fb9afa21ac07d4cd9a12e35ca07dccf1030233c46be837719da35cc113822d1ae2361c2858cd9006635d418480fb01ba35ea66cc22723d60b8466c82488ff308c46b88085194e33c484787f91cee42e2653c30d194d1fe611c8d870a1608c46b8808523d608440658cf101b6423cb5387f91b01423e8478d88994b1cbc1e680bf01960b5cbc882dd04da35e46ba808706e2439473b8ca519e143961e98d7ca0274b5c8098087001a35e424e86bb246541ce8398d70a17309b46ba50ad895e35fa84bc4491af503ee07d808504220f4c805508f819a02fc0628cf101620dc41bb836b1af235f46bd928f046a08c411c8d731ade47ac6c3817b20b635d401982ff00d21f94404887725e2163c6c09087896a361282dcfdb086e48123fcc08519ea1fe42c780351b0a40162588d7e9097019406891f1070e0df46bc8d771af6021c135905b01ba212c965427d8d7a09f424d4e77845608e46b990051b0d32961648387003606b47fc8ca51b0212e4253938c994b006c1648ff90d3600942498ca51ade08d49874ca5835a051c85c402184e635e41368d750042421c3698e77194a3602843c58b0052414c6c085930b22361c6c282391a2541f636990538a3a12b2828d0511afa414c6bc80b901620d8c079908110f2144c2868d811b16360c35e845520c633c483e97911fb60b846568d74a0fb0f646b7818119c9418e139830d2f2240fc023505186d20ddc828505386ca0dc4828cd7b1b1603cc2899080808f06b4075830d06f60b6402390b91ff1011e6c48045008e552402380452e1235d46b781ad1ae60c340be82fd00ea24ba81fc1ad1ae60f646764ee985f635d2737c0630eee43540828f4d0ab9274e0d689d29cc70bf46c44c95835a3302649cd83191f115424b41ad835a3ba2237c3d31add06b60d6846f061635d425e8d7f096e36046478c951afa017c6498d6f045206840b783cb0f6a545a649c3d31925))))) (q (q (q (ReplayFast.packedGroup 6 0x16c600f800901a21f1c3ff81031ae202e46bb8105004e14f42d888371b0516c601387c70b6233646c087ff020635c40428047043a02e46bb805b020a007c00480d10a7a200c42f845500b6002462684c90c0231443bb870b0fcd31462d786668b631f1c3ff81031ae20214023821d017235dc02d8027020a007c00480d10a7a200c42f8c51200603d46268d871b72360c30192b9082635e43858777099211546c085b120a536e66b8883780b61c343f3c8371af114f6626853d1b0e141c2818d811b06414c38487e68a7b00246268cd91b0214f42808d828a7b1d0429e87090eee16bc3324cd98b5a414a628c7c70fd6040c6b8821d010a011c05c8d7700b61ffc05d801f001213fc0688c511b0e03c48508cd898a3141c6c080f31b7235ea3ffc01f0012034c81d47c7803e00246c587c701a6314406847c79b16040c6b8821d017235dc02d8085008e1f1c6608801204e3fa48118e8f0b163b6c6c086c3093a004c3ff4edb8b5a1bda747ce8f0ded3b5635f8d889d1f02e46bb805b020635c40428047043a3304813902310023fa401391371b021b0c1e882c5a21e0b12660c1030a1614242828d871b02360c7cc97888f8f362c05c8d7700b6040c00f800919821dc43ce87c709fe142c6c38f550cc91f1e6c58d71043a10a40428047004a02ec80187c71b0e3a3c28b94f70e321c8476a4e8f843a03d400486670c0210b40e24cc1820a313434b8776995b4c546b94ca78dee362a05cc0b907b235f46538d8b003e0024b928cc0994f007c0048c5101a2329607880f31951314628886f78f8e361a05cc105004a313416f80b91b020d3e36686d50eed02e66268105004a0b7c7748d8b0d76040c6b8834f01710da62888d86869f142428685111b06361c22a8603211a125a05cc01f00120344747801f001203440698c4d020a009416f8ee91b16142416b82e10d76040c6b88085008e1f7400f800901a2084c05ac0f11ae5011e0128c4d06c63b6c1a78d8b06d20b7c0238d6f020a3ba2023c363003e00241a78d8b004a3b6c1b482df0e7a034416b80471b0202d407a80b900fa33c40c086cb80124bc40a68d870b1616443328d850cf232921bbc0091c46052c0a98d870b1616443328d850cf2325205cc36300120d3c6c580251db60da416f873d05ae0b8435d80471b0202e405880270032204c7c788590fd6125c3fc849b000e11542288d870b1616440368d831afe199c3328d8519e21c0430b861b2efe4b0c992926886df03c407980ed1ae635ec678817b2f590da61a78d8b008e360476d80b901ea002462683cd06d21aec365873d1dd259ec082855b1ade199c6c390ed1c450da61e68edb016a02c41b180f5004a0b64170836f1af60da46be83d91ade0ddc4e98cf086ef0604653436f80123e5a1a7c0471b023b6c05c80b106c60094397837706e20dac6be8d791af60dbc6c184550dee0f646b7834f05b20c346788d8903021af4672434f81320b3c38d834e8def360416f82d71fb61aec17086f71aea32b4678436f86ee35f41b1800908820dc46bc870f06d635ec1bb8d7d0e5e011c76d80b106c6009462683cd07b20f6c3bb8d6f020e35c436b82d9245e0b841868d7519e200cc0c090d2808f3b6c62680471b0631441b78d8a98a3009c01291f50da61c24809436f86c600247df40479db602d4058836301ea00942628ffd079a0dbc6be83d9200a35bc6288d8b06e20dac6bc8d7b1f3e48143908d7501320b6402382e119e2060401990d7029531466b780270da6414c2ab8c5102110dbe76d8027189a0ddc1b78d8b1af21b4c3859013acf6414a802c40f1ffa0f3476d80b501ea0f646b7900519e206b46b9817d0296202c40a90130a3a146c6c58d8706e24ae46bc841f1ae1404e1b1801f001203b406850059ffa3b6c1ec8d6f079a02d41b180f5003e00240c0814b1f1e1fac43c850f1af636e40684ffd9db60d8c012800923ea362c7dfc36b10f235ea7cbd0511b113ba636596f49db735dc00f8dad86ea362c00485131b5939ce0cc8d849cc752eca654de586ea164c3618fbe997b21e46c04ca7a1e6052a652cd73042a0924739814a91270bac4494ca38a3a00241bf880698e30dfc81d48778e5e124c36d486b90663fec42c87e5092e001c0374835834640ba37bc30d0db50c861b8832086db3fa49564275a03635fa132c17f1b0900861798d88801f0bbc30c4009801235dc6c482f1004236240078cf1001235dc1328d6f046a35f413a8e7484cb0db40078cf1035a00846528d7b1b1200246bb814707aa06cc7cb8d7504ca09d4160436d801e3792010c83310b236240078cf1001235dc26084b7097a36146c08d7f0d824cfc2c685910042361a13ac6c118f5008611b8d6e801f36240048d7705e6003c06d8d730452089c1158d6f1ae235f41eb90b9194e41647c780051979003e00780091aee0bcc10880211b021b04bc283731afa09d48798ca2804342e40104275845608d46b9817b1add00860108d83011200246bb82f304ea361c007836d1b0a1bdc80d90048def02240048d770fca1fa4404921b1afa08d41188d6f21fa35c21b6c0091aee0bcc13a8d8700e21f943f48809243635f411a82311ade35c42c791eb1db500860048d7705e6003c10884b5095e35fc01a86df1b1600841b6870d1af1008687280091aee016c1088fe1010a) (q (ReplayFast.packedGroup 6 0x35bc02380f5057a05340008852857b003c84b426580260f340078d6f004a033c16f814f87aa35da009c50f001e004c7c787eb096e33c40a78d7704ca35ec15e91fb09620c7c6bf42bd81f65eb46c44275896a12bc13a426580120f720a7c4b719e2004c7c787eb10223fa40238265029e35ec0598452829f011c010814e84eb47ec13a414f829e01b2132c2eb1126053e00282bc8027003c6b780270012313429e8d7d04ca02dc11182150436114c6c38d731ae235ec0d6810719e20c8c6bb82eb029e12b436480f10026362a0a7c00f1ade03d42c5859f23f6053a191c0af070e0c8a132c00f1ade03d40a5826520b514f60078d6f01ea08840a5826519e212d48fd450585e631a48064265835a12e41328d7288a7003c6b780f508a60dfc1bd837d06f2362c6bb8d7d1af212d46c486bf255a3fa425b881119e247ec8ab446f901e4ab2229c00f1ade011c07a801f0012034440380d301de33c46b9817b042a052c80580019f1e00044434323803e0024068800f1ade03d40138025189a088c10a821b1b0e35cc6b881ad0b4e33c41a782d9095a0b842c5859f23f63f1c03842438012090c6bd83231aee0f761bd8878864b003c23743238a0a114a121c00f1ade08840438059008e03d401382431ae20c946c183231aee0f5c28283dd204e11242818d731b0e448c0e78f6c86470c8c282c51b0a3a329a191cc4d048635c4083834f064a360c0438027004a12b429e858b0a0a0c8c6c583cd23e90c961218d71020e003c6b78027189a14542d88d77069e12b42c583d30647003c6b7804701ea4aac4058f8f20521fac2248d73035a33c41928323000a0e3c03645b18a2a114e0078d6f0442011c07a802704d60f5c1ee883906490f76808882d02a643c4956424381ea003c6b7822107ba071402380870c02114c1218d7707ae19246c3826b004e16c4256858b209a4ada2d8cc631fd9114e28d85151b0e180c6c14243810e011c0078d6f0442016418e81bb08a602ec7c7922b10c2009c01282431b1614f435d91051b1114f60078d6f0442011c07a8027095a162c1e9903084870e24369824288a7003c01384ff08a61b4cb5084ac88a713fc6c5850b0a0a361c6c18f9921f10f7640b87e9095e12dc6bf8cf1063f459c6c4424385be12b41e6858b256d02d640d883d102e20b413583d7063e0e3c15e400f801e02d46c5837f1af60e246bb82e9071635f41c28d792252003c05a8d8b071235dc0818d71071635f41c28d79082609ac0238cd8816b003c05a8d7b06fa0de41bd8d7d1af235dc121882b07ba1aec1e892ac87bb090c415800f016a35ec1bd8d7706fa35f41bc8d7907ba36041e88f7a87bb003c05a8d7b02060df46be80cf004e12b47cc86f68487040c6b8800f016a35ec1be8d7d06f235e4209837b1aee09ac0238c50816b003c05a8d7703830e1c64f40b5990a02d205cc6df1b1102d605a908f0a1233046c28d810d7612bc25b8d7f19e236243a291670fda21348a740b5816a03ec6398d88816b003c06780c1020635c4023801f015e02dc10f8213043a361c6b98d7d1f0e06b490683871b1633c46bd8d7705d602d49ae8d80816b0024009c84b1b11003e00f8009001e034405a81c11b02004c6c5801f0012003c06880b90a16361c2d68f5520ee14ec91440b9820635c410980b91aee004c6c58ed5017235dc02d81031ae20214023801f0012003c06880d3100221840e08d810026362c2d88d7d0e6627446c441c18026362c121801f0012003c06880d3017235dc0818d71008e1b0c28481c11ae6084cbc241c181a606b49ae8cf08027090c00f8009001e034406985b11afa02e46bb805b020635c40428105008e009c62687e71b06114c009853d0eee1c2c2208d79079a05941358fe5105620b4814885b204e0c940e083dc802700242d880131af9114e6268009020a16c46be87e71b061aec36484531b011f9e38480130eed114e121801f0012003c06880d3017235dc0818d71008e1404bc282131ae606b430c8cf087bb1a5c264905308aa3602121c00f017235dc41b8d8880270f74220400f801e02e46bb81031ae2041400487ff1b16143c288850d1b02361c3138d830d86180c0098cf101ba036c6bd8d73106a36142c6887717e205642939360802735c42868d830a22361c301850f1b1606b410386db035a35cc6bb850f1b021b0c50382430a4e3032007c4ff017235dc0818d71008e004c10f82131b0e35cc28f851b035a362c6c08cf10d86003a009c4ff018602e46bb805b020635c404280471002409c4018fe910c2408c42f87c71b16114c28a8d810d861f9c00992c505c232146bd8ff30e651f9e27f849688a7040c6b88085008e13fc05c8d7700b6200c42f87c71b06362c27f8085008e016c401885f204e1fa481184530c06361c28d8d810d86323a229c4ff099211542298d811afe12cc2588cf11b1239cc17980708f8f13fc28e851f0a3236046c387e71b0516c605c8d7700b6040c6b88085008e08743e387ff0b6213fc28e851f0a32200c6c08d871b06217c3f3c603206516c63e387ff020635c410e80b91aee02140828047001231342d886bb0d9236046c488371b7235e43f3870d1b0e360c2838603191536e6023826b0826402466cc82b18a340a4192483780120bb41798d7b100e33c23f3c70b0e1a1ddc3ce96bb18a1) (ReplayFast.packedGroup 6 0x2c6c3800d004235c40008d81001e35bc02c8047003e00248b685111ae6034410a80ed19e205ec035858b0b22361433b865f0c36360c044886d0fca0dbc6c4406b80023604023806a801b007c00480d3213d002e0108d71020e00046c0800f1ade00946268593001635dc0a78387001a0f3416f82d71dd20b846c580bb01f635ec7ed830d1aea36246788033030209f205dc0211ae2053c00683cd004a002c6bb838705be110c6bc80870d76003c6b78223000236042c98059008e03d400f8853100621644028d8302fa54ac6b9400d801635dc0a78387001e35bc11180011b02164c0108d71020e011c07a8025189a388c4098859017640c40438089001a35e46c1849d0d760b7c38783db0eed02ee0008d810ffe02ea0a7c00b1aee00046c0801f001235f4192814f01a603ec6bd8c7106f602ee6c58ded0175053e6be80011b0203d40078d6f064a088c2c98047206203e463b400b8486053c6bd80011b0209d46c586c3057a003c6b782230b26011c07a80bb001640c215ec0011b02003c6b780f506f20df46bc8d7d07ae11bc7114275829e35ec0078d6f044600046c08593004235c402380f500120dfc3ff80f910a640c413a8173079a0f5c6b98d7d01de10e40e6825884eb053c6bd837f0ffe003c6b78223000236042c9804701ea0af20a7c00f1ade088c0008d810b26011c07a80fb029e33c40d68d7304ea362c07c82bd82fa214a07cc087011203e46bc427581f6003c6b78223000236042c980470d86321405a414f81f6003c6b78047044642f205ad1772f061272010c0b5029e362c0108d77001e35bc10d804700120dfc3ff8275100e42f46784275829e362c0078d6f043602140008d8100b2011c27f85190a3e200c6c18d8710b211542c98494816b003c6b780211aee0f546bd80b5004235dc0008d81001e35bc00f800904ea35f415e84ff194203440788cf110ea35ca15ecd7b01f6053c6c5800f1ade086c04280011b02011c07a80092062162c2c985911b0e344c6c24275816a03ec0a78d8b004235dc0078d6f043602140008d8100b2011c00482bd0ff6407c13a885b0b16164c2c88d791b0e36143e3870d1b06115426486010cbe19e47f642bd801e35bc00f800909fe034407680f119e24b7c6b940b581f6053c6c580211aee003c0dd97051ade086c0008d81008e03d400480cf07160e146be8d7907ae104c05a8275038a141c3008d870cce40e42ab9034829f00846bb800f1ade086c0008d81008e1b0c284831f069e35ec07d8c83029e33c41eb82bd1af90d3e18f80cf000236040108d770d86003c6b7821b01ea00241bc837d1af235f41358feb08260f5c6f2858b0b223dec6c38d851056205497c81c4863f00046c080211aee1b0c0078d6f063e0f5405d431f801e35bc0108d7707aa053e0008d810a12003c6b7821b008e021402c880310b220047f480211aee1b0c16240bb800236040078d6f01ea007c00480d301a214442868d8722d6360a010c0011b02003c6b780f5003e009400480210176034c07d8d7b06f6420463890a105be14346c58d87079a360c6c486bd22d502ee0a7800f1ade02ec1c0838706f635e46be8d7b07a609d205dc085001e35bc10d804700b206ec010814f01763e3c0008d8101ea009400482df079a40c471181090b1616446c3855b1b0a144433b865e829f00046c0801f001214242838d8b1b0e0e24b9290a1195100860dd800f000200840dd814f070e0c7c0078d6f043600046c080f5003e002428997251b1203446b9836f01da1f94678880902f61b2a191c67904bd0c7e000800f0ffe008213ac0011b02003c6b78085043603d402390310b2236142c98d87201605cc02c87fb102a447c0f2844920ce35ca0a7cd7d03760004007801f001200841c4814f09fe034407880f31ae62d446bd414f801e00040dd802107121ffc6b7821b010a360402c804701ea02ec7c783251c46361c28f837680435c1436b80138eea0422000c01300020c946be4001801e35bc02c8021189a000413a8d77063e35c410d8047010a053c40088611b121b4c6c586bb00122744399414f829e000413a8d77059a007c00480d321450c7e083834e8487003c1ea8d6e829f004c0078d6f0486053a15ec37d070635ec6bc80fb05d6321a121c013079a0094827979105ae35ec6bc838701f6090c6be4275801e35bc1ea8012804331ac0078d6f0042060413a402189fe004c1e68025001200840608d89060a0bcc6bd90811aed008617082d7004109d613a80b300e109d627f80f5016e003c6b787e5101205342c58013001212d46c28d890b1e361c1328d7b060a09d429c866484eb1f947fd80b309fe004c00f800901a209d46bb838721b235f46bc82438856090a13ac0010d76004c0078d6f003e00241eb90091afa47c46bc4265801e35bc00f8009063d00060078d6f01ea009c13284ad0b1612d425b8cf123f6000405b80b3029a3fc413a4001804e099425b8cf1095e35fc01a84b5001e47ec6c484ad0b1635bc07a801f00120af46c38223029a00047c780d301ba1fac0688d7b00de0dec1798d76857b0994009800f1ade007c00482bd1af60c7e88d80f31afa42041eb8d76857b099425b8cf11b12003c6b7801f001203ec1828001042a08846b98d7d01e23e1c4258d8a804300846bb4001804e0994256858b001e))) (q (ReplayFast.packedGroup 6 0x16c25e8d7f08a2125c42b8fe9016635dc076805f0012320c6bd814f1af20bc4804414fa1160de41a58529075902ce0a781f3096e3604284805b097a35fc228849710b203b402e81ad1ae600249198d7906e2054c77d880301f635ec840837b245e14a416c80b329660eb20a9c05b246635e46c4934505b635ec1ac8d7505f20cec513414f896e3604284805b097a35fc22884972046017439781ad1ae6017c00080090db6053c022826d00561a6436b930f0f3e35bc7ed97911fba08546bd8d791afa03ec668414f8e5e12dc36d8d810a12362402d84bd1afe114424b902301da01740d68d7300be00246ba95490166418cbc890d91af614a407d874505f222ac77d836b204d02ce6c4805b097a5c246ba84b71b0214246bf8451092e214481480ed001235e4655826721020dec29483ad06720c8202dc4b713a635ec00481ad1ae6016c403837d19d9016e6c082e113a635ec1878d75061a35dc0048d8900be016c0058d8b0d7e4b1c419885901661434649405b93a635ec1868d7700be36b46c4800913a635ec0a7880709fe0c346bb82e1035a35cc02d8d8b1946147c6c08d870d820864bc2405b9b1200244e98d7b029e201c27f830d1aee016c1878d7505c206b46b986bf258e20b40a9902704320da20a9cd891aee1afc397808903e632246c1414f93a635ec1868d7705c236240d68d7306c60dfc1be83791b1635f46bc86bf042e321c2848c7a81f30e2c5a840bb8446089474a40b18012403a057cd6f044230e2016cc6719e1001603080db1ae6019c07d8d7b016602c4069800900b231c443c90a1008e362c6c08d8710ae1af47f4884d015e02ec6c283070f5609f437d802d000a00cc35082bf1aea35dc13683092e5502ee06d8d73001220d2057c0010012162c2c6816b03463612001c0fb1af60024033805910f2360405980b11ade425c00185931b0e428403183071aee1b041ea886b0585000e84b8d6f01f635ec004806700b221e46c080b3015e02c40018d87214214440318d77106e1b046868d09092d000e84b8d6f01f635ec004806700b221e46c080b30006011c3fc80630d8235da001c85510b23e3c3f792f10006323202cccf101f635ec059800100120dfc1bd83791b1635dc6bc86bf05e64024419885900b236048ef921f10d611442c581731afe05ac25d91fa80b333c407d8d7b06f635dc179837f1b161afc1bc8d7920123fec3f2837d1afa0164035817300de00d4856406b8002002476d816a80b335bc07d8d7b06f635dc179837f1b161afc1bc8d7920123fec3f2882f1f1e0df46be81810492000c037402199e2036c6b980211aee03ec6bd80b301a60b84004806118e2362c35f8e751ff61f9441a8d85033201bc4358035215a3602023c00901a603ec6bd8c711b1621e40688d810a1a477c22a8d82804303ec6bd80d305c20024031837b06120c348408c7110f235d4678850d1b16360401980db1b0635cc22a91df10b21fbc037933d033235bc41a8d84801f0024005400d86fa3e8a005c0f318e1000601380011b0200846b8800b09fe141c2808d871b06186c26c852d2631002e0108d71001e35bc02380f5003e00240058d8700b202ec0068d8b01f2147c06880f1216a03b46b98d7b19e205ec97a400d8016361c05d80211ae2007c00690b51af500360008d8100d635dc361800b1b0e02ec0068059001e35bc023801f190a02d410a916d1ae502ee02c806b1aee00046c0800f1ade011c05d8153029e362c36188f31afa0df41c18d7b1af23214804883310b248844898d830cc235fa0a9c0cf00b201ac6bb800b1b0e00046c0800f1ade03d405780fb1af609941bf837902a6362c6bc88110d860db20a7c05900d635dc0078d6f008e03d41c583851afa35e411083d7213102ee02c806b1aee002c6c380211ae2003c6b7804701ea186c6c180890176053c6c5838b1afa088483c414f804235c40058d870c36360c300805900d635dc0008d810d86489a05dc0cf00b2002c6c3800f1ade03d405780fb1af609940a9880b10b6090a02cc06b1aee002c6c380011b02003c6b780090b1616446c2805901f600346bd80cf0cee09941bf83790cbe362c6bc86c3255a48741214059800236040078d6f0b2236142c5806b1aee002c6c3804700b208546b981ad029e33c46c582ef26b901660078d6f00d635dc1ea80011b02003c6b785911b0a162c0058d87008e03d402c8d8b01f2053c64a900a80b302ec0358d77000236040078d6f00b2011c3618275204e408c41682c484eb002c6c380211ae2007c00480891b06145c30d961701a102ee0058d87004235c400480cf017602246c1861b0ccd02ee05d8d7b018201ac6bb800f1ade016402380f50032409c805882d02e609d46c583851af23f9417082eb1ff233c213ac0011b02011c3618c85058502ee0358d77000236040078d6f00b2011c1bf83791b1635e43618087056a4ab2035c06b06f635ec1c38d7d01763fb2121c0211ae200046c086010c3640746c140bb80d60e046bc8087008e0dec6bd80fb001e35bc02c83871afa0884401885f019e002c6c380211ae200046c082430b1616446c2867901763e0c6c186012039090e0d68cf100d60dec6bd80fb001e35bc1c38d7d04420e046bc80870182002c6c3804701ea00244298173064647ea0a7c51f244902ee28b8e9280d7) (q (ReplayFast.packedGroup 6 0x822403c04f00960832402c46d0add200e08093fa8cab195428785b4900318c409885830a9e1544af383ca8fff0cbcb06848d28311feebac95f88fd312843d0854b0efa121425996992bb63f3c01547e7a64621ca3f0c0ff03b91f7602494508f8f038c399c049014d1c962ad85591ec51bde3ea8e708dbf1dfc3bb46cb859e576a33cc5e7214d19de9e594588ccf033c1bf837923f113ce38b835f0a3213ca32fc6530395192638f8d048c3300a419b8385262d16c634f80ba8b4f0a1c28487e08b3f009400c82ae8b3b466c35a453d8e420cbc1af45058bce573a27fc7250faa3d72265c7d511b90d3e099834e89331c9c14c94a2892b1c6c74b8ed10b764b32237d727296e466c93c953688ab056c9d944538e6a2212228c739222110e623686a488271a3caab43dd878e471c151816500550eb63af856a86ef1a6425586d686df013c02281b486db00ac08e972a86d312a4937434f85460f2a19fd307067e17442e98bc886835fa4bf8433b8a2e481a02dc05b1b8236bc19d8dba867f4c1c5fe93070b9e2f42192cbf10c8a3032191cbf3181d0c8619089ad132217044ce4321864257244c443218b9a261a18fc97d12fe17344c242f985f2385c0c08d3685f3064c0be8d2085cf10044ac42c58ee60f92161c0cb05b10afe37187468167018c0594113af56044a15ec5dd23710ad63bf87c484eb11f46f142678ee21dcc8d242658e421c42121c71d066a49e489542258de629e210cc5c3287107ce39097cf06b607063979270835b18e42c184bb1d3d053e11c866481f70064090953c81f31c8419787168177134489740b9854604e41e540b78f7a1eec84984fc816b089c1e480ff29ad02c65e387c8815f1dc41f1406f8e560a6c934406d9baa06140cc8d0080d710bc4ae405b80b63bd419f8ebc80b70d0419e8eb880b308c4b73404786fe1d541d7402d8e82146438b40098996001e38f80988003329400040038a0e213c24d40018002001c6c080650006011c6bb836700b633c407d80570012143c0168d8901a20e146bc808700b2409c3f4806a80b300b40038d8100ca143c00480d1071635f41c28d7900b633c400180471aee0bac112821d042e01646c38d711ae63f947f78c58805b362c0038d810a1e000400180471aee016c67882eb01f6002405c8d89109610c46be4001800e36040328003008e35dc1b3805b19e20bac07d800909fe000401680af23f635f48f88d7900da362c2578d7f006a01a43f28d891ff61afc804406d80da361c00180471aee0d9c07d805b19e20bac000802d015e35f40038d8100ca3e1a036c003008e35dc1b380fb00b633c41758001005a02bc6be80071b020194004850b0a06362c6c1838b202900b60038e768003001c6c0806500b633c400180471aee0bac0008009005a05a40b583cd0b5a361c28585031b16360c6c49015070a35e47f28ffb0fca01ae8b390ac805b001c6c0806500b633c400180471aee0bac07d8001001205cc63081710b5a361c28585031b16360c6c490152f5a207c1c287e51afa44cc6bc40078002002403580b7005a001c2c5816b18c205c2035c0471aee32c4001836700b633c417580fb0c31001e016806100d614040038d8280d7000c0238d7706ce016c67882eb01f632c405a40078012405400180471aee0d9c02d8cf105d603ec9ae8d8b1b120e143608d79201220cc7fd88590fca12640038892805b000c0238d7700b600b202cc04707a235da023c0470382000a023c0630006016c6788009202a360c02c8d810602011a02cc0630012428a023c0631b12115400180fb00b633c400480d10a26362c35e874514ca477c42688590dfa1fbc63a40039af6000c6c4402186f24b42007d7911fb60d7a002c8270fd9000e0048003000a35dc03180b10a1e360435e800b1b15001600180090d7e1b046c58d8106fe2032001c00300c2018c6b78d77001e2334001805b19e2003c0318d7705e6229c0308d6f00124b5447f81810f5622346c281af2e2e17e4002825c801f000c03180612686000c031805b19e235dc0308d6f001206041ea8883035e06d42fc825d0bce00167e083ee8007016c6788307001e362c02d8cf1001200140018d770db60dd4023908b01a235e402c837d201235f47fd87e500e205cc0358d6f23f608841eb908f0a09000e002800f1b16016c67880010012420427f84a71b02143428890511b06361c22a91df10b21fbc0108fdb1aea00cc0a7806f000605cc0b4402180b633c422a91df10b21fbc044837b001231343cf82cf017603e43ee806f01b605cc6564005801201b46bb80b106f648bc6ba8005029e32f2002c05b19e200040048c4d000600140b997d902d606641ec87a11b0a35f42ce802102a73f3c16c414f80b633c4019915b0a1a360a036c00f1b16016c678800906ea011c84580d11af201641be90091afa3fec3f2806d1b02142430c406d80b633c4038806d02e600d40358d7f096247ea023c37500b633c400480cf09fe011c30c8cbc808f016c67880010012000c023800510ae05cc7f4910b02d103e602d8cf10002313401a80331afe35d4059c26d197d016e076805b1b16017c00480b3001635ea059c05b1b16017c004903b00b6362c0d680f91ae5016e6c4805b0d7a31ea02dcd89096e12f40598d7700b635d417397b480b712dc6c085091b12) (ReplayFast.packedGroup 6 0x48ccb5491111f825bf48b08f37246e42a2888d6fd2f2d443e6c18584a217077c0844e2b888e112c7155107a1ae261a882c77721e7156c87950fd8cf215549ed50f984a618d410450f38ab200aa878d0f11716101c52650f187ee0fcc54c50ed8b9a29ca872d0e507e6101c4f950e5937e0fdc4e650df808a0c2c7fb50d9808a0ac43479796a1af1194bac50bd84da0c2c85cd6a92466108285ac22b223942b62e185cd14f1429e115825ca1471e7c136932f0dae0ac434c8986a1433e04ad782daa13f101c4825099953e0e54514509782020474a9d82b0a123067407e901702d53ad675a84471e59423e17d931aa11b040491d50879ef6229a841c5791f0941e607c8519230d41ce59c8857174541a61ff8daea0cf26e41fe8b44a0c73d3c6148c090b822fb272fcc210c8a3002700c3ff16690886390869f065a1c4a10ec5910437060c879814c842b087410d82150442397a10ece01042608747064e019c0237f282dc18102ee342a82ccdd3031a3462828c32f21b5413e2e1964aa09b156c084503f81aa4d7281dc647163d40d634e869f1b0540ce3be9120939340cc4e686e5139140ce37386f3142d40c602f80432f8d40be2a985b6a0531dcc3b886210f861c4a813cae526fe2b8a811c69d09ae1c6280fd23f1811407680e901f12de170c4b1501f8b8a17445b9501d92c22d742e58b68a037462c21d4871867a21c2809c7770792040465f50119496294c2e68a449edb1cac7b694b324f140361978d62a01716342c78e3aa0130cb434f96faa00b0cb413c4ffd89a2001a44cd7530eea22627f9c2c7062d3fc6348973c9fdf17cc13a4fed865a1a7c13c4feb8be623e27f4c78b28353f9eb6693b69d1f179c0af97771d1e01fc01285570cf25ab27f2c47f1a113f8e2a582bd0bba35bc6c184570b0122760af889c9f8f00ac34f92949f7f146426c4fb3837e41027d7c29b0746535408683608d47195c3514fa3895235ba7b6cf6d0d613e6619487149f2f009c00e81429f2b1dd40b281089113005c00f805f11113a3e0af81b32eee010c0a1494992923a3a7c1c31d1da13dee39f80989edb466c15386b89df752cca214417837e105a77ac5bb2d7216e276dc2c5070e32324edd48113b527ae21689ea9dab0a2c14c802a812b07ac04a4eb98f423f9c8e34e9781aa48f274ac54b11a53a4e204894c821f3a4cbf38111021e2c6a749c991123604544ad4e8f96020ff44bd4e77ac022ce23b0c42d0f9a1d84b694e7587fe4e62739cc290b9e2fb2711d4031689385e95f8e17081227a270bc3fd257d37b6be98a989bcb379449983fd147937961fd840512b128be1ff8a2e9bc72ccc12289e496130ffc5844dd59e8e0d626e0d77b289524664d58245123136ee6148245143136e67a382df0712358a6d7c40912b136b69c28b3c9b37366c51c83fd125d366e20283fb12a916862d0915f083136269808d889b1710b48254d8993660ff459f4d87903618926c2c4332091360e08f812f005519e63ce86789b030d9c8f447f98a0e1fe26bfc77d2fb535f6266964c9af708b48484095843a0252630c5f318c103a602f80e8861b0dec18643778f3a0dda6bcc3511f5d2d3e0228b4e808f03cc0234d778c6e57ca6bac19d1f291ab613886ac9ae70674bc74d71805e5ee20d0c1a1229135be2ee91a89a6f0df480c4d2d8f3a5d9246ac50d11a9348603190d89a2717648e24d0d8c5646523e3c1ff0f8d342638e912a9a0b1c6c74b4d018106366a678c54b20d133b61178fe299b33f0cb304cd18e365a32660c639282132f600c90de99631dfc9494cadacce59a2655c62f2cfd32a631d95a2994f1caca2a4ca58e221c5c28e93569947038c8414ca1a7e250a264fc0e325f532560278fb2992704ec09f8051230132461b38c90991f0f7c8a14c8d8ee60f9a645c13502464c7a644c38705b9321e8ac9396990b170c7784c839cd63a0c0ca8d2c98f704c415e4c778c7204ac63ac5f3238531ce2a087752b1215a2638c5cd0ce931ae1c6874c98d31dec92f4c678fa24d4a631c54d24b1318609784850b09316634486a498a35e6c8648582989b0b3c9a14c3988e61602607c12b037130362fc81b8979306fc3034b51888a1d22532c4a90f3a152c2d94a278462077a503c5e30b69274e147859c89971df4265449d82224a6215dc8551e8e10820a8d36f00d30fac1ff8b908023035401780690fca2024427808300ae088c28392f10b263f840088151057612724e8c79d0b71261ebb5812d079125feb2a84d501a2196e32d81ca92fb024c1a4495d8c5e0744a9e49138ef21e64972877691e714dc2ff48dd8d22233623f8f3691571344be1855b027a01440249286914f1c5c3888893870a1d02443c731057d21de31b858090eb030c0608ee90e8121b68b8923a90d703bc12f48618b7203f4b20485f866a09e242bc3b70789054e1f283e7070e054a42ac38705bd17b62f687b690a710a47e9484b8e3e3d8241ec3fb145120e638e86b8906f057c1b796dc906b154c20e483387920f1c09690a8905f1a243ae92570e25169e02e85a6905b02bc36c482b8b8250e2413c639041d1d4e86390fe8e9f1d4c3a787c490431a0493f816523f9206e0ed81e10466187a40bc01b004a04f2408c2151041203e0998121263d203607180aa861b0c3416c40e981d24a3a405c20b0092)))) (q (q (ReplayFast.packedGroup 6 0x10a41f3879f11c9019603280610bce5c02011c8a50d5e019403080c7004623b42f3934711ce2234a9440c7914a152448180c9018e02f4031806100be22bc1d883f3072e23441f0973911fe43dc4714023914a152448186af00c2017c33f85bf0be6237c2a1802310fe2204445487f80c6017c1c6839506220a5c45a467f914a152448186af00c6018402f81b7047a008cb90844d116a0e3414b83108a9322942a4887f11d9152635788a500c601842f3867f1122231444483eb0a920f9c46848918d5e179ca9488e700ca01849a3888d8252448a43fc8a500ca018c43f878d004623fc92b86da911706bc441c23d08992206085856a90ff229443f88fb1102234447b973d1e6e237c23585430ad214dcb97488180c6017c1f983eb115e5cd4462487f8d16229443f88af07f61b9c462959522f921fe032806300be0c5c13d86a908d6130c29b85bf23560522357c8a500ca018c030805f11060f8421486af081210141fe88af118a5cdc1e3877f2e7209ec14f88ff11f60f24345937f12060c64354846b098623cc2bd87588d5f22944418891080e0ffc43f8881078e5ce413d829f111a47dc445467f8be654a44528131118a364c9ca402380c6018421483e1085e234200bc06500be008c00b84c30a5a19fc357849091cf018402f85e7036d2226030805f111206da472d37f11fd228e3ea8d8e9113094c44441919146239c14f819111c9220e6c883f70812220a6c8c8d107ea2242452d2d51149355e1ea8ec891c71cc46ab8ed2914b21bc3da8149114a238c6c883f52e7d36463da8d91018a02f4030805f0bfa5abc6434d9380c6576a6c8c86f0f6a0fba6c7c727056936363dd87109a03164c72a4b4f892e38f2565c68b0dc61a92562c335084d26ee028955e91d71f0c47548ef89661b72475c7110e2e0e14bd348b38a4a41ba244c729091218dc9734851890617c47d087bb0f7a22ca3f8c6390b11185e3b887730be246922c8c77d2cba15e464a452b8d2a09b43594517abde2b2c2e18ac4803f009c00f83c921ea0f1a277c8eb11dd079e0f38dd889db2f1c1ff836283cf368c0f681e71b310d8ea90903b16510c3639492688617020c0448d9e85af185c28b96b881b310840f1405d888e3a7201cc30b04da0b5c16c805f008a437c02e84bd05b600e40a396a92dfa5e5c08e802b1db648cc18684b708d20364a8984ed09de0d7485440d9896e14ac136830b05ae5aa401c814700ba429486f84bd05b65bf4bcb811d05b2032c85e812903b60c341b19685098242840b9916101b234245a740d9854a5ebc75a8e6d1d3a3aac7358dab1d5e0364284859119e914ae02e826d061612f416b82db21be00e40a396a92dfa5e5c0949233061a011479b90a90a5e1c9c29542d780ba437c25e830b04da011402f90d9023a0b5c3f880cb00564c94251911c8fe3011418587f121520b5c393805d04da12f486c90df025201ec294852f1a424204295d16106b90b5e86f8039028e09b418584bd21b20b5c02287f100ba047426090a10a5609ec02f911b08521e7c87e931f0056441425186d70e5e1f2c3c1885b0eba2144923878d1501216e601940d182d2146604940d18390b5e022830b0fe242a4136979105ae0e24be747f1897a1c7494247dd87ee287224dc5090935021e932833e80bb09b4185805d05b65aa401c8147010d1b4e1c7839715c9169e1cb8395137513ae2f586310b1113267a68586867f55acb8c4321867e0c8224bc4970b26163c78e44979e3e164479340df81be0fdc1f98a808357170c3d640df948e101c5b9405d897a0c2c13680de807312f4185826d21be00e40ce805d01bf0f2486c405d833a0c2c136804500be0b6c0ab972b2336017201cd0df097a0c2c136911100720c3416d96a92b5e06ac85280df1a125eba0d5c30b00720b6c13696a9010f12f404340df9c3239042248e36810f5bf402ec3c92f2d00e625e830b04da436401c90a5079100e602f804504da437c18584bd21b2125c88d82d706c6033c065979108423f6c01c81ab0d76444403d84c91ea2037c08e8129028a428498f802b042a113c23484eb0a5a1f7406b805d0b4e386a02ecd010da6021c02e8e2e8da738146ca81e921c9037e86f81ab0365021e06f84491c8238ec71c80871c51169e70c8e091c22383c043c0870b4d035e06b8e0b01b2363206bc0df01ae363a02ec05d0a124092275c53f0fae13ac27682b48993437c136830b008a06ac29586d50d9a128c81881b2892f00e4136830b097a436486f804500be3f7485184a32ed500e60d5826d061612f486c911121be01ec022805f07124c941e490a51a121b441f286d3071209b485493b706723f04ad785130d763e1c1b680d1089e08c43909107222e35e42638039092d131e2638e450a063922263c5070a02393a24bcdff089637f201cc0391c5e38b46c78e351c62180c26340398072125c7258e471c22364418187ab03d2273201cc0390896383a01cc8510072112c70940398fe2216c01c84c90c06364a0d5c26d061612f486c90df03560f22889c38905ad444686f84b70616011402f911122263f7488ec7352145444e136830b2222446c7ed82d70712444a88dc79f07c9444e25e9111296a12dc022830b21521c9c13690d921be14bc02f90a32f220d747e09160a22312f486f852f061609b4022830d05b6) (q (ReplayFast.packedGroup 6 0x1fcb868e59062e3b548b48539075d45a63cf9168a32b08d40b5917581fa0f228b4c37d06fe20b260acc1522d246a47e0913ca2d31ba44a586e91f82449260ad169182a452a8b4c6f5182a45dc3d28fc122d130568ca9301138e094c167879f0bf201fc0dc81b71cb2049c08d815b1e5a0f8cb7886d9071621e24e3cc1522ea271c7e091a9881226c254bc40b152d466e16996f0a09b073c82651958f3e3f041e4801f078e0b3c6cc83e307ce34b4b5a517b8d2e478a8bad13d182b271c60a91750dea3f048bbc409125d45d64e38c151f821ba41e483c71b3257944a551738d2e397a8b6c123005545ae3be94ab21dd30862169049164130563d291690dd21e9c8928a9b8f3e0b3ca2f84290d2e495c36c4a1187fe2c824e3c9c718421bd454686e9183e459caea49c78f56271c20489b1182a47424e3c6f50dd22a6c4e38a1122ce455e1ff89e49537455c54d916b078e0f24027877f0f561bd4204892f1f4e047453787fb0a82559a8b5c7a522d30ffc8d05157a2ae0f1c14e828d22ce1ba41e4877f12963e9c08e8be3116e0cfc47b8bfea2cf0f1c14e971f0efe1e7c16783e7197a22bc79691432de1455e374912528be10a4980807f1cb20e34a66514f82ca384a8a4c07f225245228a6c0fd1b41452e2038a96a29344ac0ab802aa27f09ec0858856a27b0ffc59e513b837e54e289bd6932d6d44ce21690469cbf0b3caa24c158c7e190c72f9363182944ae163828d062d44a614e92169b270f246c983c6a24b0ffc59d5121900652ba88fc7c30b0144762aa8f26a2230f24887c0ff0279442e26780b6a20f135c07c4e9589564f921a7c34f236e073447d443388665c52400c5ef1001175e2eb8e94a20b193c81750fd901622a287ac4d70e2143ce39383a306b5437e051863b0415436618e882ea18f1a5c8f64ced8c6a094c1048ced036542f639e873f01a1145639e92bd0a2a0262859ce3d1ab605ec75150b180960ac2851c46b02164702850c1572215422e65f83caa10b11ac355507b87360e840684f7581823dd283bc22902dd41be31c88e90b061544440c881041940fe3208670a07706e40da824b02e140d61ad835f206303941d85025858e00aa80ac2c70565369e118951a8157039405545918126369a00bc0170b21132600b84c8a027005c9ac4fe3802e4df2043c017010d3f1e00b91049f0f005c879433f802e0cfa7b8c017221d3dbe00b90fc9edb005c81a4f65802e3f8a7b1c0171f8d325600b8c949eab005c8094ed5802e3b526c1c0171b053d4600b8f6c994b005c6524efb802e3bea645c017191525fe00b897e930f005c4c34f4d802e51d23a9c0170ea51fa600b87e89003005c4004243802e090a2cec0170b391c9600b872486db005c1b6433b802e0cea1eec01707b9200e00b88029e5b005c98f4f27802e57fa407c017101d208600b88208ff7005c3fd4451802e1142791c017202932fe00b8cbe9e3f005cba1400b802e002a770c0172c8d3b6e00b8ee09da7005c8cd4eb5802e4ea2755c0172f5139b600b90b09cd7005c7b74e4f802e5daa725c0172da911be00b846e9c93005cb724e47802e59aa722c01727dd38e600b95149c6b005cb5e4e31802e5a3a717c0172b0138b600b96788a67005c2994e29802e593a70dc01720ed384e00b95e69c1f005c8594cc1802e3302705c0172641382600b92789c0b005c9474dff802e422a6aac0171aa937f600b92089bdf005c9064dd9802e42126d1c01722e5095600b82549b3f005c8b64d99802e43d26cac0171f0d364e00b8f709b23005c7b14d8f802e3d92068c01701a1360600b8f548057005c0154d0f802e3d324e9c0171ea1240e3bf84fe91ff5b141f248fb916e461a47bc5430b86559a476c77f1ce1239e236931d0eba1a92472c71f1e7a1a9c18e86890e25238e39680a306bd237e222874c9167005cbbf81d709a21c6c29a88b308a20ccc38a48d1802e5dfc20e84d10e36107c38a85351f0d232e38784269193231c20f977e918f1c7c26880bb0e2a1a5c88648c5883a4d6c3ba862d09a202ec8a686229183005c879974f005522fe3bb88b7802e431a45ac11d115f005cb1348a58c5a438244fc017051a579c34e9104912b09749cb4891813a4142446c31d0689222e39087c49113005c4e943f9802e473c1fc832b21e52206b75820e84b3089c0fb825890ff11dc43b46afa0f6360233fc01702665a2a1bcc0ef06f20ec22a4c2d32c51125e07e816a87df5a440b542619a46064c70c4191830205f469c414986ea40fa064c7210e25031e31486f6818b18ac8e640bdab6637ba032cd0f03da33e2031c60109b101867968edf0d823c8a02fc4971c7d008e051872d06c1005e357802307ee0ffc03288b7002e3f0444a401780ca008c1fb86af07fe22dc00b85f3026254a200bc02303ca101c1fb8065113e0ffc45b86af018a02f4030805f118e031c0db825d0efe018c02f8017062d031e0f2806500460fdc357806100be17e42f3814904c223240d7810b1201019601184070d5e018c03083e1191a10a403280c70b7e17e40a483ef2e720f1c3c1944d0321031e030806307ce1abca94805f00c206dc3b580c71f8204c41e3801704c1031e3cf86af00c2018c646806500460ffc1f788c11112468c2358483119622fa011c8a500c601842a48903004623141f588d107c2) (ReplayFast.packedGroup 6 0x280a915c8e911c218ac762915f282606da65bc07f0bce5ddc637d0191fa526be05c8cb7135e101c3d580b9196e31bc1e383c91f4e5b6c0858a6f287648ba65bc0b9248e02e437286f318de0f1c1e48fa72db6042c53891b3245531be65b91250dda31ba65bc6e50de632da923c6e50de648fe2048930935f10244d7523d8b9a29c291bc029003a0aba4d7c92f0dda26ba918ca3b080624c2917ca7b0dda2ffa605d4b9181548ae3d286e5007d196e2a9865aa423160c25d858684ef09dc38a51a98a9a18ac87ecd8701fe1892544c7750c3d165605f9584850f15d43bb40b9828e1cd405c414b8efa15343bb40b9850e052c3cf859505a602e425a90fc8173051c3cf814b050e16541698a89017243f636b86990d9b47bc1e440b98f3e165416a822505a6128c25786cd23de3e442c480b920ba459a2cac6d90db61dd434d869923de43f2143c1472352052c2ca82872421270e12289c2a42348440ad822b0be61e7c0db81b3096e01d408f8f2d0dad48462f982250f3e0b541be86d922ce470a2cac1470e6a1e7c95d81472352052c2ca815b24220b4c2f984a3096e360c0da52118f3e1b643ba83e918c2055c7964595844a0b542ca50fda6e212bc2c24f918efa343c8f1482da1fa082a329c5f90c23095c32945958f3e20b2143c4290f06495a0a5c6110296051c3c185370a7648442148595050e495c7c852118f3e0f941f1815b05aa08927c8c2d30f3e484436b45959f821e7c1f3970d046a207c12e93710db21b6c79684b7025a06e2143c2d30946261a112c529181d085e0b983cd01ef19143e6866f042e03dc9a6414b828e2a243088801044a1e9429b93a12356530207bd1b30a863bc407b85950b2e052c7c88286844b14dc11292250de6489eb028bdaa44b29ac2e38a6c844b51a42e185cd044920063cf84a902be47c44004611828e14a4308521f86560d6a308c79f028e14bc29d91a90efe1c6c34b8ed10e6a34146da84950eee34842a48611243a3f1c7af82a307961d6490f52219f0a4cd44c9521f80920d8290dc435243548760eb84370845486e21b80d09aab00746aa521587924e8c4e74e0fa042383a908c699130d47be09c91eea41b18dc904d1e10b06160423b8d82a3c318dc2a78d0f1b06122c2c451c38d36470a645c6390eea322c2c151c38eea1a646c1858291ff23fc21150b186b642c41ae51a995125de28bbc67f079145ae12781b6a04340842c151678f861ef43ad514b8eea16a4b78511ba23625342e58b10a237170c2e8894e9b5f44d40db4c0f8a760342544c14714471e7c1678db4938f15348b54037806e0d22249c23901a1051e3d284932f5e051c51189c694cf17642a5807f1ade3ea4835969918c25ddc25284a100563dd46fe82c70631288e37786e507fe58f4511917702be179c03f9129229244ac25080868927051c4e38a6723e21bcc37784931509299e4e386f30dde124c542814714bf12a43d0815f1003179c33c93f724ca154c36b93391fa5124e8b98147938e1b94377814722ee271c37781470dca1e94bd78daf09262fa4400911a8b33094c6074493938e1b943778147180a150c2e18daf0f4a50dc2968bba828f459c4e386ef028e1bcc54241478f4a459c4e386ef0de629fc6d783ff2342051c7d38a72828f1bbc379879f14ce297c1e48455025a0474796914b0f3e0f9cb78814709261662533c5430dde1bcc7e085c3081e50dc5338633085a46a416991c31512191c68151c38c663f046be8986a3531e7c1f183e72352056c5448fb10c7e47828b3c40922ce0ffc167879f138e1bbc8e18958a35f03fc0f051a98f3e479a8b3d1af1b5f271c37286ef1b5e459c8bbc4091369323e163802b08e6323c2615167938e1b943778daf184a1e94bd78c0522ce285403f85c7048a0ffcb1e9129225619bc8bb863f0c822fa460c85f31a1e18ac4708e0f0c3d45de37286ef11ee30128b3cfc122370ffcb1e4daf938e1bcc377911b150a271c377911b07fe459c6d7511b938e1bcc37787a522ee2a4453f91a9223629ca8d4c7a507fe4684ab18900a2ef1e7c16795e500fe5c3472c831722d23b5454bc0f3075d2a162048932938f1e944e38a8522ee2a5cbd791a9240f177c03f9777049e360416595daa3fb177c03f82532eed2a5e8bb8a85138e47c44d89173152d45de374917712962a144e387a522ee177cbd786e90f42057c03f91250efe44a48a4912b2286021a8bbc9c7150a47c437a9176a3f705940435177a2e645da8f8c15f0cf212a43ba93f72de2195c8a5c2d51b012a16542914b2351452603f912b225245248f8802aa2972a144e3914b0f4a5ebc60083ff167a200447b8be4a3ef1a7438851f1823a49728a5ca85229646a28f7c125005547a679696f0a2972a144e391af22952a163748a8523d22ffa8f5c5432e3547a6374894b0f561e94bd789c70dd20ffc59d880117c6477e2a195668ca718a434386531b0147162e585c313152a1637a89c7150a29ec8d78c158812265a542c6f5182a47148bb91df1509446e1ff8fa723412a1637a8a852b862a14323911b279e3ec4211842d14b9479e32383e308523ec28efc9c70dea1e948ef8a6f07fe23dc8d051e1a2be10fc310838b29c5477e2fc877d0a9a49d48c094cb239b11cc6c151c5938e46bc98082cf0f3e470e1f1919507cd46beaf282cf0f3e))) (q (q (ReplayFast.packedGroup 6 0x304e91996850e252ffeb62914c922f102448286ed122d299e3918a67135d2fde3918bf705520a5437c8f3708ea393a5fbc6b3242e1be25f7ce091da61ac25f1c7370fed14d63d285352a6127de0b2815290db0d0437689f710da174c49349f78b9a57d229ac0b90e4614d4434c4830be62e7229ac00d13ee14d45f188690b8e21b25f1c5cd0b862fe43768a788a6b003429a80b897b708e4ac54a6b8d2a0b6405745358e4614d24ffc5e7228127de05c800d0e4614d40b983cd131b1e0c3d29401274203dca60486d97ba1bb45364869979a1bb4535484182b610dc1f0473b8a7612f425d81b9036a3dd485746f9935e055c769400d81721c8c942954308ea1be4718879f0f4a02e42978723250a550c37c84751b225efc006839929f649cc4c685ff0642096c347879f0ef654ecb2e8105020e4cd46d0909e8df35de4006c0b90e464a1423a9543001a13b6bb48d90801b02e4347873b0e464a143cf9543073214a4276800d1c8a200477d86f89003046cb43473b8f3e1cec16a86d88df302e43919285090e550c8308ed0873312cc01c926e801b02e4391879f0ef61a3c0068efb09da550c1b2c15707ce00e4069d65d0369003605c84ed29f6550c3919285090e14a4347879f0a5e1d0c35092730556418443682630a561524937873b096606d40ad80d101a60032160c9ff13ed00360b9879f0d760f341f181b9001a351c37c886510d2218c7fd88410fde0b040388d3b19ee34f41b2833d073113b605c88010e464a14243868f0f3e1dec258926f05a638247e3815707ca10a43d2878309da1f32506ca0d047e09144d4448f81fa04ec027848e979750bc1ae4b9d88f61ac43ba86951ee1123e35c86b3091e3b4a533d1751da526be3b889ae940336443498e2e935f0f9c1f2852b2d5114d6b56852b2bb5149629a852501a1268606180cd04b92636347879f0ef654ecb3d80b322960f9a4c5d1c5284e2f2a4c0c9151302024c49f414793162f342e5898c8173051c29b80b8931717442e1899892f310b4a0647fd8072130a2c8c5d30b8e266205cc5910ffa574c2c887fd017226bc92395d4916717cc47491cd23011ff605c85910ffa22cc3fe859112f2582c2048997286a24524bcc0b9252a1ff42c889af07fe4f9c1e383c9053a049445b497787464c22459c3ff2a4a4f9a3fec0b90ffa04ac4d78a671f4e1df42c88a1107fe17cc03f950924b2318c0da84850ee615446478b2a8ffb26bc05c8a671f4e16443fe85c714211ff67d38a110c8a0ffc6f1866e8173164405c88b317b60ffc59988f717ed02e605c85911316164445980b9182a23dc98040b98172164445996070ffa2f2c4bb8fc12ba125de322939d13f11ff62c887fd1f820ffc5908543209210a4211919d037648e459547fd8b220ffc3fe864511ee4e744f247fd935e16440a38b2100fe22e4ab48bef13063a3411240b98b2222ccb038591017222cc1ff878512ee1ff48238bca92ef16444bb8fc118422bf24bbc59112ee10b48249379140125de0b980b90f0a16441e680f7173922ce2c889af028e22cc4bb91e72ba525de4bb88b30b2226bc1ff89a112f24c02501c3c707920a741468d9913471a7419f49a19342262e204898a934310244d7814712aa0f1cab4829d051a273c4d0802702ca3b6c75c8983886e08924bbc8b3135e479c0a3494b934e17344c548b38b2226bc0a3894b1166574a4a5c0b90b22252c3c289af07fe25dc204895512f30f241e38133051a3664401869d196125de20483ff12ee255421695730f9a268431f85530f4225e481784b5239125e60b289ce929726bc0a388b380fe22e465b40b992f2164405c88b3129525e62c880b90f06307c4d78be307fe2cec1e383c9053a0a34085956918263e1c4a5897912022ffa4bcc7a10efe261c7e99143085256ec8e548b39f4e44922c8ca030dca02e4700897914061b944d780b9028e22cc3d58590928311cc716459188123b3c2ec911513060ffc4ab83c72e3e549414e894104b6245c05682450b2122ce1a0912b068210244c683ff12ae0f1c1e4829d051a042cab48803134615c423688b31305477e21491b492f3280c37280b912f2380620489a892f3280c4bc87ab01721b9470091d187fe530a700d52526f238024bcca030dca02e41a089790dca02e4895c4091d9f58244cc49798dca02e44bc8409131925e637289af01720ffca6193791c020f241e3810b1b3210243c18979085a4744a0d85710c7e268c2368ecf099a260a700c409122d2fc67c3862694071eac0a380b9135e477c8f386e514062fe45f88bdd1f4e38025f8c54307fe559c59a4a03a3be051c4d791e700fe22e40b98a031f822fc42f9812b036a056c1124bf18dca02e41e68bb307fe48bc58b4a03a3be051c05c89af23ce01fc3728a031f4e46ac5d9c3ff1645280e0b986e50172280c3228bb3273a27ea5d9c3cd245d280e4d786e50172280c5e683ff16460f24894912b021655a45f88f870ae24db423681bb2efe2eca8f3c07f11721e8422a8224991f323c8f351df8f560ffc4d7814700fe22e465b86e50172477c7e08b3515fe4e3c591522f8f0603da8efc6e5135e02e49178bf9166a491c8ef8bdca45f1e0c0b986e5135e02e4917924715fe44cc59152478be64526098914908e64b02917c7830dca02e41e6922f286a03dc4fd522fa6f2) (ReplayFast.packedGroup 6 0x1ae43ba86930d2a1f0c6c18586801b0ffc07b80b926820a7c00686e9091e14d458b448f8b3a003437480b91a1211ac07b9341053e0ffc2478c851645003605c8d0908d603dc9a0829f001a0ffc2478b19190a2c922cec0b901ee14d638e85348a57046c82644ed9f0e187a247c0b9087a03da244d7e517be174c4c7443d8f421dec38e93411a12245ca5b8cbe88171a3c72f440385420a3c01542e79a1e21b207bc0f7001a0b9c205800d05ce308407bc0b90e3a03dc05c83c705520a545f78027130d0b9e05c871d017203dc3cf9269052a1dec3478f550d6103de203800d01ee0b9a1b2c5c314f9061e53985c314fd03de05c871d2ef2061c07b85f901721a3c3cf877b08060d9477d4403a50a014c3cf82ab0a5612bc9374187a68202e207bc00d0172061c07b84830912100a205c6f50dda102a10bc19d191903de07b80b90806061c006848f0dea1bb45f48c25087a00e42768cf7180a085c205c40b1369085e3c18216891f03dc21e80451fee100c1e480b9001a061c20180f7087a00e467b819d07c210a46478cb6880700340c38bdb030e0034173c3ff0b3903de1e3800d030e13b41e682e702e6123c5ed80f685cf0b9c201459d94761ba451e448f891e10f4259815f1fa64d1c214863f0f4e1f32247c3c701721ad43b88775030e10f43bd81532ef201d40ab859c887b00340c380b90ef610f42df84ed0906099c261850f15c2123c500958e891f120c570848f21d600a45fb448f8906542c2a58d130f8618e48d28b9d091e26ba570c6b50d721dd488f44ed89da2b84374923d151d2b868768a9089db1bd43768c250b9a2fa221ec43d017213b400681870906122660a82a5052a0aa4687975f14021224a92827b1a761bd43768303142a2b844be8bc09a7700340c38c21881234f2500cd13024a280260ac6b507961a4c34a91ee94d71cac77d443d94d602e40c384ed087a5de2244d513131a122221ec4830be6308441b843d21d529ae05c818709da120c35a86b90eea1f0c2c085872f3217cc4c6c7710eea1dec0a980fd02d6032c11a8a6a89db00342768c15131a34ec05c82a50756351a69ec9310dd224ca69dc0b9182a2634154800d030e0a5438e8bef0d2238bc15284ed2ed234f42148d3b02164d9a69ec2a9052a1c745f7917507c134ee65b86e9126229c49208a7c99ef1e841f38165140132de548904914fd100e20186e92461100e51e84031265323e3748a8f209229f2610c72b0df30a9c37c86b081ef1e0c61086e9151e29c407b8a7c98432a4453980f714fd30561e3898daef205cc27683cd2bb626325fbc027003a10f43958bee97630b641bd835a89db00340c380b909da11fc44d82d904da13b425d8bb1078e5de25d8c187078e2ec491996a907b20e1c01281b5036e31b40fb90b4976305cc1e68fd3131913b60c3800d01721e945d8826d05b20304067853f0e52544c34989af09da2fdc0b2956e97ef02e43498d912ef12f6e37a86ed07fe2d02173c6f508160b9a276c0b9030e544c34983cd02e65ab42764bb19d8e1ad434a82d911370304067853e90eb42b491244ed89da26320c3c0b90d1e1e7c006877b079a1e945d881870e5652ccbdd86b1054e12f49ea8efb2e625f5423a84bb244614fc997926f1f8e039c05f80f110ea40e448b8101020a041cb43832124424cd4789889b060a35a20c3c0b9001a1e9438e81869763143c289932e830f4f54347879f0ef649a435897312faa0e64243847509764cbc937851305a614fc5f78fc70556245c078859510ea39bc1de84ed2cba0c8491081071d023ab46fc81871ad122a61ff8e92801b14dc006486d9b065c8a19dc9171401003600680b9035f120c6844111aa1617643158bdb0b6d003605c8723001a04449df83a3053612f418d4111822202e4006872308de006429781af17ee0cecb6280fd02c214ec4549652867706bc3d28bf710da003405c8723296e11bc013811100320cec7248437086a089219dc72308de009c2ff8bb126825a9419085ff0e4611bc391853b097a198445c950f2de60cecb7f8bd297ef02e4006873b8e4611bc0138019296e1e8439d49178ef61a44b3d473b8ef61a4475a41af822202e4006872308de01fc0ab811b117206bc12582248223003405c87231f5e1eac05c800d23121cec48b886d01721c8c006846f0a5e1e942ff8019015a096c013811117fe385a088c7a50bfe385c5d8846b07fe3a4c2b88c850222253a5d8c7230d62535487587712e15245e05c800d231202e4391800d08de059439d813f0aae042448b81d31d72089248bd1c71d72400239dc00d017201fc39d83a305360c6a39dc0b90e46003423794b70f063424735807f1172055c29482250e7612ec07f81b7047a08ac3d5891694cf17342e18bb0922f108c48b489b9b9635a4728889b1d01245e3488723066e1c4c39786750f960ffc2168afa90db02e4391800d0a6b1e7c34782cf2faa49ba006c0b9001a21b4b9e84830a6a53541548a6690db14d405c93411a1211d471887a50172003429a8bf726821a4471785ff052a342470482a5055221b4297825b015a30545ff8916982b14d405c800d17ee096c60a4c1f9b963a040f48eac982b02e4391800d0d2214d49a0829518260f843d28bf71c5e17fc1528d090a5214ec25e921b02260ea47cf8d631a8e1cbc49694f11251)) (q (ReplayFast.packedGroup 6 0x78c9574efd884607f44764dfb9bf64ab46b540959e2a3a0c77e8f291bf602546e6535b8d2e4d5a032c0651a0d4d663ce869705121b729abd3a7223a00aa9a9c7f7114d4cfe34b8d7ea67b08b481c533b8b021f0c35b498d8d1e263299cd04913394cd6140897ca6670e2c36d532f9d5e05f47295329aea21362880c99d0c8e2692703c1911c0e3522708c63709f9359e267927e9a93359c6a086bd1a91381e0c88193030238443608e0685cb0d9c8804005800a0b92992c02d0e2538861c283369bd305ec342802d0d3a3e2a0bdc8b70e2505d67578d6b02f6394a05ec17505d602f20bacde902ea38826b3c6bf1acd46368c682e905de35428c6cd4306023b32130c26107aa0f4471e4261a31a3b620c8c19104c14c8e013801d0279446688c83caa6431dfc7e35007a00e3ada98fd09119194c6eb2e89cea633014402983ca93a71dd43b989d297e730243238c1c850f1dfc1e48bfb050d0c8e5f9832297f71a6434d86cc86472fec32383229efb03c429f483f878e0f240278f7c8aaf12a43ce85b9078e0f242ab883ea62b1b8c983c68b087144163d085e302be44128f1cf2d23c54bee1d687aca5f35c5c0af87a12bb6109c1638d21100627fa4f6c9ed168e2d7c0df96d2a5eb1e1c0d552ef88d64952973c78725cb171c3d650ada15a1eb296fd49116c54b6e0988feea5af1a943b1856ea5ab14442da4c7b8c6e31ea612c3a318494b466ec97c901a1369e7248da7005548be9178b110b8e2c4a967c5ef266606e40da8551049e05c2195c32b0fc3109c69787e0a43f00a41d18ed50e4e487a966c4eb25360a441e552cb929a17344a9436980de0da2451c62911454b1e1e38421141709ecae0402380460de4471430b8616282a962c13502463b4a6d3c1cd1b4e406a635cc6b00454b0e3189798a5832d845b28fe916bd45a6260809aa11f0a7c763508386f60b7a7f0c77f237d27d6a3789f49d0f343c19592c89afb0dec8b445998bde16622a4c69b0a9135ee22d9082806700cc8474d778c5a35f223cc0f11af50c2e3498478810b021418548ab8a9e35da279c4f30e250db61b682b080af015c7f047fb8c5a22aa284c77f0ff509f6284827c92ff154c4bf47e78aa61f9a0d3d6ed034d38c639095cc828f051c743437586ea4d72044c08927a52e56647961c941738c41e34915a82a24541238a0a93eb4dcc4f142c1858217342e389f492e325c42e185d112e525c64b885cb172914162388504a57f014424852bb84aa0822952c5510a9e4a9295cd29b23454ade3bf854b249633c40928f26a55b05d472952ab8aa63c9a954d1ef254b384c1e547898f5a1d7c3c492a4a54f0fdc80e503b87ee40ea952c3c7079209ec08597630ad62d8a94ec3c7024a384a94dc48508e647bc687979ca5271eb43c387890812258a477d18f2a12322c3b988eea51f582cb07504f8bbe413a93fce4f004a22ba93cc7bb06b549d6098924a981b01fc1298c0ca4e711c473743b386aa0eca938c54b0bb21e742548861079149962a38647179126c695389b094cb176453248b5916a0f2292fd397046a06da92ec295078d104e1548412a4a30a84209504f8aa6193ca394bcfa09e2f3c2e8899aa48f28dc2e68a30a483179ca39503ba07617342e98960a47b2c5c2e18b22a4730e544be51bb8bf246ea918caef0b9a2ba2917c5cd1803170c58f44818f3a12a428295fb08e2120401581591edd2f965f285c31801444e59b85cd16310da625494b30d1e0da488993d8a44f06e407e81b6a44b1dccafd8d0ea44300345b386ef16c5485e2ec91c0a3cf08c486851cd8876096c11d51cb8db64dc436c84af2c754726242804f0b1147166878c39027600ac23984c8987317cc2c185f31872360a5f8c3a317e146a6a038c0aa34b108c21081c90666034258acb330b9a2c528bac4b700721b6a24cc09f09312fc6393944683af075c5f8514d83ae18928a5c2a3242d450614883c6a25712a4890c15d28f64d1a88fc4b508d143b61d3807d0137026c18c50ad8ebe1e243c29533215a2d6285ad469244d42b6a1b8b868de700343795061852a2fbc0138e30a077259c2e88b60864b0c9432193a49ff7382479b4ff786821b944834faf8dca166a7cec00d07ee102494d46f38f4a1bca647c3f707fe2bca379d0f1001a1b943798c8e9eab51fc58b494b87ee2e02483c90712953bee0a283c89d9f18e47d48e8c93af1fc44eb906e9d6b01fc749cfa9025617cc92c855120753a363ce84a90bb2152c43095e89cdf0f1c14691769cd7057433c4df98cfe0f2a6f1c239046a16d26e5c2951b2219fcb3e4d9982625d1a6b4c3c70792167c41f49d3aaa2274a69ec7630d5134ee1b782b299ef17cc8c04cb788da4a021b4c79d06d1329e1fb8b5881ef09ec07b4c8f87ee293a642c7271f5d2f2e5e5835a984b5d1465340e381c60d72610d1a911d1305608581f4980b0fdc95242bd9b060af25fbca410f952f7e3148d8697b71dfc1e383c9051a0a7408e8bb19e5a44825cecf2d0db10b6613682d890d31c8c4344a0781c2083a500c0c3075d26d61bf831888f311e4a89486da4662ec23d3c7fd24dd1bd6b2e813c8ddb012c027820e8dd301dc18b41af86821ba424440b982be281a006c0b9035e003235ac4830bd6468c570854f0b3b1544201448f890601fc2f990eb0d26153c7ce40f78d6a) (ReplayFast.packedGroup 6 0x3a0e9549488941b28342608919896e16d227ac34126fe1222172c1af078e0a7401a83c9027a528c0e9842308520a5ca349037019a02fca2a87d7053e0a3412d877f05c21aec9ad86970bfe0c8437a8a0d09ea00e448582e5122a24643778e15a67226b2172ce671d1638541728e9892173abc6e6890b1d0513d629f86d509ea4382506c3210bfe096c0898039081226c64d8823f28a126c67458e1507aa2e148248b72835f0f1c14f81af20664b5450689b1136e4d6637189b893631bbc4d852d5806a0f1c14f81af206601ac21d825b26b24b542ab83211d463ca448c86ef295d4f2e37a83c8a6b300d441f41af878e10ec01a825b27960c3c9ac84c1107e15ec7208bd3035e52ee9ed937f1ce54d661e3830f0876096c01a9359107e155c1908bd2a6b30f1c01c80350efe4d642ff53cb88760f1c14f829704b600d49e592d5286252440c88bfb28e950c6065946901354f2e41f8112a5ab0f1c14e828d006a17fc95cc77f26b54aa61fb93cb204d25d61a089b692e725d48248972a4e32e7c8f583f516cd3ebebbe91af0cba4732784c6ef180920469bf93628af71024b314035878e0a3414e8035050f343c95c4035878e0a74146877f006a0a1c867857b061e0f24092881128aa47bc68784730b0246048b3945928f612dc2da857490230f1c01a8287051a0a74867857b079200e403e8f091a1e2042784c3c7006a0a1c146829d219e15ec1e481252552152c21d830f08e612842c0886122ce0e4c3c0872f0b6a18fc3e44ef99df23c2419e8dc8994b235c5fdc5a31f5e598a2bdc3c90efe47bc687847328224e34261428789820a1a2bac8b70e6a58d2143c575079215ec2be83c7053a0a3468791ef28aa17c42ec80350efe4e343ac831905760a1c5fd878108d2135ca7c927108523294949c9930f993ace759844b1e3149c612d8ca513263a6a4c0c25b122a26046d44ca584b60be42048bc68aeb0f24260857b078e049401a829d052e1dfc3ac83191ebe39c438d875102f500d61e3829d051a15d401a807d0792049465291ef1a1e21fc23991812aee5162652c3c7053a0a3468783c70aea00d401c83c900fa0a741468fd124e22046092816d1fa210ec12d91ef08e646042c0865d0f861ef47bc91af0476049440888b7194949c621d83c70aea00d41e48125051a4aa403e84a107264b5429f40358aea0f1c14e8297051a0b841e48125006a47bc687887f08e6460478dd4591d4b02fcabb4035824a096c21d91ef1a1e11cc8c091af24e205b432e811300d6264c78d8e7d1d4a357471f80db006a3eb4869527188e616043e1887f24e2226c19b94268aeb13042ba48118efe47bc34e94312c6915d61e4857b0afa15d409285f10fae17641e3828d0efe20448f790e1271a1a74234850d09ae14fc05f9458902317641e4857b0aea04942f887d70b7e0f1c14e829f052e0a343bf82e123de438421d977d04b641fc45f8781245251bc8d7929328ea264c73e8ea51aba38fc4088dc6a527096c0359663252650a417c54b9848a26b2485c1e9121552be4d691ab133952ae1bd83aea9470f24887918aa92332f40b45293a526598aa44c96d26fe25aaa43cab9072a2e42652d1af0b7608ec6524199833238f40c08d5a833306140cc8d18a9031c5c7bd8336a8ff39046058e3f02fa3a92a3ad475032605f468c54759c1a06046994c1f983e242a885cddb121540ce4d983f712d111de23b910b2065334638d8cd10e2151be013862b1223135c6c34811805e07a44888810a8d3032c05f83aea8b307748c55455ad7e43a4211545188120fd44f94a0d8876096c0358ea712324dfc506544d86463cec5c18b7b1e8a2dc2720ce4102fa3a9a488d41b1221512e4d28991136656344c25447a94215aa5e0c6ab22fa11b45e0449d95ca12744dc543da0c62fb4617943d1789510eb7b80b0816b02d49e781b6a8731f0c8864bb7976e17345d754358846477405a81b69817302c1915431a17a1b6aa14c3230dde46a2a13c69d27a2226c9924de9a40a37a2a0cc33726492f7e26b8bdea82b2fb44dc8a192e3a307224ecbc517da127450c501f828e4d8a5f9cbf3203d504eb0d87cca03f2fb480f8b90882f246c4d2896f082e25ea886d023221a23029e8c4cf225d26a64d689ab27a226a298ad315185150462ec84730942130aa03c69d0e314c565f08bb918464c546135245a6c649149fdd35f136549169b1935f182e308c9228be6a7e32da45be93ab17093ba677490bd00fa0c629f7d52d0c414e163b984a30daa11a403e93848ffb128c86a87fd0db91b5618c86d509854f9e03e90bd22e94f6e4db8beb0b9e309a739ce7313714f2e9e593d32efe4f6a9e5d3cb2efe30c232cc4d50cb14f6e9bf8a17136e2facb8e8c1a986330c460e8fe918514f4e9bf93bea7972f146178c31260e2fb29dfcbc3068e285a9d9c46d17d94b069608bdd2e2a2f5a9d4c48913714e968248998a6c7306c9218beaa3f3306c4db9363184d129e253869723f12ea637186ef142e2e3c60d8fb317514e664d386e31351302e60583250dc6501a605c3250dc6302a9cac32305f2266c82489aaa71b128c2319634a70b133c29f537d89a614fa9b9c51324454dc677582e91e294dbe8a185b8a6cf0f1c1489176a6cb0f2410088eca6c7190c17c53619426305c5d28fb317154d767fa83c8a55b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12847e187e500063c7249ec3c7063e071401a807f053a0a7c146877f0b7e179c72783238f061a743d681eb0c7a2434738871b0eb20c8a486d429282507ae34e802709ae3e1c2cb87a303d50c8e18c87511ebe1c4a18fc1c5006a01fc1e3829f053a0a3413d89eb0646393c55880270d3a0c7c475ccd11c6a117c261431f8b460c7c25184c308d64a0435586a90dde1d8c5db8569175d0c8e2d189eb0b7e179cbb187830f5a2fec93f84a30b2e0c8c76887351ebe1b6a2cbc0270d2e135c7c38d870f865202191cb9f21120c8c2a38bc90b2e0f4c5a947f58e3e44bc71087108f133dac2dc455787ee27b20f5c8eb1b0d07167d38034835f2f1c32e8e7d1bea371c0f58a05281a282201ac035035e21bc0e283c707925154b8f827b053a443ca518423084e51ec214831d0a6e51a42ab878913723cf44a2478990de0f1c14f83c9053a0a3413d971f28aa1dfc3fa92a70f111fd69ad82bb0fea0c623c4c93d180a24343c4493d92865d8c49f4557ae3e0f1c14e83c9027a105c18e822b0852042c2048556921b24343a283428aaf21bc2ab8113007212dc2da8bf3127a16d44b9455790de177c5f985bf04f6155c4868811007212e4a314973921a518c408455785f240f448683430e8a064220bc629288107160d7886f2e3e07121dccf09206507160d78537035e00d40e2827b051a0a7c14e83b90aae01ac4b989b9128a246c20b83952c361f347c3897d0c7e10744c24973a54e24ee60297632065155e03585df107e155c3fcc7f9121726e49bf89b68ff30fdca4443b9838a0a7c1dc8919006a09ec3fc843b121606641878039127624f61fa901c927710ec1308f050812521a485c035038a0ee413d829f0ff216fc4858409007212e4486872f0db624ec9bf8c07142e47ac5f5493b98122fb48f58a18923332f40b6490b838a09ec14f83b9006a06bc3fc843b0d06242a486d61b0f951fe64f585a32cc61fe4217901c8ff35d8c93843b9806a071414f827b035e177c41f85570772177c2ab843b0bbe066450687f58bbe24621dcc5a3063f166c5fd917c838b00d488c8077035e0c6c18b946906f636020d7c035078e09ec1468297053a06bc3da81c507720f24a51910f28f6108c2138429063a24ec18f84e10fa21c6c3c0929303ae1c343ad838d06850c7e14f83c90852033414e80bf04f60c7c462853e863f1ed43bf831f0fea1e0448647f58efe0c7c4d243b987920f1c14e8035027a443c0e281af0f6a0a5c146877f063e1fd4035948900d625cc1dc8415063a1fe449e863f1f5924f60358ec50f7a1ec43c0925720511fe64c98fac863f1e5c172c6970de9071617281af0f6a1e941e3829d053e0a5c146827b04b600d43bf82e1063e103c1e494a328aa0aec09e9323221e0334108947b01ea108c21384ad127a1d0c86787d11ce2307c30081d70e1a13040c882f91c0e1bf44338865102a213c0e292670ff206046934c1f8a5e18f24bac571132924f621487b5079204f449e8fb51ef21e043de9441121b25d43e6890d0d160c92563d32f18163ab40be8e5093632fa479e8ac6934b1ed437a8689121a25d6ad591a90f9924363538c0b0f9a3eb43c6890c863f0f2417281af0f6a0f1c14e8297051a00d43bf910f063e1fd627087d10ee239c46688dd1044a5df48e6860d1f5d0c7e14e813d0202443c3da977d08760a7c14b828d04f6096c18f8fb502263de43b880390f761ef4a0c80cb019e4fbc33288a7098a5134a3f85a326be166a18fc43b0f6a5df412d827b0b7e1fd418f493d898250c2486c78b16dd1fd64f585a30b361a2c35386e324e10b960d783c7053a00d43cb82e4863f1304a3a42e58efe1a5c9e541af878e0a7414f8297051a09ec01a877f035e0b941e494a328aa04f481b910f28f60404211842708520c744ba893d136216fc19087f5121a16dc3c0903b135a506c1a389a511a20c7a4d8ce9912364de44d6493d8852096c9ad87350bfe0c8460f89932882459c1c68343127724f4824893a92eb0b9401a83c7053a0f248878423085206bc21394a328f6515414f828d04b61dfc4ba82bb1c82044c741825b265e3bec7ce89b09df7096c48c81129c831304065809b04b6064418e829f052e09ec7ce84b50eaa14bc70393bf15c525d69ad87350bfe45d408942e5878e0a7c01a825b08760b944ba806b107e3fdc31f8e41061e13045e98e8392320c82720c035078e0a5c14f81af08760b944ba806b1fee18fc14e825b2222390477d8e83064214ec052910a9d073bec14b8e829fef3fdc81d8fad12dd390601a83c7053a25d441f82e51c81444601a83c7052e0a7c14e8975107e0b940d785bf0bfe390477d8ff70c7e3a0e1e493231d053fde74c88f112dd3a667ce928c9d071c6c741831901363d7c06783890a5e459c90587149d070e7c1124e419c8244448e64e4180d6283631f8cd892eb0b941e3843b053e00d412d857b12160c3c41f8e4112ea2f4c1908ff727b61e2c4d4c4b72b7616d24bac43b04b600d42bd84c1121720fca3a42e5835e0f1c14b828d1da20cdc7af920501964f9c18c41d3878e0a7414692b8835f0f1c14e829f052e09ec01a81af0792528ca2a813d03a651ec81b81010846109c214831d05ca50c45068e8312164ea49bf89749217096c4d4890b12324e948198f9d26b13a0ea4485bf1d063e744db92dd1371) (q (ReplayFast.packedGroup 6 0x11ac282855d1692150c2b6431f83ae46240f080032a4a0c7c98c8491216e00a422d845d078e0a5c49d8393097e3de43dd879292771dfc3cb8e0a863f0f1c1e4828d053a048445b831f0ee61ec43dd971f0ec31d8436e8793914e033ca0c47619ebe1c5a384c0c101861d020ebc0031f825c7c0eb46cfa6e60c6a0ebc00303ae07841e3828d1cde155e34e8cd0863f11a473741d7863e155c25e81d68af70dfc1d7455780061dfc261839311d61b4486a8e6e83af144c0eb431f800639bcb8f831e893f357c0c98ea6863f000ca9285ff0aaa078418f8029093e117466845058f021f2a24fc69d08d10c7e0f08003063e1a74a9285ff2dc612fc1c9c393071226d21c9c7411402026a18fc01d004e000c3bf9525223a17fa100c93b0ec225ea0f0c0031f825c7c0018e6f08b2549428c87090efe0f2408592b103c2080418f90cf1f02226c3a0431f8f46011c39a938484031e0439785bf0f961574a1d8b4883c31dfc38480031cde4ac43c083c9078e0a7c0f0879d063e127c3a880472a4a10ec39c809b11da0e4c1008bd3104a26a224fc5190e82032c26b9491207216d218fc79d063e1ce40239168863f146439787410d0a030406584d704be329421d8e910af601aa0f0c4590f25075e29f807d098500d62d18f092cc5000e24f852d006a22d424f931703ae000c01a88b50efe14740f0947b23fe19920f0c035116a075c2308557093e4b4c01a8003093e22d40eb877f004e450c367851d28b2032c297874083af127c2968557093e000c01a88b5005244a4282893d28f6075c0f0807f063d24f60139459094f18b42ac861f0cca147c98b41e1806a14142ab849f116a1a740f08773217507860018035116a5c7c34e849f0aae4c5c3978fa7225200a4a3d81d7079216fc08591890efe1ddc2a081e10a5e24f42b584a6927b1e0c3d694290f911f961fb87e48a0b127c01a85051169243619993d0894f2f84253864317b1155e24f80352252359a24fc035116a1dfc24f886f0eae00d48948003078e127c4378557121a1e8c2fc807f116a009c3bf889f063e5162486c0352252000c1e3849f0aae17e403f88b52e3e1dfc34c87fd0986116429c852711d60b343688d81079e0c7a475c6db11af011c18c45578bf201fc45a80270052155ca2c91551c6a130a24fc0352e3e078401a88b50efe127c3abc4a108c24e3224fc49f006a01fc00188b500521dfc3ab84c30a52116486a8d0505761e8c18c85571e991d5e24f803500fe000c45a80290efe179c46b82bb0f460c6495887550eae47da46bc03500060f242f385bf093e3e9c08583c7116a009c01491290d321cd436d86d706120b3411284bb0ee6459ca3d84691182131446b88eb07ee511a475d3f10ad623dc2a28b6a91af2654253866d28b63f0a3f2cb5d16c253c45b447938f32589224fc003006a22d4014849f05765c7c44d807f152e0c622cbc4d708d115863558c2e8aaf1284890449f800600d445a869917b6009c014971f22521dfc24f85592452230426b87c303ae1c440238ee8894f23c45b4449f800600d445a80271e350f3e2ac90230e220ccc3e1914d01a10c7ea1a822b24bd000eb8f800283d7117c24f88a6815b53641ad4003815a14dc00140ad806a06bc8c4800310de07ac05685a3063e0c8e5d28c2f2ca230b218fc3f7170e4dfc5c441eb806a000c7d39129015a1dfc2fc8539063e0a341e4810b023a09f403f869703d60c8c3ce84a708d6508c2b741eb972e27e45ea8fb316c502b605680352252000c7d3886f078e09ec14681eb04fb49fc7c3802717bd07ae0f58ba9177609f423686a90d1628545d38c191f662e3213ed2e117d907ae35586a722fa1d743b2932b0f5a155c2b0846d03d649ac653932a83d71e0c995879316b502b601a800304fa3e04894877f0a720c7c14683c9023a02b495581eb24fd02b601a800304fa44a47d3807f0a720c7c1e4811d02160a3413d8f810d2e02b43bf83230f020f3c253846b0d561aa43b187650ade27b43d58bd917363ecc4fe44a78f3a1dcc7c084c30daa4e3436496c7094d1576216842f168d0f3e21d855d2cc60f3cbb192432111157603f86bb05c237146ad80d5005e49fc25184c31e3a38d48ad8f24879f598c3d68557079e4882191c7770ffa124492a855c863f01fc93694ab062d09f601a85f9000700d400181e180fe539c2fe87b5219e50c49cb80f1190d071618d9083062d000e0018035035f0f1c14e828d1ace1fd434e8e4e80070f1c83f81c5006a01fc14f829d051a09ec21d82e10006598c0d78e4f00fe009c34e88eb2cc601fc1c2936103c2128c261846b08b61aa43f2875d178e1f320f0d36118622ea4355935f265506be3bf85e71c9e05cc01381eb03c22f1c32e81af1cfa35746e3819f01aa00bc71f88f121a5000e01a83c7053a0a34727893d006a01fc1e3829d051a009c34e88eb0efe07141e3828d053e0a7401a807f127a10ec83f831f070a000c13e90b5064509f603f817305c2162c25085550fca09f41fb92de84fb37146ad90ad1e3a00bc13e88d6870b1a7401384d71f0e165c6c387c3284e1c441c2941880071dfc0e283c7051a0a7c14e803500fe24f421d907f063e09ec001893f0946130c235845b0d561f94486493f8f5645f44a585cd25811f967b78f6b28e5000e1708dc51ab60c8ca168d710b16) (ReplayFast.packedGroup 6 0x1954a3d863f10de0a2403e80d1066610842148cd8830b4cbc0c281971c310a2643781131b020ccc21084290ff10806715844b1aad07f670683d51d11074e82d9058806b075c4378003079200bc0fe81211f821e8c09b83c7053e042c14e827b0efe227c0e98323006a051c9af9648806b00d49af936283fb000c7378003079204dc1e3829d053e3f04b8f802f03ae18d43bf85550d3a1ddc3c085df094214b40fe82890b6a18fc10087cc85135afc9ae820a8403598c5fd855d00d617443d641fd876602a4070850483a74a9c74c4119815202fc0f1402f800600bc73781d707920f1c14e971f03a64c5c25196390db60b3431a811883a700bc1e3829d00065c7c73781d70efe074c23086c883a71cf439f82550c6a14b408cc119084607246c04119ac66577c05493ea805f000c0178e6e806b2fb4a1d8c08805f128c34c8003079204dc0e9971f078e46247e08919051a10ec0eb96190c6a1dfc0178039061e1b7436d87730f021cbc39e873f04aa0cdc9e880e104163ba432f8233006a0a2480e83f51e760fdc88040358b7e1f2cb3185a31e121eb2017c3c72e3e1dfc01788eb1ebe1a643fe84c30da200d2017c1d70d0600ba01ac459280d00be0eb961903a6000c1e48fc10b7e1a648c481212e3e0f1c48c829d051a10ec31a866903ca08041668f5f06124f441bb9023006a01ac6c0906d042207f477c8d5f1d4e3724017811886ef1cbc01a8377137253744a2437780d63f52100c27b06321b6c1bf94692662082c0dd81e3118218fc01a8200851310ec5e941fd87724404a0940358876064401a947483af000c3bf81d72a4a0f1c1e48e6f1f820a34a2a869d08ae12dc0fe871b0e22131422f92b129f20a2415d83770f461f44867875b26ca16fc1878467132619b4234c9891bd6267a233ce07064a0be21bbc1d7078e0a3400195251cde3f041e494552e3e1a7422b931703fa1c6c388829d024205ec269828905761dfc25b94f908be0c7414f827b097216d42df853b234a02a470284430416459c1c6830f06ee119c3f983f706862512233d28d0ead0dde70381911f3a47e2144c45f08cd07f600181d71cde5c7c22b9317078e0a7414f828d1f820f24a9281fd051211a415d83772c6652f4054937d280e381422d4377896e197498b869d28aa108c1bb81f702262b1c190807d1ef24df46c644b783a218bc2ac84d70c4911a60018e6f08ae4c5c23481fd0006075c7e09525051239bc22b83c70792108c0fb84a31f020c8436d830917a511a6a5e96330a7d116e34e94070e22110c9574289800639bc34e84571f8254940fe85ff051239bc98b84c12e3e18621bbc65d13263cec4b1896112be25a441589668513128c9d741fd83ae0f240018fc128aa39bca9381fd051252f499b84a10b690a260fe877f03ae000c737971f0d3a15543bb87810972549422b952706ee0f247e09455084610840fb83330512128481d85b527b639cc31f93b8851312842da8f93075e2f4a0fec77f03ae000c737869d0aaa1ddc3c0952508ae4c5ca9383c706ee12e414f83c902163f042df81fd085212dc7ce845a83fb075c3bf80031cde1a7414484b90aaa1f5c1e48423084207f43e28707097611a225cc555291912de3d6845b8ada4c5222bc00303ae39bc34e83c90216549422b87b508b61c6c3e890cf09c25d744618efd0ee61e040fe8429084e1c342df911f08d625d43e6445b8006075c22d8709052e144c8d2445b88ae1ed4397800303ae39bcb8f869d07923f04a2a810b078e0a7414695250efe1cf47d2879709463e043dd87bd264243543bb92b10dba16fc2a08039096e13f40ff845a896f14fc078845b8ad6197422d899505f1116e4c794dd1271115e0eb83c7000612e41e487350e7243b422881c9084e1c3439b91a508521cbc737869d1f820484085829d2a4a1dfc40884b708ae116c6f18574896f1ce4397869d0eaa026c25b96e308d2150419087e50ad657123f2c56b0fc920462df85ff09425b8c2358fd50ae257123abc191289512e600181d707921dfc3eb84b9052e58cc3bf87d710961cf429f44b9884610840fe87030f890a5e87b838b2811075e0018e6f03ae000c14b853b003a009c01493170e361a74388817b09ae5c7c05483372d8e032c8b384b8852f075c98b829688cf4ebc2334297ae3e0a5c3ab84b72862226c43c809a8f2709ec353475789460a5a36bc4bd0c311b5635f86bd1dad186644d8a9701351416060809a88cf1164a9284670db64f6436b83c71f8217fc01c83090da90a5e0eb869d052e1c4439094070052226c19b44b983c62204b68820a852f1a740eb800309724ebc14b807d26f90a5e01481c5052e141225cc45909a612e426180ed81da14fa25cc00303ae12e40148619052e13040e246198006075c25c85048adb2044a0d8c1c8a0b134c26b869d004e00a446a889b0a7e506405f80f1255912e622c952509a61a743bf93d9078e3f0495886db061217fc9c241d7800639bc00181d708ba00a423191f50972334414b93de8973075c01491f500061414231845d0a3a128c34288a706321eec25c8f788a0b075c3bf875688bb117c73741e18ae24a2c2b441d78006075c0f0927322ba0e4e737869d063f18649e841e183ae000c2678e6e83af1cbc00181e103ae0c7c86784e10b7e1dcc3b887990792042c09b8e6f08d2))) (q (ReplayFast.packedGroup 6 0x2b5c56d9519279108fe50c823f0939265650b86e31425263e4a28985123653844d6498b9b764a624b8c7130e2a1a7426c41afae3e06ba49cc02b100603f42db43db9c62012429e41afa31206bc1ed8a230005235e23988ae8ff3003449c47378f5a1d7c3c287f887b7235c1ed4517991a042451383e087b7000c4b883c7051a0a74687873712d20f6c13d800d079215d428b928c92e3000c1e3873712d21e0c1ed81af001a1e9429b88f386421eb2187c28d0e360c3c95f90b71e3e1a743aa8710861f0c3c38d88f3098643acbc48463008e1c424b4c29d051a1dfc3d0833f07ce1a748a748c7861e23cc261896921d51cde1ed83c7053a0a340d7871b000600343bf8309007225c4a928d0f118e0f2426586cd024a096c34e92950eee0f7c0c887370cba264c75947378e3618ac25b88c109ae453439b8664918f0f1c146829d12e2000c1ed800d035e1dfc463833f0d3a1b32463cf5f00720c2414e828d0a6e0f24a92825b1a1e1dfc0928753118e4c4432e89839d6606444c94971878e0c2400182cb07b60a7414681af001a1e943bf89710792262c19f88b701fe260c211498b8a6e17fc190853b1e2a11142258f291d5e596c90d49718efe0f1c14e8003051a25c419f869d0eea0b2c1ed8e6f12f70f243d089cf107e252c2ded1c72de612d42de4971835e0f1c146829d127e00e41ed87a50792117629b85ff21d6130c2ab845d26450f6e1ed88d78a5e06ba269c4510e250f6e7d383da84fb09f401388b487b70f1c001829d035e0f2408e83db11ae22d442084d30e6e11447a680790631134e45b88410e3605ec388833309a6303a46bc3db11ae25c24bac4290f9525c60018fc107b60f2408e83c7053a0a340d7871b02f6480c7cf83e113aa22e21edc3c9023a0f1c3c18003035e0b2c4b883db0ea21dfc4ba8e708b2f3e1c2cb49759f8214dc112921d0c790f6e14e88b7116a00e47e0828d035e1c6c006877f096e1c4495883db084602d44b9c5bf0f5925c61e383c9023a3f0414e828d035e1dfc7af89438e3605ec29b8751128525a6bc48556928739c4463863c91af01fc46b493fa16e124478f855692770b2c46a4907916e0c7c015427da2521dfcaed82c704f9235680096f30c41231e01584d70ea512de45b90f5005506be3bf8003035e250c00181af096e231c1e383c9051a04943d0877f23de32fc2a587a10b7e1dfc8c085d7252a4dbc8a18f6b27ad18460928139127d12de1e3829d051a09ec46384b7000606bc0068d0f0c220f22340c41f221918462ba85178b7e234c94786a70d16164470044b7800606bc46385bf229106be00181af09130b3c3cf877f0d2e5a4c1e395e51c250e1614683c6835f231c2df80030efe0f1c1e4827b051a0a740d78385067e200c45b81650d02477c8e343858f4a262c160cbcf26be051a0efc4b71cdd06be3bf8003001a231c0d783c707920a3414e827b1f8222d434e833f03be523c18e82c10e3e359c1a0d3170a26229a160c2c117ca2f0446a42c19e7a0b0455f89b115ba086456742c1a2fa4eec56986471599077e45a869d078e0a3414e8f8709ae077c38f841d12324c5a0efc1af078e0a7414688c70efe000c7e088b50d3a0cfc34e84d7078e09ec0ef83c9023a18a44608651114e1eec31f85bf1a4a1cbc81183cf066618420efd0b505823d3c28b839526be25f45338bac835f231c001877f035e0e141e3828d053a0cfc34e8e6f06821dfc001800d118e06bc1c283c7051a0a7419f87750b7e24ec35181df116e252c7ca43418efe000c46381af070a0f1c146829d067e1dd413d85bf0682193c410434189120d049af89069297006408081651042471c75c96f292771224b2188c306810e163d28971179e59440a341af80061dfc89483c7051a0f2408e81af04fb22dc19f41af878e09f400188c7035e09ec006894b17ca24ec1c2494ba2fa0e145e08be8870b1d347a5844515aa5034567427d878e0a348948fc1130e09f41c24911851a3e1c4888e1292871e7c16786970eee5f1409892a4927f22dc94a41198c6e046249cc9390f5924f63bb97c5058e343a49dd6510e62556455d49398f0a1e1c20489988fcb1dfc3fd84d107960a343fa87750ee25dfc20e915f0fca5bf2363c68b0d8d246628f88a691ab45f45f448c79022000a461c7312ab12046006928c8ff315ac4fd8bd717325f845ee47f389a20a343fa91290efe227c7c381572dfa10743f2d7a1118d046623e81188eaf01340174477827247bc38f84768da31cd4364c6972a8d091e11f8247141d186630c884a8d075afc8c582350845197e32f819502fe346232fcd330306383230cc52d0fad177e2108d2f0881168e1ca96488aeb11cc8f7456d979e5922282c0f3228a553c1d744fd93662f9c60b971d142513d6a5c891a897317d4867418d831a342c0c98de0831b06340c48d3288cf1dfc845446189ea52ea0bbc177031205f46e941779bc205dc706445f8bbe493222dc1d50c41115e09c8286877303c485743b3ad9a0eba14bd2b100550a26911831a83af5a249cb4119a54a161a01ad1431f16563a017c1191101000e0eb8537006a1dfc0018e6f03ae21bc01782890f464ac41e383c92c720a74b8f852d052e108c21081c906ef0ccc6c04297ac660a5c054845a851300d400181d7005e0f247e094552c7239bc2ef84a10b6a) (q (ReplayFast.packedGroup 6 0x5843f284d10fea1dc43f94161823206bc00183cb053e0a7413d829709ba1dd43b888b702c2428226ec003079600d438f971f14020c7c70981570a2d046608c803482c3058445044b78a5e00d224ecbf51202304220ccbd117b25d245f043cfa94215ba14bc4fd06460c3c4d4917d142e2fac60d81472e3902de14b80b686475924a0a430f89fa26543718beb1836051cb8e89b6816b423c01ac77f016a39bc01a80030f36077e95888cf0d3a51ac3dd88a70a261c4201ac0b5078e0a741468e6f0efe000c4d180b5006a54941e3829f035e5c7c1e4810b04f63f040ef83230e363f842ff83210cba2f1c1878f13288e2f445ec844528190c8e0a78ac32c92051c1ca8343063a10849af842910b5053ea238beb17ce4d7c5f640c7a00240641054035816a1dfc01a8a03000500d605a81af0efe031c0a780032e3e46247e083c9078e042c099812104f60a3445b8e6f006a233c2ab83210bfe5e2426b865d178e511c7978beb17ce2f845e8917d0d7a4d3201ac27b02160c8c3cd946b256200d43dd8760829f031c05a81af0efe18d437b800323120f241e3810b04f6585419140c7aa4a02d60a78003078e0a743bf828d018e0cfc3d080b50792042cb8f827b035e25a444f869d0612076476d96d9084e10a418e870b0e1e21cc3de916728d6409c9e9860c847f108421a8d80818f053c05a8003243a0f1c14e828d079208fc38d80c7023a12dc29d8450818f000c11f88cf0efe053c05a80c7078e0a7c24e81af2e3e0f24085829d04f620fc88785ff0642096c4c7842708465bdc1238113063a10a420c80390f9613740c286bf1d1508fe001814f078e0a7414680b51f0e1dfc11f83cf0f36529c44f869d03b23b6c21b946b0f7a4fba1e7c23f093a02d40a783c902160f1c14e829f051a09ecb8f81af0c1222d408e83cf063a16821e7c4d70d3a1084a1c8716847f12740a783c7053a0a3405a8f8704f65c7c1e481af0c5221bc11f88b5023a1a7426b88c10c4a194434088a708421eec38183330ca60f3a11fd10f084e108c18e8429047d127605a862b029e0f1c14e828d07920494460947b093a54ba306ca19178a262c5724609835e0f1c14f971f0792042c190898f262a091c33a449d878e0a741468286816b02d43da814f000602d41e3828d07920a743bf833f116e05948e384370d3a1b343f087050666360431e87c5044a1f5a05ac0b500061e6cad683c7016a0f24146829d2e3e1274001886f0cba1e6c467907f053e09ec41f88d704b60f9401c830908524e544c18c0b05f24e644c0935f274912760928d0f116e529c00140b5829e0f243f08333016a127431e8003115e06bc05a849d0c7a053c1e487e1063a0f1cb8f829d04f6443c21184290a6e08fe8138f3d047d02d60d7814f2e3e0f1c14f83c90fc20c74085829d04f61274001860d178e1684b7b871b0f921f343978429084606ec9e7910f2dfa02d438885bf098a511c3048bd88c1b06bc001814f078e0a7c24e971f07921f84199831d02160a7413d877f0dee106426e860d115f17e405a84371b011836887823f2aaa108a2d0c419287a13749af89f8893b06bc0a7971f078e0f243f0831d051a042c14e827b0efe3e9c09282871a1e22dc4c787770f022f1c12387cd093a11141a140b5878e108c9e780b500720f8220cc9b5177e284c1a38ade829f000c457845d029e154c1e48943083218ac41f88171d7225ea20cc003115e11740a783c912861dfc2a987a10fce4acc8c4893d257e235c16588d5238e457c2d089d5083216b4261445d80061e6ca358fbb2b5a1ef42f8883f139e0f241f383e5020224ea0a7c1af2e3e053c8c488af0c5218ac1e4810b13f20f1c13d89b508d60c8c14e828d0efe183444f811d11ae00e422e460d835e5c7c0a79189115e18a431583c9021627e41e3827b136a11acb7b8323053a0a343de877119a2374430a84d70c1a480c93f9029118e096c2ff83210e5e25d45e9414f8792042c0d788af00065c7c3bf9189127a267c1e3827b051a0a7419186f71f0e244487e8cbd1d8a13540a783e4933f5c7c8c488af079224f40d7810b0efe1dcc87e84d709aa4afc1e3827b051a0a7448883230dee261c76285ff04b60c84463814f17a524f62a6946f253922be49e88af1287000caed889d1fa60b2c80c48af800624f43d083c9115e205c46b82cb078e0a7409e810112f5235e90a8002915f000c49e87a10efe152c2ec83c9024a04e446b85d7078e22bc146936f1ed6208246bc3c9024a235a49fc48315c124f6001893d127e233c7dd886f0f3617f441f83e707ca0b2c7eb9577087d24fe1e4810b127a000cb8f9189035e1dfc1e3827b051a0a74191893f00fe047445c9203128524fe0d780032e3e462449e83c902160f1c13d8323053a0a3449f9323107e117401c899e86470c8c4da84dd26be27b24cfc71b07ce0f843b88f9f2652334249ec1af00065c7c3bf83c9026204e409288b7127a1e6c3c097c102160f1c1468287178e197412d898f048e36a424e87cd133e10b40498b9294030b1c165941893f71a7c8f749f998062f9c4808c2293db4ecc5e249b58d521d8c345856f17d526c62cb802a935b301c5f585c1184d13f660189b309fa17145f3423f847e26e24d4c9b927f626da18acdd50629269619680ac933f091c5028a0f141217249e4449d95a2) (ReplayFast.packedGroup 6 0x1f8c15b80ab001a4a342df83ff00fe1fa4554846b213a2c8c4f38aff24ca340c596863f24552aa629b807f0c62160427585390ee61dd42a78d83058e250c188914507c51fa63f485d695471df42a694cb11650ade05582b715131e7c34b82cf2f890ade006928d0b7e18c43c191d10d16427423585810a6e1dcc3ba90692f8a1cc415b47e3815600343d2928d0b7e0ffc2038a890fc62836006928d11ae22a49838439141a4742544d531145a22bca008d0302be4c1c31f974d14751f8e0068a210fc6576c7e9838720323a3a3f1c3ff0a6e086458b8b192ca22be210cd30704322c8a2d0c00d07fe101c4ee89bd08da4c1c21c82190d561f8c3448e5f13bd08c62d0924a83bb14f471891b7230a4c2407280190462077486190790ca213545444a73812649da367c42d21b102ae05583c72a69070618e939281571e9400181c10cee02ac37786e50f56054464787a500060fdc4ed939d0c8a1b4452e40ab87fe000c3d281c10cee370447393f32a2e0fdc4ed824500fe17cc05581510cea171c52e854b2d32318436783a7a9fe2e52055c07f000649b41d3839f074602ac55080931b5626848578c15036929c65898cf71651070629b87a50006545c0e0815129fe323c318807f2bd60b2461c854b0a9e360c96741c180061e940a886ef1b824fcc94685c3038229761ff8a5c83831bbc3d280032a2e4c1c647926d03821b22533c72f0e9129761fb8aea94b32ba49a48aec94af1c6c9294a558d164f848be4a278e36032c1c184d28d9f01fc25486791cd63cb4367930e82231fa408891c694430b3caf54a1f850a25f250ac39126691b169dd858d0d8928363448e5e94071df44749181192611ac62c965c90bf1a7c42f4889803622224fdc0032db5243634e890c90ff1a749e848518a9e21fa30bc61710a123be2f988ee8223152c08847e98fd235ba4d7c6352575234634789ae919317148f545758aea43ba462c8d1119223124eaca2f288903960728ee093532aa455188e715490f6e1978e31009a0f6c00c80c5282e46da4d1c0f920f213624cfd47b0cc92656390832f230e34bc85e9324931f2cdc4738b1893172c2c2368b1682a71df42a587a102be054a4c1d5432f6e0b3ca83831701d615ea436c3ff2a3d13b671a84ec85a30b444364109839a046c0ab8f5702112606397974a92f753042e393a092d3152c2ee8f7092870b1c802493d858e217a49dc6910e3a1c5c5f18d629223129490d48d787fe446a463c7870f0a2eca45ac40710e922bea0085c3298122863ba92c51d3d227e0a181b890b7152c2ee87a102be562a423c48708ea3922411c3351c711fee2f98f708feb13148d644f3865e13ca026ce31009a14f23f9c1b9036a1f96114817085a348cc16890348ec31f1410782530fad1d5e538884711fa29ca387c15b1ffd1c1623687048e1717247e54705898a5172369c7351da23414bc885bb0db51a06090877f052219fc65f90d722b9194e203892e8c5302749f4461989122204025802e8c230cb427945bd800616f2306c2a90231182636990988b973e1c28445bdadb60f1a2d1c6f1126916864fd92948aeb000c3bf88228aaf1bc450c451784fa24d454085c9152513f6001949a89bb0474096802a89835e248298714896f2e8c5cd85c117411226403953c81f718bc0e780fa88ef29a43788bc488d329d45f386f117d9118639392d088bb287c0d58a2088af152cbaf439387e62e3a1c2ca6117561bc45d24341a30215d4474433f85021a9a184c30914b90c8e00182db078d0c7e966845700520be2080c101177106be0d78b68861f1dd438841af835e2dca184ca5714b2086452a42f9878e0a44366429f9e821eb214ec71d17dd046614a8118852f101caf0428d94d24264514897d139909f613e85d30b8e24a213eca790b9624b20efc5391ff106be2e08b84829f21d45498a810b8229d208cced31ff504062e08bb481db343cb91401f898614340764003803e122400140b797c211b45dc40b591021d5cab0403587161b6200fc01f006a1e647da801f0bca00d600f877f00061e6c01a81df1cdd00d600f8003119e0f1c14e80350e3e053c05b801f000602d43cd803511ae20fc16583e5086e386a05bc003016e0f2205ac035016a5c7c1c940b7803e1e6cb8f80350efe049409c81312d6e0b1ca358fb50afa02da05ac01f231200d438f80032e3e233c3cd8119016a1174ad68fbb0cba096c1e3883f0982235c1f282cb1ebe0c24214843f019a260c3a08c0b0e2a0be426284690f9a1e2c9d240b58006541400fc77f00060f1c146829d02020cfc05a801f116d02d605a8003078e0a74146877f02020cfc1e4880304f6042c8c4971f006a06bc23b88b704fa443c0b28eb908465dfc21484370a4a14cc61884612489040625b80350efe186405a81af23125c7c1e3829d051a09ec1e480350e3e11dc080814f916a359c34e83408203042c09e910f0202109c211977f063a10a4813814f0b460d0a0b0c32f0fc104662968034816b02d4b8f8393006902d625b80032e3e00d438f80b504fa1e841e4861111ae0b2c5008775078e0a7440b87a1027a252c07e85bc816b00d4b8f81af0232058405a8297023a04b445b831f24fd0a5e08587fb06460c3c80f93bb0e62556481e4161806a5c7c0928139070a241a08cc0032e3e00d41e5828d0232)))) (q (q (ReplayFast.packedGroup 6 0x4d402a4911804a0b1cb5b48f9928239b2446c07f2a1217cc92c848508e61dd42a88e2d1daa0b1c13c83111d0e484c44648f79a1e30e246fc63708fa17cc7f7858110a2047c3ba91e11daa250a462c3ff2a390c9602b827b001a1aac235800d0b0a042c0b086a70eca1a2c19283c51a062bfa460c8bb234613ac3b987750aa2153c09a90252f8922ee03f8598914b00640e7811b2a7922362f9812b20dd206631d88189103208c2ef4875839a109a439c9190e2120662e886cb0ba51f9e317950f118111c626784710d3a55d23f1d4cf0d4d1ea634b90bd2a8d1b2e0e6811b041107ae25181ea8ba74c5c8f683350055174609392fe880321d4200922e8b874b2c2e885d3162516c639089a311020d4438b87130a325ae214fc02927fd09d63658e48837b06f413a86ef053e000c2978f3e853f09d437781bd0f4a14bc0a8427587ee16c435087a904d2000cb338783037a09d42e18c7b053d170e3d287e3251909d63d287a9000606f4b338275052e4a342e180df0f061f9c79f840717ee1cbc39886c9149d1f9e0de89030f5109d62f7813104e91ea60de87a50f5219dc3f3928d0b8e445452e47e78f4a1ea433b949d27e51ea629681bc8107020c93545b1837a1a843d485b107761f9a2d8d5352cce0f1c1e484fd025a142c2d882ae8fcf1e0c3d2800327e61f9c98e86768fcf000c3d293f30f0606f48ea81ab14b91ea60de84d10fce1ea461047e78f0606f43d287e700060a5c3d685c301be47542a98819236a10723f3c783037a1e949f9931d0cee475497a8a5c8fc7101c80847a98b7e4a32361cf210d863b723b4c6370be648221ddc8f90bd60eea379c28506851496268862d0aa621cc20e82330e3e1d447cc85248da70cbc2ef46cb866a108227cc54109f1194e31684d1114a1dbc3b6861f22de192411987390a49168658c85c31649142e26880f9230a1dd446243bb89a2153488a8d0d2efe08cca9742b78e5e0c748f641bd8d4206f4001836b037a0adc37783ba88af0cbc442873f0bbd0eee00187a50de6599c79f86d10da6037c6cc88f7052d0e9e27e8ed0856f0adc0de805704f6000c3c196670f5a1aac7a0846b08da115c14b42b7856e06f4001836b87ee55fa15bc1bd00060adc37785371e7d0ade0de800300ae09ecb3397610d5616fc235846d052e18c4098858884d30f2427e87e0837b5dec1ff87a504d21bbc37287ab02a2323c29b86d1037909a61fb953526d6015c13d87a52ec209a433b92310b8e297403f854b2d32318445b82b702a21d1c3979547074d0ade368917d191d09a602b827b0f4a14dc0a88269191e54d41fb936b00fe1aac235846d2c5a296452e88df281909a63d294ff02a106f633b91ab14b902ae03f81d680af4d0402b80ab037a000c53141bda682015c58480ab837a000c05580572682102420383cb0ca629ec085977504af46cc53741bd8156015c9a08257037a0ffc0068b2125ce2cca12bd34100ae06f41ff840714724c040068a210a6e449459e82318e622d449bf421f898a0c7438b40ab878e02aa10cc4090ca504462a58cb10d3a08c2055c3ff00ae4d0405581bd080e4c040888a38837b4d0402b8af08157015c9a08af107fe00340558b15251902ae1ff934100ae101c51c89e515e202ac8828b2b2e2e3a3c085823d03ea3f140498afd03ba2aaa0a5c2c72bb504466b7854b2e2e3184250811f1ec502e639083db0bba152c31588e923021f9c810811f134a38d2055d34100ae4c02046c08d2a61015e1e3805681231024203892480af015c3d28141145e02ac04880b914420ffc5838b051616171ca1640b98156015c3d2814102be1e84048811100ae02ac3d28141145e5c5c0858091001a0ffc5818b070b9a4bea048c0570f4a050451780ab001a288429b808987fe2c2c586873116a23f52041c3bf0d4d015e1e3808300ae02ac00683ff017202440a580890b8e53044ef8a21048a2c8c84e846b19ee548433840898f520ffc00683cd0f4a4e844f18a21166a2c7c45d855f0d1642748be846b19ee29c41b192650a8e18143038769037a09a41dd80888297052c47385c71621052e6008b128173101c1ff808300ae02ac04880b9011a491a05cc0570156020c0af87a10222020c0558057113a1b2cb8b810b047a02441ff800d1eaa4c1ca7f89dd131e07d49368093074626a2048c811015502367d1815281070f1c02b80ab001a4a342df808308120ffc436951d13ea1e845018f7f12a1020e3d28a0d2a61016e204909e80af0f1c02b80ab0fc607743d280832a620ffc2038a1b137a024c02d879f0d2e3e8c0a594c1146a50342148445111a108202dc0ab0fc60774203808307fe286c3d29531001a4a342df80570c6228ec84e846b0b0213ac29b854f1b065f041d5833500b5020e055800d251a16fc02b87e3056e2aa4235848508e61a94344893d05cd015e05587e3001a1e9494680572a6222bc7e984291f863a3c31f8257122202e202bc0ab001a4d043f181dd0b4210241ff8a0d1442015c10c8537154a2c5c4618b1880af01fc170858b02be2274b8b8fd3047a042c7cb92bf085211340fa81ef1faa3f0c1b5808301220234049821f0a1633d402b8aa508da346a3f1c40707fe1f8c055800d0f4a4a342df8ab12a6228b44de8d030c7e41aca609265146a460425e922a956302ac3f182b71442) (q (ReplayFast.packedGroup 6 0xc7e088b514c500be7d3802f0a6e00bc350805504a2015c0068597033a042c02b827b01121a9c3b2868b078a2ab44f392391681094631882530256281c2cc419d80ae09ec84284ea805f3e9c3be80550d4200bc2f9819d055a01fc128853b092a0b0402782b3005209b487583190afe1d62160c1b9036a056c16044958be604ac31c950924b212244eb91c90d5a11cc7ad88230e36134a128c79f154612520cec055001a1e940ce93a125ce5302017c25100aa1a84551859700ae04ac31c950924b212147d585511a1e00bc169885e8b2f0ab420ac07f1cb235f454b4279862e0c6c16583af1ee65f7a128c7a500aa0034128827b033a4e84a60887b0b8e4a5a128c5f300aa00343d282511d8206744bd42518be6015435082ad00fe09e40da81b911d232f40ad82c10c72542412891c90c325db42398275058e0c268a28318858303c412e4279801a015435082ad00fe17cc02782b300524214875419d80ae04ac31c950924b2318cab08473090a1dd42a88d0f005e0b1c411827880ab1b34160853700aa0f1c0ce827b000628b4203923f26be2a12160c6cd0a6e01540ce88ef0d9a0f1c148827b07921dfc00682c10f3e013c39086972cba00ac33e830885831e0c3d687a505810676366852d03390c263cf8f2d0ff9067602a83c9023a0f1c02788b71b261b343bf85f910ee14dc3908055079204741e3804f116e1b3414883091e3e0672184c527114d0676006805507920f1c148879311de047402788b70e42000c6098d9303d61b342fc8fc104f61a842618597033a45847f3826907c2436c214831d0d421a9c3b28415080e0c22477c6cd063e0152457c2910792013c14348778f3e1ff2366c055078e0a441e486cd2a4a04848bb805510ee00343d2877f078e0f2402788b72ad60c8494646cd90ee01540018783078e0a441e4804f0efe003436688af26b628d2457c7a511e51b3643b805500060f1c148827b0792013c00686cd1a1e1a746588a0290ef015400183c9026200341e38291145e1e4e08e804f0efe2ec44fd46e9a22a015a2a4c77d01661622125c4a50a224fda10bc5f30c6e11f490690eb04da085a02ac7a5049654c402a9173049647442a4853729fe41a22a4c0550f4a092ca988549059e579472f88d902ca3cb476a86e88a93092c436854911521cb62e688108a93092c8e880550f4a54c488a89410a9117ae163902a8a93015488a868b001a1e4a02ac24b00aa235c4084055849601543d28a892a610156125800d00aa235c94640558496474439685490bd61e9412580552a611cb62a4868b15491526125836d918a2042125c24b06da47c41b68a5f04950db643b852d06d90f66457928c86db21dc2fc872d2982092c00686a125ea50043188aa30a720a7c02b82532a1204ac2cc81b3090a33b407688ef07b258da14fd1c30f3e0a7c8e4836d0a920b4c1f383e32de20e2cbb9487794e21cb612582d18f3e0b3cb8695e51daa2882125c24b0a6e1cb443d868b049621dcb6d800d0f4a2aa47d482d1280210e44ea4aa98a5a015a396c24b10ee47f43964aa5801a14b43c9c79300ad21de55294c110ee092c00692f52802542425e8598954b092c43b82530bf201fc0db815b131f36041cdc2cb07360c6243dc3ff080e28ea43bc72d049614b42fc94c1001a1a8402b92f522c60a7ca00863123924714136887708d6015c13d86aa90ef468c275931f21d5085e43b82170b111cb6396852d04951cb602b82990516092c4c583258c6223da125c00d064a21ec7d4824b11ce14bc43d800d064a3ea412588e72db60b4639682d12bb5092e192887b131e1264b8b824b1139263e192887b131e057c75c85211c8a22724c7c32510f63ea44c7487b864a2a94554852f154a0c9455491150e5a3a3cb6d8f75134221ec168836125d208ac6d14aa9adb6015a552caab064a2a9455f8325154a2aac0af85e70a423a3cb8b89a91d722aa255fc5211d1e2aee558926c95530b1c7cb87a105322aa2558cdef1fa52aae1928aa5001a015c13d828b05325d840af87a10b7e3a3cb8b8eb91f2e2aa66cf8938954b445402b828b1eca18ac42dd06b1ade146c2ee885b266e08b497480392eed0c961928a718f4a18469d094c10b8e20422d8c7210c7204aca848c6324b2121423987750aa2343c2d8861094c7015c13d9760918f250c4084325864a231c00689a4864b0c94446d59b11190c9646f805705320a2c68788b30be60c9252cc72121ae02624ffc9ff01a128e686b8d04946b1e841e3829107924c8c41f83dd06833f641f340878bb20d042a583c7009e1dfc366882109423dac043427d880e09f2517c783116a1eb2516c3c705220a8c95c478989521e7c2ec854b14ca0d043c44a03880e09f4bb049e5885239824f1d7cf0e2e1cf4b5c49df8f3e4d0c1f186e102b6410a473c7a513aa4e84473940093bb0cbc2859424931f000c4c791fd20d253fc8e8498f800600343d2898f058b5c5c44e8127049707dc125825102be3ae43d092f901a227fc21f82c48b431684a7f923c9353000c747807f12e64ba46f783108b430ffc2d049a592861eb24c5c00300ae09ec00686a70d561a2c1ff898a931f22a40a088e710d925ce3d080032e2e5c3491d494387fe48ba4a0c88d000600348e8878512e6015602a88f912330b1c1458fec80ab027c14c8077090a) (ReplayFast.packedGroup 6 0x418c125c89d04963df220acb3926d22c6a173c41515960b9a20acb4527f22fb20cec02f000656bc0238415033a27b499580b70dc612540a59717113a195408589a10dc22ac413d926c892b03cc371868b0d4e125414283c307372b24184c90115a106760238415005e000cad7807f033a052cb8b889d0caa042c4d08ab1260626d20cec19d135a221c831419d8b860674b1086e305cf2fac9fc8b4281e70b1c23680f2858f46ac5da419d83c22f84079d1ab17a102be384857a808f011c29b80ae81b3056c8b540af808e02bc03f80d9025e1ba419240d98bde18c4b9185890aa2153c2428ed5033a0b9a057c04701b204bc03f8325058e0c6402380d9025e0c941638029061203cc8a283af015e199a184c02f008e165c06c85fb02161b620a4cd331b4a3a2475081491d5103662f786310b125c8c03f8539090a03b416383091cc1011e06c8003005e011c2ca810b025e047c2f988df00fe3eec38786c5074614ec93685eb0736029c13d88b3044a056c0db823d20a22f1c33890728d8b011c36285948e1f052c6b784a100551ba61458ff28d8b17cc03f87211eda1b1423981eb09851b3691680ac8d8b047c6c18ed52011165606c86cc833b0b1c74386c4808f011c2f9807f1fde11f488a8851033a43aa231d0931c21117620e864901765dfc2ca82332025011ea80802f01b2117400186a10d9a042c0ce86d9023e04bc02382b304de00a47b38752808f01fc001811f025e17cc93695f71b06471423987c30986011c2dd84630e21117601780d900061a84366810b033a1b64097845d056609bc0148f6710b609c4b7b925b01611176001845d24da0b2c54b46e1a2fa1f8c5a146d980fe000c4598cf7058e11ac18b827b0d521d9434583c51685067608f812f03391b3603f85f30581170e2e1909d15c5152659c836d964e4e3c58040d9911a036213ccb27281a2cc206cd59b2a0200bc0958fa906da09e413d8c63178e56c406c8bfd182250343038429085a06ec2118ba281b3000c92c8551005e54046318fa9178e197409586390a925a7c24481bb0c0e2cc45fa90490852111406c831d0de5152692c85510ee604ac31c85f300fe15240dc8e611a6e0c621b6cfa918c60db213cd501005e318c92c87750a8204ac7d486390efa000c5e386cd127a343c039831b04f20e343a7871b0e221c4c262831d0c0a1bcc59846cda4b21b1468784852a111b1616392c91cc21c3c64646ad82ae41322e1d4db0fb50db656b8adb15a25034214842d157a4f1c82b4091850a568203dd0a30fc5016e14287e280ab196c2a989fe805f00bc03d80030122016c02a86a106da04446b445758efe152c678924b024a22fa1b6c0030812101c006892906da4bd4493436d8006015400686a10c6220442df83c704f6167c8e490a92d6e1dcc8428580812300bc03d800300aa1a84a9283c7079209ec91b859f009e19fc99390a904e21e0c0068409080e249c1b687a107c610a43e586ab0e5e11b48f6809086db0034b5b879f22fa24c202dc02f00f60db42e1800300b61e0c02a800d0812101c2ba891d138a0f24085911503ea024c04845c3805e01ec3c18003001a54942bac409080e249c98e892c86db00bc03d8003001a09f4946407b805e1a8402a807b06da15d42e1800d0a5a22a43d28057028209ec23686aa8b8733c4925813b004a0acc3744575805e204446b802f00f60db440885bf0c622aa43d2953100aa0034350827b23920acc8be89110f3e4742255d34301fa5ada1b6c02f00f60db43d29531141a14b40a0436d80aa0ffc0178409126e01ec3d29531001a0db43d08cf12496175c091846b213a47447b188b7059e14dc25586e120d21cbcaac436d805e01ec3d29531001a20442df88c108e611ac2428e2d12221e7c84e91d080f700bc1b6805500f61e8400683ff13ea170c1ff8409126e1e9470b86a10efa152c88a80570282024c0fa85750216121490b436d805e00341ff85c300f618e41b645c38b864a321b6d34b2bd211cc24281231ec501ee1b6802f805e0154350807b0d47576c30cc003106501ee03d852d0c321e949d086a100aa00bc2e386190e5a500230cc02f240e18643508055005e171c03d800d113a26844d482cf0a5e0ffc9468f5529fe444a32ac15f0f425c5c2f3811b024e00ac40184a10b7101ee3508055005e171c0af87a1001a1ab415688e700ae178c88282530caa5ddc0d98ef501c2010c08d853723e23ae403d874101a222dc38886a31eb64aba356c0550d4200bc2e3815f001a186402b827b2ec216fc1b7901512e51866162802e8b8f44547d48fa70f421fa402b89c710b50c463978098805f0c442e3802f0a5a186233ed2871af202ea30cc783000622d400687ac8b8f0c4496d802e892b1cc43629559154d0c46188802f001a14b44a1928c862300bc297802f001a1e9418894c10f0e1eb42e3852d27410c4602a802f0be601fc9068fd1058e1dd47308c8d02b614c48a2831104de47b41c58e1a88bb0c4c18b8d7500f245141f04089a17a47b2017c055001a00bc04484951f8214dc001878314c6101c22e8f4b030d125602a802f011200341ec84951316168629b859780fe396429c8d7d075d1256006802f07b2022402a82530bf201fc0dc8801024e067429b928d07fe16820cec07f0f3e0b3c7968e59008e1b62044c00d118e))) (q (q (ReplayFast.packedGroup 6 0x3b447af8db48b87190c5e4407b80f61aaa048c79b0bee024216cc2d90792450416144ef89de24141fe89bc86830d040cf8fb486830d041f24091ab5e024228ac46d020102463cd80470b8602441e483c7052254143da82c303c71e6c3d887bd0f7613841e3829105460f243bc86970a2a1ddc37a965d1f8e4d9c34084650a7e03e405f81e30c51170ea82879b008e1b1439685c31f6a1ed42df91ab0f252086a1981892875173e378878b0e6229522e1d5050e5a011c51886c5123e173c3da85c28e5b0fec02386c50f3620847da87b50b7e1cb49a886d890430ff44934817880a255a3edc72d14651e4e202894e8e5b0ff4494470f8f161e3453e46e192620ff451d4091ab5e1e6c02386a10122541427086e10f6a1ba46b442d98dd2125c1e5859f02d75adc7ec82d907ca032c0b546e9878e0f24099812121525ada370c0470d8a1a84156879b075637947da87b50b7e1b8436c83fd0b851b8637086f107223af2370c40507f624da36cd1ab12511b16362840507f6254a362c92d07fa28da277c40507f62422048c27b008e1a841e3809109de0ff4202827b078e1e6c0238fb50f6a16fc2e1d1ab1465125e40b82c385865aa49d196b685870f941f182c3092d1656492846d124d0246048891d050624da2c4c3a30e4e41448c291b7065e027421b858909a50e868c291b7086a16244ca83a11121162634e81cd116e3b5404f853c8ae306fc5984525837e412a245c72110ae09ec1b0808b03e910464ad89e911922c9a173c1f906b9090656d894504822762087c639026a26ec74f407d8cba2f1c79c404780fa1ed403e886f00fa233c0238003021e3eec2df848b05ce221c20883fd23562c92173c2e707fa46ac591448b8916221c4d591ab1335122e17391ab133110461fe8b3685cf53ac59a410f8f361de41678697226d01f603e810f0a6e00bc001804720ce45cc245410f80fa14dc08742778e5e4922087c02f0006011c2ca802f0006011c329878d153501f6017804705ce09dc03e84110006158c73b85950006020c345810f08da1b62087c00301061aa413d897705320a144ad93052aca15c404b863f021e469ca68448b89161622208c047064200bc0018653005e000c02391ab1ced01f6017804705ce000c4a485c30a5e01f2165c5450c861e2ca0d953f082249aa03ec02f0006011c1738277010625242e185630a4a1e2c3458e77028211b4354827b0d8a01f4a688545012e22f4982407d8cb618bc32c8f4d06360c4c03e82cb12fd1b1613d800301060504236810f17e215c414c82852609170e2b1878b20ce1cc492445258006149213bc02f0006011c17382770ac61e2c2e18e77252a1e840238003005e1a7c34e86c529a2506c21491c707c6059c16582248d8b17642a587a10c5623a481086e1127210a4add4277808e000c13b85c3005e0b9c2b18e770ca61b1436cc52f02811b16322878b008e000c01787cd085246143628e17233a108cacb94d08d8b1c2c4ad8945088a287a13bc04700061b1488a85d90b8600bc17385630f161e8473b871b0db25344321941b0f9210a439786e122ce0e8c1cf8529044a09dc0b38ef48dc317642a5950b204211cc8e381651ec51b662ec854b0efa18ac8c088e9204211ccb678f630d3e252a362c047000600bc292c5251ced194e59383fd1339170e0178003008e0b9c2cac48b20ce16261188563936e0ff45a145258a9225241fe938f1339122e83382c70dc60ff44db430990a238b424581350b110b9e8b98047000600bca2f84291c2a0ff4a3c4299928a0ff45574083ac3e2642023c083008e000c03f85f90532481c06c8537131e17ec2fc802f0a4a0b9c16396f7061211b42968bbc86134fe4184810b0ac60f0408a81b924d6094c50b42e78a5a149417385c308da27b44618ac08a4b2fac5f68b1b0d8a2b22184c56f0ece150cae542e7a6560672163cb450dc62d0a14cc2d10b41067684e8b4302031aac1e192d68107011c001808302be052cb8b889d0bce19544d08ab124da0dbc84691231041020e04188cf008e00bc08083a305a249b413d819d05320b1c8938c26853314941d1926d04f6078489389ac833b2f445f0878d0c8a1f3421491852d29040604188cf008e000c0178299033a2ce45fe8adb0a860a143c68a23184e1a2ca4b82e7100a14bc08042c78a5e02da0cec02f008e020c00188cf05321654163819d082a46ac59342c7919e11b4297802f058d0676001819d0d160c2435445959446020a292c46d0a5e0b1e08082c6853300bc5e88b1b17c22b24322878d050a1f342149695088a475c1a1424ba60e2c3a079c5250ca5020ead780f3008e020c0a5889d0caa2684558824b0296195400197171f2e179c44e87a124da0a6489189388497000c0a586550bce057c3508d3b157d020e023824b000600bc2ca86d90dc22ce46138bfd0dc6150c3c8868b01051b862ca8887005e199a36cc02f17c22f44a418bea8d8b0a149af4309850a0f0c1844667980e165e4d691aa8b2b00bc6148c09092b418c8d542e78a865264a1d424b81e601fc1688e5928d235f470d419dac6226b40f040f3808e56bc0ce82d1005e0b9c99589ed049600bc05b849508da04040794495805e520c5e842e7ab5e011c0ce82d10006125412582e68af726847be42e7910e00bc4d682e6892b00bcad7800305ce) (ReplayFast.packedGroup 6 0x8a076c79f0955031e5d184b723562e8202ec25b00b903164fe8419173502e635387630d162fac4d6856a81474f6c2b58bea8133549419085ff05b21dc403e808f8e42135c43987e680f71c842848c1280eb5adc3cf89b7184e285c3858c0680ab5f040dc402380461bd40488047005e1a8402a8a3f00f614dc8d08b450b9e2d0c047852d00ea093435586a504f61d940f9831d065e4e4c58040758bf216640959509191601d4259919b01d9023e51f853724f61a848d082ad10662aba03dc0230a6e0244017805513d2011c51f80230dea1a848d08b4524f6173c5a191f1164e01ec0478b3115462c6c2a187490e5e1c8434b88850132192458084c513aa0934216844d09ca07b4402408f8a8e50349328647085257f4580407b805e024402a8047147e2d1493d86a1234227a4557828112fa2c3caac872f11c9015601186f50122011c01786a100f6094c31a85f90a6e500c05197af0de247c42ea878d011e02e4296966513aa150c402805502160f04a4b87df0366056c39090bd110a0402047c78d0a6e500c37888b1115a094c0f2866902e61a84156962f107a0eac3048e85088e14b44ea87cd0de61f2c326864b06e20d24047881c81470244023802f004601ec37a80a3018a02e6acd85b081470244023802f004614dc350872c811b566c128407b804614dc03d86f5004600bc0238091283a1a84bd791f10baa028cb3281150a86201404640a3808e024437a802300f61a84bd791f10baa1e3401785f9017218c42968aa3292a14e4323829f03ba028a03dc023005e011c048807b018b599428a808c80f702e401186310dea17e402380910a5a1fa42ea807b0fc657b4355407b812200bc023941d00461bd413d828303ba29846c5842d24ca06ec03d94948173008c29b802f008e024441e962f283a008c304897d011b14b44ea405585060f0c53a880514d1008e0238091005e1bd40118055147e0bf418186e71686297c2a486a12342114c5578f830685015601186f50122011c3508055011a0fec0488047005e057c8e384292bb61c6c3688a9d2d5a48cc907869f2d650156023809101724e842ea80c7008e02449d080b900461bd401786a1018a1e840af8fa9011a0fec53a8a61085a054c39390fb063a297cb6d8fd3153a0d6c7eb82cb073a0154a4a41538122011c0178a61076e58bc38d85f70202215c54e878b292d02e637a80b902a61e840af91c708aa10d402380910dea1a8401182250119054e0238091005e50749d081530ba903ce39080f282a719149da40b98d42011c04886f50046031404686d102a63a3c7ba8c6e81471a84b818384811b297cbd7405b8aae2732011c0910172016c02380230dea00bc04680a3033a3f4caed8453065e46dcb568fd903a20e1a0ced1b7230a074421482788147024401780b9011a1bd40ce8fa91636016c01180a3049618a20cec02f012202e42a4408d808e024401780b90046016c39389e9011a4e84079c32f28a502360178091008e4e8405c836d160227a402d8023011a2c6c89d8b3101e60934368819c811b00bc0488047274202e4046836c818f0244023802f209210a4211919d0376415ca4a40b981720244023805b00461bd401780c708a60cbc8db918503a210a4a4a940d0baa576cb568fd9070f00a434f88e31345031e05c80470122016c01186f5005e03147d480a313aa1454b3240a382be028c31d8fd31fae031c1c388d9144d03160238091274200bc2ea83fb0d9d02e602380910046016c9d080b9008e024437a8453065e4614a1080c52bb65ab47ec801b004a277471840c5a30a10a482485d4817300bc02380910046016c05c8727018a1f8a05cd3a1283a0a0c1e18a61048a10b4a27848a80f71534470977f0c7e02e47d885d480b7011c0488023005e016c51f8aaf05020e3c35383430d160c747688b4280b71bd4011804701224e8403d802f107a58bc02d871b0122011c01786a70d121d8c2e185d52bb63f4c214882f0da248ca2e1d34d20921cbc21487110e2646742e146cfa71e298202dc0230e3600bc0238091107a58bc02d80c58d4e0f04367407b805e011c048883d2c5e008c37a871b2742016ca6d86a710b6042c23586890eba1d8c03d80c501621cbc38887130b87131418e927d0de60e3c545456797d6045450b40238046011c017809124f61d345a240239046008c0488047005e500c35087468047024402393a10b86208c01788c12806008c1fd8a750fc61aac4638567232d1b3e1fd810194c21b3c9c94023a80609ec1418a75118e0404011846d13a9231e53a8a61020211b45348c6b227e46f22e1c8230dea0244023802f1182170c9d0941d10b60f0c9b688a9837646da2e1c04701224e84017941d2806216c2e182832cca08c4ab88a9d11521752460c04701224e84017940310461a8446087478e8e1d34397838d04421c8419790b080f7177403d48c187f61bd40488047005e2984118938f153a3e8c2ea48a982be154c33c45c391520a0c9a787e30ec604545f08b9b0b862f62454ca9314ea2a2c89d8a609123283c5028a0901621c844c08f4490bf2e8c5e48c1090b71f8cb3283fb022a2732411c091005e1a8402382ad10462d1451f8aaf072220ce14083ab1d79208e048802f0d42011c396c2ad2c5e0eac3048ebc8deb024402395308c531b445a145f78f3e)) (q (ReplayFast.packedGroup 6 0xbc0ee8099115e20fc1f08429080a242a043c19d007e008c048877f008e00bc35083c71ad209ec31886f703ba021c04cd35f1539021e3bf86310dee0eac02790a900fb077c6a340758d42236a02eca81119229d201fc0230efe01d41e483c705460a4401f880300ba364c8f289fa80bb008c01f8075078e0a8c3bf829126b6008c03a83c705220a8c1e4803f10061e843bf804700ba28d409088be80bb008c03a83c705220f24043803f804601d402e803f00fa28e46c9407d807e008c03a83c705220a8c1e4810b01221dfc023802f01da00e404c85ff064207cc03e8307060635441aa8cfd017219fc40788768173096c41f910f1a6a044c69481e9123501f6048802f004601d41e483c7052200fc04c85ff06420a8c05c812100f902e612d883f030a13d47574099aa4a064201fc0230792042c0488047005e026405c813103e61b9c01f8c2712022faa05cc091008e00bc1238a810a2e46ac549409980460f1c1e4810b012200bc04c8131017103ce34e8160817309ec05c40998132008c1e4810b078e09ec017809101710266023802300ea0f1c048802f2a4a02641208a9301e6273204cc099048309ec1254153880a261203ac0230d42054c351802302a60174048877f008e00bc35080750f3e04042cf9237048217dc1e48c950c32261c085812d1f0a32345ce8f9b03e64244309874f1a8d09060a98fa7004501d6048802f0046054c03a80470d42040491b8fa704820f244c3810b04de07cc21086e7085200fc8248c2684830904373803f0b2e309a120ca930d9e2a020a9c07500ba008c048877f008e00bc3508101246e054c13c9525079219fc138826f04da3b443d083e702ce0f8cb678241295a0892120c2411fae0ea40408d4684f301d408081530f42011c01186a104f235a2123c6e7048d09e691b859f0efe152c64a83c882a700bc023809100461a840a9952507921ba4190810b0f3e07cc373803f2356309a0a9c0470d42167c01780910046054c37382790f3e5adc854804f079109e601f8c27136e07b62e491aa818b0314514407580461a8403a86a30d42011c0809237004601d402e81ed130e09bc76841ed8122008c03a802f02023e9c13d81ed079109065498a75153a2a2c1658a6081470e6c56d407580ba02440118047005e1a8403a9525078e0f240858133264e3b4413d80a280eb01d40808023008e1a841208d6884971a9c3458247880a26da120c27b0d4e1a2494a4217a2fa2a72051c6a70ec61a2c05140758122008c023802f0d4201d4a9283c707921ba413d810b0f3e02e20f9ca9314ea24045404075805e024401180470d420f1c1e4827b0b3e013c854917d00e9054e4e28a930a2e50cc54040c5880a251204cca930e1e2a048998a6080bb008c048877f008e00bc35080990f42031402e9525078e0f24090804f03ba054c9b38555117d054e13d86a121520abc13881532a8a5eba0a9c7a107ce0eac304815314ce59120eeca9f080a26e20a9c5a51e2a39cc9af93da818b057c3518d93078e155433c89fa80bb02640488023008e00bc350805d2f5e12a406283c902160f1c027829110061e2409e932308d220fc9cf83dd249a18fc21485bf075a1f32062c04701221a8402e97af013212a401183c90202167c02790a923d1017604c80230efe011c02e83c9078e013c148935b078e0a441e480871469017604c80230122011c01786a100ba03142cf933f139d0316017804701220eac304825b1d3a3af44e28281048101761d5860900b90266011877f0122011c35080992f5e1e7c0628fc12a4a0f1c1e48121101e1ba42ff804f05221ff401540c5813202440118047005e0f240858153004603141e382910792042c02380910d420264bd7802f04b603b401c81910bfe20fc0ee81130b4506463bf8d5523dd031604c80910046011c01780c5033a042c0a9c13103ba1bc4549814f23562a02062c0470122026435097af00460f2407695b9020102660118091008e00bc35080c51f8254941e383c9024217fc190804f02a64d9c148809900fb172c03e41538c120eac78a40c58122008c3eb802f02a60f2408583c704f60a8c14881910f3e07cc08e81310b963cb406284550fc20d4c19382b51c3618f2062d49f178e031c353875d1122031424e913b10bd07ce0c8802302a60f1c3cf82a307921dfc6aa82f905c906460118153078e09ec1e48091005e064409881ed821602e20b0d10702c107766148bed120230220c8c09100460f1c15183c90fae00bc12d81f3032201741a58357084e1f8415a862b221d06460238091004600bc1c681ed03ba46540c890cd20a107ce0238023078e0a441e482c30ee2096c01780910e4207cc02e907519c5017612d805d1d3a091c48541f3808e024401183c7054600bc0f681dd232a3f5c7fc819083db011c01183c705220f241618091005e07740f683e12122111424f41ed80720f7c0c841dd926a26e42e789b682a7024401187d70efe011c01786a10c12040413d92370b3e054c3cf81dd033a013c0988619264e3cb41f19343046a32547c281ed084e3c0c30986a121c21c64397874913da15820f6cfd70d5602243a689ec83bb1e7c02386a10b3e5adc854804f033b0f2401141538d42011c080923704f600bc04886a70d16285c6138a9d15c610145398667136e085c5e14101878e) (ReplayFast.packedGroup 6 0x342206cc7230baa17046ee8c730f2254ec1fd8a9c811f00bc04393a1011e599406c95710ba90366ab88b26811f00bc04380990c12008c6f69531090631dc047945713aa03dc4be40559052203402a40c7a8861cbc348871d1072282c389408f8be6120c39488991fde45c482f85f31fde18dc2c0920d025e3984646826f02f614c440f4087810e031c06c808f10da052c0af91c70a76061206cc0c7010e0364047816110d9023e04380d9018e21b40808535001a250c04787ac81b3031c04380232ba9031e06380d90e76021c06380d90222288c3c1800d134a102424784832e7a2314bca88a113ea19ba06cc0d9087a031a06cc087018e14d43c1800d01b204044d240d9a0d2474439894f101b104461ff808681b31e0c946931d29fe2f342478590818f021c0119301018e052c0af85c70bce195469d8abf00ad031e0118783001a0ffc9728b20810f00bc01180c71846021c39194b708de03643d0816507ca14ec0c28e7681b300bc01180c71846021c391846f16722ff43c68e770202055c5f0807f0e464d04684827b08d637742df8fc90ecd021e01780c70046308c21e80c7005e30a456d8023184639dc1ca8c291a124d0438e847f04f611bc5dc815712fa283c2958086818f031c06c873b0221061644e8655214d0446063802f00462cfca05889d0296057c2f386551a76268455d40c7805e008c0638b3f01b21c8c23780f5164e1d0c17083cd022205cc0ab840d108a2124824880910c610a422282490dfe5bfc71b4111964e008c59f8d0912b6172424188210105031e06c802f02221c8c2378185020206140ab8c4d2dee342423f846b268209ec03f88b9004e006439194b7018e06745e88767022a042c50281b512ba4dd42df8bc70ce5067639194b7269a41243978429235a3b6c33040c7866e031c13b8d62830b1c8c329878d1a12194c24183211bba020a088c023005e300c322878d0f9a111c33840d9822200bc06c8023167e102c0b3cb43168a537c5574161913a052cb8b86551eea3dcc93682a11006448c8d84111805e036421e8023185e04440118a5f281504460118c2d283e1cc408888530f950446011940a820f1e7caf282cf13061a3c62683e30806041488440d981b20444083802f02c2302456894df180d058606c8111020200bc8d589ad02b7520c24a4139a8322804b66831882230364017877b0ca6419ca4185630f3e0b3c3479136820f1e7c51095e5059e5c3420141018be6123c49f92510d1e0a3c7c840d9805e008c6178c03004619143c694830f9a53a461640b987fe4e02059c691264902c61678d2d2e22100a04cc83d155d024626684a6811f1e1c3c28bf8810f2ff43c68bc701624eec3979507184d01f642888990b3a5d4a03ac6eb0e6255b2017d5af004600bc6cd87b500e900fe1368c12805f00bc01f879b28d61ef43dd846f0ef21a449a08fe50eee59740838488807f1ed401ac023006a3eec2df91ab16420ff44cb402f807e1b14017946b0f76096ca82846f1f761e6c3bc813f0b7e3424348846b097e1ddc2a081050ad234c44c4403f8f6a00fc2778245007e1e6c7da85bf286601ee3ed83fb0f2501d63cd877926821a446849171016644da01fc7b5007e1e6c017946b11fe10dc2148fbb0f7a1eec3bc950508de01ec03a855b03b24fba03dc90f2f023ec203ac13f11fe10dc2df825b00ea342434884bf07de34c203ac9930cdd00fe3da802f1f7616fca3587bb296e1ef43cd877908de00fc8d5890e807f0064337863f007e156c7e386212d8a0754b7e96f911b100fe4c983fd06c500be011802f006b2ccc1fe89a6805f008c48a94a91f75008e011803f00ea00bc01a8fc1079204740968d930052172c3cf807b0fc211541938d8080f7364c1e386990bf2128c4ef82d50072011e06c8d80806b00bc03a803f0046011c08086a1246e1e7c30c898726860f8c138826f02b608fc01a843e805f00fc29b8091005e008c023803f00ea04041e4813104f614b435097af0d561a9c345932a80eb00fc011877f008e1a8403a807b00fa021caeb9366810f0f240998121078e1e7c3bf9237055e42a49a183e302ce1e7c64a85a91cc60e2c6c0407d80f601d401f802300fa0f241e382a30522200c18f883f08bd01f603d8075007e008c02386a1256e35a202ec93500ba273203dc0750f3e00fc011877f008e1a8434b91370eee0b54169807b078e0f2431a812102661ba433f86810b961c8486b8a5913c603e439e835104aa595c714407b80ea008c3bf879f0d2e44dc169803f00f64c6c1e4407b8efe1a5c3bb8d0f0aa204e423384ea80eb008c03d83c704f60f240998121007e18d402380750f4202443bf802f0dee22fc0ee8555100602649b3826d00f901ee03a87a1007e008c02386a100f615d46b4407b822228d203ac6a1008e008c03a952505b21dc43b983c704f60f240998121007e18d4048877f005e1bdc0ee8099010e1c849b38291011e01ec05c918709fa52b401640b98e4202e46a390cd2402405c95140b9ad9a37a2043c6350efe1bdc09990a900fb0eac03e4075807e02440238075033a00fc01180910efe011c01786a1010e1c841e3827b05460a441618771182602e427f84cb114620fc991826907c23f5c5138ff9087e033426c90ff240a351c10b40b980460f1c14880470e42304c13d803f0122))))) (q (q (q (ReplayFast.packedGroup 6 0x34c20388a31806305c0799391281902e6056802f0132000c01181010216034c2038023005e000c04c80ad0202042c06980f702121f5405c877f14260e3c088827b12fa2efc31990e082230f1c01741098046041c20389f8820f29ec546890114dd04061e4802e81ef00bc04c807b0006008c1e4810b0262034c203802f00065ebc0118c2d046230ba069ca7b04ae2a6205cca25080e2b7a056c02f1f4e01ea04cc02f00f61e6c00183c906820f1a03dc003004600d402bc219153210144d9403580061e6c16c83c9024a05ac1e3402f804600bc01a807b020217ec0a085f900ae094c04c872b0f3e4a14934868f073220045354099806a01ec08085fb0046050402b802f0222094c31a85f92966382408d86ad021233b202bc10100f617e401780230bf600d40a080ad00ae0262056c72b0f3e4a14934868f2966121c1cc8a6b02ae425c0da4099806a01ec08085fb005e008c0a080ad01320442056c53700f5026601a807b020217ec01181410906041c04c854308d600bc05694b31c12055c9309374815b00bc01a807b020217ec04c80f7029611ac0118141090602e40ad8731090e1e443958ca3015a0a4c70490b902ae25d41f040ad81a602b20adc1070a8653fca2b856f022a5944580414b806a01ec08085fb00460504017847f0221050673a8dec82731cf46b1410180f600d40804057a9661cac02b86b90d620a9c071405780ae3822088c72b0df21ae2069c37906c1021e24188a10d6101ee01a807b119e54c40698a5f01a600d4043807b119e54c401794b32d59034e01a808700f6233ca9888690222041c04c802f0e563d440ab88d11e6e11ac7784099a9825a6a03dc02f010e52cc01780870e561dec03d80990f3e1a3c934928514d60e6425d80d2820f5004b3240d382ae034a04cc07b006a5ab401a807b2b5e02640838111a74210041a6969a820f00d403d95af013203dc40893a102b65a6a04cc07b010e00bc3958099090611ec3fd40f790f65ac205cc0b91c4501ee01780870e5600d4a9886c50f3603dc9428fb50f6a12c403d93c50e5e4d3207bc0350d8a3794a9880f70f6a520c03d40e38ef61dd434987a113ee00aa02bc1652d56015a06cc72b0d2a0a4c35b40998eea4e1c687408f81c62f2a043c035004639d40438035004637b2043c035004656bc6cd40839fd622cc2a6801b1f121b3201ac0830a6e00bc04183a3006a021c24c808f05365ef4b948ed3063612fc2599712811f021c04188cf006a008c1628d88810f00bc0418c85005e020c1d188cf006a008c6c4815f0296179cb8b807f24da023c91d91c70a76021a041c0d9006a020c2f08023240e3622041c02f1bae020c3d280350046041c0a59717113a5754047823d18e20262083c08300464c02041c035087a020a047cd6f0942360a041c023010600d46c4815f005e0b448e38429185a36b4a0f88fc81071ed401a40578f425c3a01ac0350a6e00bc6eb808f004600d44678083001a4b9c02b408f806a14dc04780d99bae00ba047c035119e008c0178c231806362404795710131023e1d185eb00fe008c4678c230e4e14bc44685f31166284c160853b182e09140858bcb1f8a0cbc5d24035805e375c01a4087a44e06d4115811b04b900d601a802f011e0b4401185fb1b5a021c39880830f1a044204cd5d117cd023e0478035005e008c1688dad0106015ca418086811f56bc01a4087a24a30b2041ca111805015eaea8c22806b00bc6eb803510de008c6c44035805e375c01180351b1100be0118083010e015c01780d91ce900be0178057240e021a02bc08300ae021c01794c1001a0f640118e75268217e43188c752e66120c82f808f11a62794a06408f87fe524a02bc02f0a6e021c01780570a6a041c9a0828f011e01fc2fc86910e3a11bc09c92270cf6105a047c6910e3a3424293935280af041c043802f010600340118a110f0e015c45d81ab2ba1015e04180231612015c13d80230106455c7db92392279021e017853701061e94a9880232602026404391d1011e003446190688133020c3c180232602003401787ad0f4a54c435a88d6811f0ffcaf84083811e020c01781410bf614dc04c86091c464d0413d8343063a1d2c3978d6282c3191ca8186050e5e1fd20a0c083020200ba083c52d005d0406b0a953081ef1b841fd8816811f00bc041808e816350ec4cb408f8046366c2fd8dec810f02c44c14083810610f40434083810614dc0174083810e1dec0838083005e58540b340838106023c01780872c2a17e403f852d020205845e28bed1812150c5728a192706015407b4101805e021cb0a8083011e14b403f85f9030a01540a08a170ace2b8c6038beb02022f0a0a0c14129be2b420c2c07f0bf2058612992270e3a11ba0a0c78d0e6204463e584450e9504062a180f7812600042b78f9708d643aa041c02f2c2a419c07b802f2c2a194c2b18791011e020c39884112a0653443e58429085a46744a440f7805e585432985630f220a64833808f01061cc4a8194d10a5a05043e58429085a111c4a4940f233a385a047c0870d6a00ba043c023005e21bc59f940b15be14dc61785a129be30b2017c087011e00bca9880231cea0364308408f805e021c0479531004637b406cc5e7106e4d02047c087005e008ca9893a11bda023c434966501b22c9c20a8ef108d6) (q (ReplayFast.packedGroup 6 0x8dc25e84bb02ae056c3a88c68817b059467d8dc31b6636f46db8dc90d8202f41359741192105ae6a9816782ce0c141798ec882cf35341768d3e82cb05946ac8d4d1abe34fc6a586c110e105967bb8ddf1df1056e06593410d221c8c389875b0fa2108c90182a502b5057e2168a6082b706dc0a541578ef61d62075c0eb02e6054e0068cac81d708f40b9800d032e06240758ff9008605dc0a98df281d705f40068173017e03ac0ab81531c55055e0b9800d02fa065c0c48e3d21ce37ca0a9c5e5021305bc0b680bf225902e605c88f51be502e60c581951a1502d631c88e92c221fc42a880b4810f003404387351a0a3b4434b86390172472c24282730976330205cc0030f4a54240a54087aa4a54d2042c00d037901662978011810a021c19980110846089c11240118022038c025804f00b20892043c08506660044071804f0096081c0e48224810b00440718045009e48147af831922a100463bd8723237e1dec35081e504de3424348805308ea382407a906d0a7614a425784bb097a021c2078333108e073411291351c0a486c6f182111b96016411c81c704160aacb2e950f0f7a3d9c008875523590046170874314ae1e8c98587a50022021437f886710c620543f781c3017234444c98e79138234aa05cce5b1cca365c72e8e690a064b8a042c0851a3a02e44c98c830386400c0848e371c4a131c06b92ea821305fc0c18d3881733c646b68e571e6a486410e401181721bfc7988dcd1ad63ce47758e5302ea004205cc86710ca20540e18e671cfe3a047018d110171021e836826f1a1238240298723010e0424b5287bd0cc21f9c07d88a508f25ba20a5c00d2a2d051e0068b948283201c071410984de0cdc90287390e361d6a071c26f0566000c99340d381a614bc5c840d38e8604240a389f301c6034c5c287430212051c4f98b8b09a21c7c15f8b8f1ef60504b2f8e1a82131344084414797222e2c2968b8509a2079406981412efe10740a5863f08d6051c565831d08862e3c34b800708ba1e740a9832f066a0764a868ab91afe1dfc0808b6918da2bdcbb68c6482a75dfc0dd8b5508361b7c57b4147a25e1a5c0a3414baefe1074119863f09a21c7c288928701ce03447bd8147a7762e3a0a0c553269a2dca096d56d056e0d0a088c765038220ba084c691119a4f5439481078a42229a080c28505022bdc0018a5281ef0a1489340ed898a2172023c77b008d038e069862d01c62d54b318f070f9e586c31f92a081c7588cb0d919f0f95034e39787311ffa2e3a063c4a90f3a2182062c5f52b4a56a205ec2f30df502e6404884f0b26141c6d892f081630f2421d8f9b056102660658098815b0964b6f40a38cbe42ca02fd00b00bd026605f83b080f701ec2ef406590d6032c03240919a0e024404c8179031e345c1768d14813302f46a182ed1aa102466fd8179031e348a03dc37d0841019607783b080bb01944f540579a1e1612023c7291eb900fe2d389ca805f144c3a04023804a0064159400d807e003401780230d1e38bc1e34023801a00bc3bf803f2bae008caed8d930c3100fe017803f001a0f1c1e48003009e0a540718e2e807f003401785bd00470034017800300461ed402b400d801a1e7c023868f005e1dfc01f9543296a014c14a8fc72a7635ec1e44047805e008c001800d007e51c402b8101021604c429b8108807f0174080803f001a1e7c017877f24ba13748a1804724dd0176080802f007e003407680478f3e1a3c3bf82d308263f1ca9d8d7b1a1100fe01f802f02020474006812d1e5a3f0403d8d93008e128c07989de808f00bc001803f020204c4085805d021200341e382d50072011c0018131021617e4084407b805e00fc080813102160034001802307560174069807b01224d0a03dc619005d017601f94e7001900fe006802f0006008c02b9619005e00fc006879f00061ba401180572a4a078a01fc023005e000c02b800d0f3e0404085805d2b2658540838fb50b7e00fa02ec00d005e03b41698190807f1014058400d805e000c0068fc1078e0f24090816b00f60a5438e8e0926f5003601780030132040408882a900ba003401f8119023a4a3429b827c807f026438e803e812342446a3403f805e02640018111015a040414a82a900ba024405c800d0f06047426e8ed31c121eb445a803f018a05044208377291d0246017805d0f06003404c811102020aa414a800302620a1c13e87ac80bb0244017809902220aa413d8101015a0fc400180a30232049408e805c8147026438e802f01320fc4056809102220404051815705520a5408e8bee818b07ac4d840a3852a0aa4051800304f611d426e805d818a01740a9840501ed028e001860902620a1c24180c50fae44c40634091820200bc0888099052a042c001814b012200340ad852d09ba22d40a390b91082243470d409182960264080802f02220aa414a827b021602b41f8800302b6047429684dd0232182405189072172210404895c1291d056e23f872902af000c4c686b0829702643948101005e04441548295015a000c0988287024a18dc16181190fae464a0a3cd770e6d0506203878300061eb40c3823106ca1d5a07bc91b071e25f205cc7f90ada53fc0a340ad813200bc08080030f36185cad78496813300bc001802300f6026407b80ad01720f246c9810b0212) (ReplayFast.packedGroup 6 0xf5472a4021804201ea00cc05d219e006402e9633297a10a4007803900863fe4a7390f7008201149bf806c807300e402e8049008e28ac02281b3261a0df4a7381dd0e6201b651d83eb149d011e02e80190092003c020c04700810126a5e8f8121ed011e1fd80470e6201741f98f8115e5011e9d694f280833bb41718040808b4eb451e40419d8601041be932c80730174b19822b00724562020ceed05d23c5a01cc039003252f4074822b08820df4bc990a500ba0104395835d1f6a07e43b8970514d50106a5e801901d200e4115844106fa010421d805d02d2429405881f906ba1eec7bc4039803252f4074822b08820df4020838b0072358c1568eb7256a406a020c041008a0d6475b803983d20fec0e5401980ba10ec007803907060e2c1be918d00da28ac09d8047009200643f9888f0bc21eec7ba80a503d2358c1568eb72d06109a052c09f06b9012609d806d00720df41c180cb087601240b482b11fca00e41be804908760e0c03680cb027605a4158872b014a0d720b4c3592182029664f918a809310ec01c838306fa003c8c6806d0276011c1c59633055607a475b80a50152080c98b8da6808f017402480470556401c0f44047808e0ac41ac90c10f8d011e395835d03fe1f1c7ba87d3008d04ee007803906fa463451580cb00ba17a49cb4049809e01241ac820680db00e4065801b004a077c0b9816900da044c10a813a83bf009400d803907160e0c065805d03e6569c0f180250072077c02e41f3804a003c01c837d231a0e2c1c180cb00ba247c0f981df83be1fcc1088f78842b07dc80d421181961f4c80d81f71ee9077e012801b07160e0c0ef41f3804a006c0f1d39703bf223c3dd817a83bb3c5c2258eb080731104986822b036e0772007c1df001e3e04644400f83c60f1c0f181df001e00e4bc881f32d2e07a493c8f7883e700e40f98a40840f3adc0f441f3af2210820f4ca1b07d628720f1c1df1f020b6a0efd791040e4bcc16d83892f9e00e4bc893dd03be108452082071fb63c1416d92f301823bdc0f1833d1b8a012c05493d52151078e3ee8a288073078c9ee80391fb60f1a01cc1e303d207cc1818207007235aa103c3c727b907ce9ee8d5100720f1a0f5c1bd21e107a6bc881e327ba077c21083011e0a101cb3141e3801e078c0f4400fa68a0dec3cb90cb20623e841d587bb001d07a60f481eb05fa0bd478a41eb80723aec1818ec083d335441818d6a83c70c0417d83071e2a3f6c76041df9fba0f1a0eec1130123569c04841d5801a2d841f583f31626000c53641cb801a0fcc55041c7804a47ea09fc6010cc104f609f813d009e0f1a0e1cd9102850706917841483571e3c3e5872f04c9067619791ce832f00349f98003052d06567c39681005506463cd8fbd00061ebc2fe82d8831f057465940bd891a02f20c5d6cd1795062646e893b1a1105f60068b9502fa000c54e4187864e0d720c2c7090d0a2f2a0bfc643275626043e4417d801a0e4a0bcc00d21e105d61c48f47264905ae001815282cb00349f9416393e604545b4405f80be2d3a0adc00d15e1055e0068a5d27362c9a0a6c955110e25620a4c2c7167d04368fa802920f90416300865c80b3016477940f581ea5ec2081c1351a1d03d607a8c2b2c5e2aba07aca9918562b7a06dc7310f1e4dfc1e886c6817b1a443bd850b065e461c07c8421271246dc69784571ea645ea026c72b0d221234197883909e602ec02640958b1a164c7294091928e0fcc48f406b801a54d202ec00d27b9004629b800d1a1212ec257850d0fee004402e946d0a1a1a449a08d090fee116402e809500d612ec7dc84bd012203f420193dc81231a4404840958e4a1b7a048c77b0eee04143f9957a80d7342425d805d1f724d04008850d0fee14ec348973d097a014c3bd8fc71a124d04035902f051e09b41378d630eaa06d419082611a8e01b4490406b80a6116434887230ef659746c8802b192a31b482a826f0c3a59cc269405d8a761c8c348973d1a1212ec25e84af2682014c28687f700221d0c350877302924bdc0358025051e09bc14a82931ac6134c05487510e721d540e58c6d00ba1854634405d8ee6072c211805d0b6a08ec3d180bd02d6036c04880f5169216342c980951a3e0c1471940bd8f4a16d412d8a4102e602f491a805f017328cc1f58a4680bb42bc02e8a411b3a26fc1f589bc80d712bc97b87730a7612ec25e80530a1a1fdc78f87e7021a040c31084230f7a3744112814d215e058c0aa87a30f4a01ac3aa96c880d703f43a191670e1a017405c855d00d62d244f585c517fd02e66ce80bd01723a9c6998ddf1b49017602e816a829b16d486787a28207075408182250b6a37443e887a282933f6c1368db91e3e5b0476887bd08b6348207acd4519f23c046b68eef20e23c6206dc0db01ea35941768d4081eb0c141758ee681b73c446a782f31d95035e771858f1c3d00460ab8eab0a1a34243fb861b26821a4416b863f0e461dec25784bd09765cf429b853b044a54bc22884d307020cc4941833328fa5b3c78f8011212a097406b85af0eed035e07a858b042a035c6f388250cd9035e051816b01ae3cac7858d611c86486410d40d782d6052406b814d10263e3c42c87eb01b635646af8d490935036e06d807081af346471d8e1d01ae0dd20abc50d1a121fdc30d84f1045a))) (q (q (ReplayFast.packedGroup 6 0x8b60069510843f010c5a240098e7a002210ec00d19410806223820084371e9caa44217843624cc1fa82168437464454f8219801a3cfa10bc00d14a108562359216842316fca1b4207ab7a1ef43d942039ac607fe18e8f3c822310b408841f9898a137a0f9c5bf1de103a60f98b3903f2539c07441f983f22cdc59a800d25ba2bba0fcc1f31672433c2fe80e883e71e940f541ef868e087ca2e41eb801a19da0f4c1e9001a292c1f58a3683d300341f983fb15dd061e1ce8186808b0114026416b80720ef4001816b153d078e0068b4d03d22bec0f581e283d3000c00681e883d7000c57d83eb169907a65a683f314b5078e1f68a5a83bf01fc02341dd8bf2011a0edc07f00b9071e1298046829b215c0068b548203040455c40498be217cc0234033838e053401989590c2e25544378048829b071c437814c838f019c4ad414d80ce256c3da894d129e55c44a9404980ce256c4a9814d03b65e5421493bb12ae10bc4a3945f009105360a689510bc2254c32193bb12ae176c7c0414d8d42176c3bc87430a9618ac810814d12ae12a474681c723c5076e824894e83975b348184199ad861aca0c9c6310bde1a1a0c7c16315ed060634986b682db00346e0416b87e600fa0b4d6cb2d81054e098804682a31decaa5414b8f620172080c101171505263bc877f00b904ee16495ea825b0a6c037800d184900fe006811912de2bdc01f8b8b078e0f24090c2a9052a047414e403f801a2bdc529811912de048455c8fc1025a2d5401f83c8825b00340969377172104b60068727025a2d6c0a4800d081e598c236809105fa0444354412d801a3f044f9877f1f4e2da409684ff170904b6006913b01a504860068a5302762e442e786f102fa1a5c09689f32a4a04845b4412d8de20e440808a15025a2d6a09dc00d14a625bc09d830302963f044f9414b801a04044be852f16b504ee006896f027605267d38b688277003409d8537170904ee00681012ae21a9c5b9868b0da205f2090c391020255b435583430e5e11b418e91ed16b504660b9804681d3019400694ed01d202b403295be81d302b4032800301d20fcc49640e987ea02b6032800d015a03a4a768aef080a000c52541138d2e000c006879d0d9212a439f86dd25e60f1a069c0d316f903ce00683fd080a2b9c0018a4281d71ed402340e9808e02b400680e907fa10143da8aeb0006291a074c1ed0159035630b8046815b011c05685f1001a02b4058896300ca259c8678f8112da520c4b540b18bb65392056c047001a258403289670f6a55c44b140918d561a9413d9262810321bc49a40678f4a011a032c86f008d01260068090808f05ac0a540458d2203e414982a72c1a135c01540438f4a00e600681508067052c437814b001a251c2708799129e534c4a94021805200741594019912e0522007c2cd266500160108019001e010c5208ed90066356c01c8ff5009206647828047000900e60108043148200640198d5b001e3a8c0c98005025204840a9892117a6011413040338042010c5208019001e42946b98ea304c203ac4908129000b006400780210086290476c80051ab642946b980391d46098471e89bf1242091408e8a4b0066076c8d7809911464172019ce7b1bb64374a3b8ef6800b006400780210086290476c80051e0a01245e940058042010c520838d1106019c00c800f0042010c5208ed9077a3a8c002806500661e94b3390e5036e457c6ed40659b8a02641d581450672376c8f940418f4a07aa019c0430042290400c83bd001e3b6475180051b8a3a5c3f58843006609842064033948200646e2915f1bb601048f9947d067241748644005a05a531c75f8339000a00ca024c0dd06ce3fd48a98e3d217e39ea01cc0190071011e0948153219e0eac03293fd06ae0f1a022d0e702da51f404c40438032003c02190a5008a3b641788f28808b003c2238e8b05e23aba021c00f00860bc41778d6a8087350c1838eea8083006487296631bb5008600c8421078e0f24211804f01fe00841a597cb02320eaa010c3c9078e013c00c8423001e2b640108f051d9a0f441b9804117a610c48528ff52dc2089c6a88e33030220c406a90c51b7d010600c800f0792463401cd0a517a5008600c842303760f24085800f00420ba45e9844b1fea5b8413080468043006400784451db100660079633087600641e3802100724dc418182f11d9900e600c83c900820474b1983c7009e00e49868043116e289a021c43b00320f24020811d2c6600e4040819b046a1f641e3804f15b23f040c785531e4e4c341c5838304f652f46b188b723da23ec38c88bf12261e0414697af0f5900e600c843b00823f041e48039007f03cc6c940398092011421d80190086109c0dd85df071601047e083c91f4e58cc1e380210216013c20794bd001e3f7c157826304e200e401f90f1037a18245298ecd07aa38ca01fd23729ce47b438c8c79122612b401f8ecd1e1a4194787403f889607bc01f40399dda3bfc78b80390d5e373a024c43b0086177c1c58d62808f07bc4df4045803210ec02083c9078e013c08e81190086109c0dd8fc10216433c87290f1037a14dc9b68a92808710ec00c80410792047412184fc808358cc21d8019078e00841e4804f297a003c7fc8153015a43a4089918d1242433c7c0893321ee24c439880399dda) (ReplayFast.packedGroup 6 0x3d40a5839f1e9a144443c92fc81eb005407a876b0ef21dbc0a4839f1e9a21e428885b3034a011a00ac01520ba03d43bc81de81eb1de416a804680d701ac07a42d58ef21dfc02e839f059f179c167822485a7021c08b42d18bce0b2a167d29f2ddd0b2e3bc8046858f10b4321860501020b0e2628310813f1234059409d813a027c8c2921b236e41e40e688b6858321f4a0d42bf87e204b215ec2a126810ade722804682b7021c0ad40bd817a011215ad397008d0ab6913889e841f082c822820e831301fc91340fb80061c8c1f88a290d224d0468488cd04f618342358a6903de273407d805980b20622155c58d1a010a5e02f829900c30a5c03042a78fa21c8c89c82a58fa212ec7bc42a3845658aa14fc43b00225a92096c12d00b90a76a2084ec85373dd44d08fe327da097214cc29b00060a64591429b812229f214cc00d07d62dba14bc6d50d85005e23d8d830d2a1ac400b86b2852b1e7492a84a92bf65db2149c00302c9080e1de8156838753749a0872f04f6080a0c5c7312f9a05f2079c3c9009e062c071842681230fcc1fd82e10122101c01f4091815a02441498fa7001a1ed42fe9191219e2e0c5b3957116e10246149800d0122070c079895f29ce2d642e786eb0e622d5caac83f11565070e14a81c30bfa02b214ac0ad29ce00341cb82950e99070e23f95130ee23ed2048c0ad001a0a4c0e18fa729ce0a5414b8231170e11b40484297801a08c45b242958de21bac5c341c38526185c05685fd078e3de47da82a90f761dc41e48fc10d62047423a81c285270fec006818500660a4c57b94e70bfa2bcc8678af50f6a4644575948301d10a4e170806a851b539c5bc4287965e0034aae4283801a567213ec093278509e60778dfe84ef1aec37e4271870638146d7412580d6294a02bc057024a09c42a78d91078d015e24183cb05520a54024805684e3120c135d75f008d09a60e8869100b2109a132cb0f13d2024c557404d85360132022c0450ffd02ce19780bd0165098e1978721236e461430a842924ae1c5212dc1850065095e1f580e884870cbc3909185236e479c38a423f8006087a043c0870f4a08fc0b281eb0b9a4a3411f80870f4a059412b846d04861bbc297803884af08fc3d2808702ca07ac2e682570dca1bbc0a380390da23bc40ab4257847e1e940438165293a07aa11fc00d0f4a06f411ccfc1008d021e3d2800d008e06f47d4952503d608e400681bd0f4a1b943778147010e00e211cc7a525ce055a102d59b008d06161fa81730159045e0ad823f167d020e7d48046803f15c458040138162011c2a580132ebe007caa68083011f0e8c02e40838026485c88a8cf701063db44b495752a16023c386820521b5023e009801f22ce542a041c029022d007e0098cf70bb244542a5801f022e3dc200fc0130bae176488a84a1242e3db400f95748027152c6308fa9222a11cc04186310c5615fc08b808f00264dd44d08f8c811f056401540138a961764a398013010618ac3908473222a37dc9a382390b76129419487410e21004e88a8473010618ac08b857f0a9631842ec802b02b206cc239854b18c24454041862b022e00ac0ac857f0c621c847d485d913421fdc047832f00261c4499e8f68802737dc3078012811f1c8487f8971011e392c6fb41178e421a7c12b40838e4211cc7d485d9222a00343be95e9030a3db415e832d044208e439c874f0106436c3699161022e16ac9154185abd211cc7b682bd0e4211cc7d491150efa0cb4110871704721354041879d0309095e19682398e263efc38b42198d161b9c19f41f78006037a0d5c6ef02f9062e07f81f7027903262a5886081671a4406480b30e12062a0c8c1cd116e1c7c21091e70e25044e1f580ac81ab012447c40858066000c03340818c861f3a033c257006b0f1c0428067125a020406a892f006a09ec38f86a70d561a243ae846b0cfa24ac0bf8190810b021410b80d5125e1b8c4988067125a00d408989292ae20646a92892680cf020401a871f27fa019a040c085042e249401a80d5125e02044968191123a5494a6e89270e5e1cc441589310d9224a20c8c03526ce1a740c8892111e210bc0d5864309ae24aa0c8c0350efe035449795252ad6249c41589288103019c3d28080810b019c01a87d1010a18d44764085843206440424219925a03543c087990f3624a449086450f9a3614214892303e713f421041918fa200d43bf95c6810b0354497954d23063ee449489270b2a07ca01ac191006a519410c403581aa24bc042819101aa55344948035124214dc2179049125906460c889c5042e24b406a892f04b6249c006892125ba10bc9fa89312e2a1134397874512563ff42ca8090810b021449a4191847224d43e9961904b6085c11c893501aa24c40c892dd1241096e12d8219843224d212dc049016217b48678f81125224b410b94831261086606a8085125d019e033893481d71cbc1a740d5808e21bc49680d50b7e03ac36c40d581aa249c023892d0432085ca3e95711251086602380eb12523e0449894831259085e0068a5104322a7c10b8a910f6a534c53f4259801a276a12bc00d145501060068040849718e41844249801a0daa06fc00d01bd091e00690e484870034bbd4241801a53f211fc00d271508ee34d919a84730034b334235804a487a119c0251111)) (q (ReplayFast.packedGroup 6 0x2dd2068c7b516d5013601a8aed16f60244524818512ca03445bb804d03862ad2068c0d126be0a32068c27b07860a149e08ab5011614f2067c035043902ee006803513c20fac4f7407b822a0f1413d807f2a9208cc0e2407188da34f4402403580e2003401a9619000602ec3c78091150610bc3e687b514ed00d603880350122003403d403598ce00d203dc003042e292496e8a8680e3000c03d8070806b000c04880ad07ea00d205dc091149101ee00680030122578a038c0911515014e34f8025066a2b1405d941680831e9408b8003008100f600a86350dee094c2f185d10a4609d498b887f0aaa3a54449403b80760034393842100f6177cb19835d071614bc1a7942e80771c9c21383cb06b60d7c1d281fb0a5e1cca018c46d0d51005616580150ef21dfc0ed40158062005418c81488063003401e853b0062144401d80150ed61ee43df876f00a60b442dc82372e0e0342029c03d0a6e00c4288863f2cb2077a01dc01500e200c428d803d0ed61ee43bc877d0f7e1d6c62485370a7612d40678173188a30d461f803b18760fa402983d70632404201dc0310a3600f400a87b90f7e14ec3ad8173019e1dac1c4822500760f947ac40718062146c01e80150f721efc067853b096a12bc3ad80f502e604346648cc318fa0374038818325da32d41c48d9f0892325a0b9c38b092501c61828070821b043401e40f5807a00543df87b90eb614ec0188cc7190233a406e83051b2a33342248c9b1b3e11e41c4817325da32e2067c0310b5a08dc01e85372a5d01c617082eb05ee32ec3468cae806300c400682cb007a00543dc87790f7e1dfc02e853b0a6e14a40f5875b06320e2485782cf01ea077a018c76b0ede00c40cd85b6806300f4018807119ce14bc25d80ce80e300c401e807119be12bc0868cd680e31dfc3bc81a4806300f43bc877f006201c40d18c7f034b312c0ab41a3895e31f4086c52f049d01c6018803d190214bc25d824f18f900c6018803d002a1ee43df82230346163c2c9800d00e2331c66e883b197204343ad40718a5e12d425d824f19a500c63b5876f188e00c461a8071188a16dc2c781a38ef21dfc0ab4071807a14bc25d8070833712d497e4031988e1f043dc87790efe0b2c0d18c45034a162c0188c33033630dc343866b03d506960d182cb001a311c3e087b903ca30cc8648cff0349079601e81a3188a14a400682cb002a1ee43df810b006206e43f9858d01e208a40138c4301a25f5c25641a3859600540d193cc8357010cb1041558122085a092c6e3035500f601e80150ef21dfc165926d00b9033e1278cd680e3093c6204053802a0bcc1768c3c807b08ac029827b007a1dfc3bd87790efa130c2df811703c2059201ec185012208ac0298c41002a330c06e80710fda21340a4800d096a00f418c8cd504da47d43d58cdb0e8a09dc16940538292003400a877900a612bc0678c43024a00a401384bb02aa0c646708cdd10aa0aec3d59663199505562578015198a0b2c25d831929160b3428982711c8a112c64c40cf80a612bc0a482cb002a1dec3be80cf02aa12ec18c948b188a0b3428981e5216e09c472293cc83cb1de43bf877d02ca0b2c296848103d617040ab41558292003400a83192ee20b4a067c05305aa052400680150eda1efc0aa809b019e421a0aac149002a1dec18c84bb0efe04940108339089e009c02982d5095e0b2c0c280910f7e1aec166948b0a2609c40f291f302aa0d4488b42718efa1dfc63682ad077206d20aac185002a315462d8c5f01ba1404672412580a60b2c3bf8185001a00543bd87790efa1efc24884bb09b613dc298852d0a420c64136976d06720d7476a8c53024a3d1c1388d2102aa31742408c57189e1eac1e981ae85ab1dec3be845909d21242115c14908d61dec3bc877f0456093c08b852d03d6021c3bc877f0efa05943bd811700720b2c00a831905aa33bc371817d24aa522c0ab84b50b8233aa16ac7790efe1df40b280390596003400a82d324aa522c0ab84b50b82331c3a28ce885a71db43df8f470e2508ae00a8319071209b4115872f08d61de43bf800d05960b7c26185f924aa07ac9a68156849f1dec3bc877d0efe045c0b2846d02d908ae00a831904da00348fa40158ef2011c00a8148824b31246298c5e802b005406680c3019e1db43df800b1e461c4200ac0150bf214dc29c807f0f821ee4092907b049e5a2467f41258eda1efc1d94015824a00540d241258ef21dec3bf82d3024a3d3483d8779002a1994006962b199e1414b314125801a02fc06580150f821dec3bc876f05aa08ac6fe8fe308461884092877b0ef21dfc6678117010e598a16ac015034a077e3bd87790efe077c0ab8117010e4124b31899f088e32720efc7790efe07aa0d2c7790efe03d40f54125978e021c8d440f58ef21dfc3228156802b1de4023801501ea00543b6876f2a8e5504735851f201d03d63bc80470ede490206dc0ef04b900560d281df0ef21dfc023800d01ea05f400a876d0ed61efc3b780db00721cc4677868523320dfc016851d02ea02bc97e909b2761036e048800d0ef21dfc71180db0249077e3bc877f01ea05f400a86e3007103d63bc877f028e03d40d2c77b0ef21dfc08b414b8e622e2207ac76d002a1efcb6686e501ea00bc67740f5802a1dfc3988042802b1dac3dc877f002a) (ReplayFast.packedGroup 6 0x4e3c11542ad90fa5dba021c04308ed01ce021807280f3010c03c40bb808602ea07dc04301f5034e02180d2835f010c0d7418b8086062a132c04304c9063e021818e8203010c080414d808605320b5c04302d500fe021803e82c7010c0b1417d808605f20afc04302bd016e021805a849b010c12640b7808602da154c04313d90a7e0218608853b010c6dd428d8086598a143c0432c250a0e02194c484ef010c604427180862dca134c04317f9097e0218b2684b7010c5ad425780862b02127c043161d092e0218bc48493010c4e6423f80862862119c04313b108ae0218b00844b010c57b422380862c6a10ec04316d1083e0218a92841b010c564420980862b92102c04315b5080e0218c2883f7010c5c241f980862af20f7c043175507760218b5483b7010c55c41cf80862e420e5c04314c106f60218a68834b010c568419980862a020cbc043155d06560218a288323010c4f44169808628fa0aec04314a5051e02189f28243010c53a411ba50211ac03d40dd883e5012068c54d0069033e2c483a081831c840d2862f0cb2196c6ec81fa816705046fc40978e420afc05940898d2e030406583330111004634b871d033252d468284592a863b44137802b0e6a403419481690a1a13a433080cf0021010e02187a5022e1a4408d8d0908d61c747f280d1268209ec06e81ef012e0fdc12c40dd8236051c06e411b87921e940218117008e04849a0409780861e9408b93410e3a025c1549060812f1e940238043022e31dc0cb871d00ba3f94684846f057a52dc068846b08ea046c60681eb0b9a025c01a862f03f206520a3c0430f4a045c043c3f11bae0172021c7a5001a06f411c800d037a021c3d280470a6e094c2fc805d008601fc3778599036e065c97a815702ba14e4a7f87a9028d05ce390835b03960d7a076c61f00690386470803481bb0034a3340aba6820a7c02cc26900b102a611f821680e70ef4023822d00e622ec0b24073808e17e403980a9045a011c12980ab21be0724291853320f65292055c117077a05b4236800d008e01cc11680a90c6a05cc01c8253110e051c05581c900fe43e4405912b03ae042c1fc83ce815702a411683bd022e05b4236800d008e01fc12981b9272e042cb1193bd006902a61de8047015602a40b240ab8bde0372054c00d2cc601cc023811707d62d541298635077a412c0dd90f90416437c085808b02da11b440293bd09ca1504076803480f30034a5840738152011c08b85f9077a08b401ec00d015618d412986cb22ca08240d981b90392477403c807301c2064445b8819066a476c809803c815700340e780352c4602aa0e7c12b02ca042c2a288050a5a05b2054c3bd008e003411680a90f761f54b3180390bf203740b281cf021607740ed803526fe4ef4977814683bb003402385f9015608b20edc165022e4554262852d287e05b20e7c2530c6a076c6768209195606cc0dc81cf02e2475407040ddadae0372055c2530c6a46ec03f8127036e14e48ee852d2c0502a6054800d008e08b4129863503ba1a1c32b80aa8153011c11685f9008e094c31a868701b2011c12986350406193c1078ced01ce13ec09380a88407011c006807f272d07ee93c832908c105e632195b72835045e0bc8003022d07de0fb8156802b00548f141e5802a45ea0efc0151115076e00a876083b3005495841bf802a4d6a0d2c0151be1068e00a935683370054aec4183802a4e9a0b9c01525b1056e00a931282930054425412f802a3c9a091c015237d044e00a8f60820700547e740d9802a1f1203ec0150eed0106048957d00cd007e00f85f12b4a4a4200fc0470e3e007c7f781310be614b40ad807d00b9007e0208fef026208141dd800d003e18dc23e85f30b0203647f78131040a0eec296812f08c613142a08035222a07ac30286410405036623e87691fde042c098852d040a01041dd8035001a445406c815b003e040c091811316aa1e545d0412393e61e545024113837e0fac9b68b84803f27a45808af7003e4102081c0410a5a3fbc098847d0ed20364006815b2ce214b47f781310ed211f406c815b022e18dc2f985810a82214408f83b700ba3b5409d926b02f90286a84804680830104296810308fa18dc006858711561dd42a880a1099209d456291e70ba5028631b847d0a62542405092ff041a072412f410388fa010409181350226092c081802b099e22dc88f4113826a003419a819115890106296871f0776445401a847d0c6e01045e380470be63fbc09787690b020cac2a08463021b1314302404188fa021c684804081eb18b401a40d18f4a05b40018248819f1a4438e81991f0e1ef4684853711aa0a740ec947b2316245c332404d81222902019c113006500d601a80cf0f6a013412d804d163a003457680d129a603a2068d191019d021604883f50109013607a80cf009a03141f5800d01ea033c8c88b5f019e2dd4ab880d081eb0614141408d811a011a06ec12b19d90166348805881771cbc0c5404d809a00d4437821c809b061405d8035019e0134633803281770034acf80cf18ce013601a82870176013401a800d043a03741f58b4b271e034206ec035043a061406e80bb806a03a41f5800d16e9013601a804d04ae033c01a80bb165e061406ec033006a1ed4a738b1d29062cb205dc3eb009b033c05d800d009a)))) (q (q (ReplayFast.packedGroup 6 0x14424284731d4a032406d80c3049614fc0739223019a41440a240dba4520382066c23f08d64a0410440c98a9629943ce89d105de03e48dc80fd1e5a00ac08195408187028c24181170de212ec2578051003e14fc0738f7d1d4a121425e8061018603442a885770af2343c91288272f4608ec02d8da118a206c428b40c38146014425d84bd00c2007c7be8ea503ca0ad2028c0610a1e01443cf92bc80a3011c02884bd01850146030850f0a261b6c28680510afa15fc098812b023e470c8e282730e31030e25d80610a1e144416780cd01925e6c061918f1129032625d81b4818b03e407640a3803e018424280a3095e14a423980c901f24bdc16480c48193018c68240c591ee011a051c46b00c212ec2428473095e024402e855f0596023c1249281008e364c0ca408f91f245fc051823b13a5022e001803880c301840be81f10116120c08b86e7041e000c0f5408b80c205f40f8846b011e031406484bd097612142418117024a1a2c06d80130296139c354808b04f605bc47c8919039e08d415d416f82de0e8c006831482df0a7413b81678c8a19c20a5c01f02d9036e08b868b0d52003408040c9818a018402e40c5811e01841de8003007d023e030842f011e03140a9817d24223fa407c408f879a01842a585510af215cc25e808e818b01840be878b097603148c78046818b52fc31f83eb01e901861528060814704dc0d6406183e2036c03084af097a007c25d83cd1d4a226c220814b01920314a97816f2af210bc02f80a31335052e1e68217276e0b740b340db80c207c4257814b040e0034241819303da12f400f84bb12da3a9444d80c5819203149cb80db013507b6030800d040e07c45c184af097603240f68b70840f12e4056414b80c200341528b8c80c307c4257874300c217c40a586e3003e1214239889b001a2e0406482990c8a41249da859b110227c2064c5e9040e1e64064414b8be201843a181f1090608547dd8b7f02964d34a6e8b6d00262ada10ac00d170d01860f884af097a12ec241821500c1099606880f90b0508563718743079a007c752889b08820f3421788f10c7e4f8c14c805f0c8e03e462840618e860f3400f8ea5113611041f5806100064b7459d40618e8600bc1e693b705ba018454a8167885e059a030c42f00c107c629b84830bda5ebc08b8003024a00e20c9c1930dd61b9c5c44193842e1b8c526418b82fe4eac3c584c51a0a05f207ac045032e064407a81f104ca085410f8395068a0c7417b9721047a00340238225043e093c9bf93f502fa1cbc34b818b1ac61c643dd8117098a064c126945c842b14dc07a4007843e4fd496e872f02fa0b7c00341f18a5a03d60c880e9048a08540f8936d021603d432191d32a72181c2df84f9044503d607480f505be03b4178867483e306440748045032e07c412742158376085417982f981ea0b7c17642f385e603a217bc00d05eb10bc11242f38c860ba647882d6842b01140c880e9048a06ec1278265042a038417980d909c60ba2179c0e904be0704a194215832203a41228215207e097a10ac19101d20914022826503ea042c127821504464eac0c882f301d108560c8821505e7180c9da4215842a1392178c0d901a207020ecc1d900c50bbe3008662806b188401a42ed8c4600d2175c62500690ba6313803485bf134401a42db89aa00d216cc4d700690b56328803483a3074401a42c78ab200d215fc55b00690aae317803481f318ac01a40d98aa600d2002c003000900ce0c28032810b0fac04240578c2e015a060c003042d027e0248580808b027c10f819d008a027c10f8727045603e407482bf006a036421681170f9a0aac322811104be004c12686a904f6030416d42bf885a506c3af82c681f3027c29b821e813f0b5439080f9013e08ac15f80f905aa027c16c42d582fa1cc416a920e857f02ec18e82be81f31c8407c80bb063a0cbc11582bf9e920b5a07cc03501f2004c096d50304bd03e601a82230a8a03e416c40d98f1e0b5a04fc09f01b2413c12f82d529dd027e3978884808b0afc10f809f00de011204fc12d0e561d0c04f412d845604b429b821f085a4dfc0be806f00b904b611580e9025a087c9c7825f2ca2003416f42c7858e0b963c5817c85c704b408b42ab8c7e190c3228035106a097a07cc0f9098a22a430540f9855603e216fc36902f90b6ea24805c85b308acbe882d7801a089216ac429085a4614115425184a2011a06cc2ab0e860362155c697230a55540be40d98e4203e43eb80d90c2a46da153c3bd02c9098e00182d484870644001824684670fac12c419d807646120c3c2450465035e04881ca812b061c04a80d71c99025635e8094830f0aac726858f1e65035e06b858f0d7e3cc205bc2a70259029e03c819681430edc1da81dc811f1fcc0234045812205a201dc00d0076007ca5e9633008a02840ce8243011e1362050d42f07b5023eb19801d08b202840534045865e1c9c0c385de80770cbc393803b008a023c1ad40458a5e0cbc29b8429008a045c768817d0f161a2c13d87270d521a9c3e687cb016e18fc3978fe9230e00d434e819d04c65104a298ed5139100ee197803a85ab02440de42d38122083a168c3eb02b90b3e2a585dd27c90b3604881208597048400f81bc857b0fac0ee42bb8026055c15d83eb03ba4e3c0fd42bb81d2) (q (ReplayFast.packedGroup 6 0x181c0dd880b137608f4acc87f0803704d431c8117003a0a1403580e90c8623c408095e9090a01dc0248a2321d5002e01d8239003203340048113022e03ac005801b01fa1aa414280db00d5006e07582390036045c081824c8033003c00c81330791006600c800900520a0c09382ad02ad00a600c80090f86003c0e8880b047a07ac0b38156803300ec004871b0f86006c08b81130052074405280cf00320364175805b0e02551a014c2390226045c004801b00761c6c041805d00b61a5caa38e5f0e5e05b401887c9002b190c0f5400f805a1a5c11c805d001e068c1649540801f00ec0078275085208e4044805d005a006c09381d1084e1c0cbab808c801f00ec0048089047200b400d8029004e066c00780a51a1e0a0c00a81572ab65dba007c02d033608e401d80090112017400d95e50946003c04684230376074414182870c0d0236a5e963301ba3814944400f8842003c2ef40318eba045c3c78165020200c2044c00900360334031802d037e0a0c044961b011a451c3eb8d05098a3d0ca5f8270811b006c0668063005a06fc044961b04721a5c075817f00150226004801b005a08e40668063037e0a0c02e945f2eae10a439787ce805b006c01d811702fa1a2c016827b01c6022400182af084e0744031871b2f5e1a9a044c02d04f6045c0be868b0012006c01d82b3158a06ec0e8806326be1aa43e1871b040611ac15490572a1609da016c17d00360f1c016871b019a018c06a80eb0f16002c16095388017002408b8113001603a2031c02500521a7c031402d878e044c08b802d0071016e0be8089072a4d7c092828500b5022610f82a901ed00b61ca81250e99006e01d8009003e00b400d808d02fa022406482af078d0236004871f019a0234141801f01d615140a480b30fad006e004871f019a0234141801f01d615140a487d7003602ce0868d048037007400d80e6811b02cc98b808d0036030c073c17d22ee0326004801f01d600b408b81130432002c0b440c38012052436887d6816700240a487510fad023623880890012007c016803b055e37e402e408980121c7c00f80eb019a05243eb801b004a2b1419a8753037613148bc403d81220572016c71f01cd00660e880c9158a02cc2134009801208e408b803b00ba011c2f1803c8013003411c80090e3e030c093807305e90026004803b021e073400c95250392048c0668635078e00b412980f280330504004c239022e048c089808d01d6002c00c80890d2e002412a82d727ea011c3978818811b00ec04641458e6205f20a0c03b00ba033408b8251008e05b4075803d0a8a084209dc54502da04ae2368805249e1392031c02b066a05ec38b851900c500b637680e3116e05ec2108717071600b4868851903ca11940314019843e05f400c88c2824f50340ab410f8076071c31a882c818718d401d81d1019a03245628423084e043c1c187070282030c1758df905aa0afc4d782550056049cac341138076044c00180a6821f0744068810f0c7207440648ac522da54f2089c03b01220652081c03b00f2002e006800b0abe1a840a487bb045a01cc07340fd8d121d740bf400b850a1a841de855f007602441f5815d04b611b40f080f702fa01cc02381af22560a54364800b24d903ae14982cc8103190c9d5808105863362073c00303d6039c06d800302ca044c3eb80cd008e32a42a28ac5031653243ba86890d3a22dc2e095dd1c8e42ac13840e7800606ec0f581652a72033206dc0cd01ce036c3eb8112819b074406640db8006093c073821f01d2088c01d81970c86151406d81c3022d039e00180e90446039c0dd953903a1039e01d8059022e000c0748223019a190c2a2852f049e036e00180e9044650dc0e0930511e20b1411240cf8eea232c17540cd8556033c06682db01860bac28f830e819f0ccc21340cd8556032456282b7101600ac365804681930b1c16c82ea814b18e40e880d105d62b1408782d91c71027692c8046807700ec0ad80c9039207348c280dd014a10d404e80cf276e4142052c7212c56434405240c98076071c01d86350416123401d842706a20f1c03980448077032415581d1065e077c212803b0fad03268db819d0192080c0668045091a045c001820f01d656d2066c0c929fa0fec067820e819346140dd842902f1029605288fa8187074415582ec81471cc410b408f84f60c34080408b83b6024c12d407180e2045a032cfad044901860a3852503b9016eaa9821e8087018402184bb1f01010e242848300850146001929b05220cb40b94043822e028c030846b01161bc400f84bb095e016c0288043032a4a04047824880a3016c257806100a212f40328325059223aa02dc117011612bc0308051063e011402d80c9056208ec06140c98c620a2c47b806480b701840288117011612bc18f804500b60c9411d813b01871bc4168408b8146022c0aa408f811e0172045c0a30115016e032805180a2028c241811700c211ac25e801f0976121423984af1d4a226c7be92230a7e039c06480c3019a1a5c06d87730aa215e46879225104e1b74bd1823b00b6085c9798cf305fe079a06dc01f049607940e7804724b208fc7d9928103de414410440cd803e028c03080510976121423984af1d4a032407c80db019a07440d38046819b034425d80f90b060184051801f095e) (ReplayFast.packedGroup 6 0x12c0748017002a003c115938f04be0034112843311e200b4031404b801a020c038804b011a0fac0c78856810701c4025808b010600340538089022e3f94055408d811601d613d83eb00e9012e045853700e2012c0008165048255c40ab408b8056012c0388083076e1c9c9c9831d00ba02dc879811704f604443544089850a1aa438d8110810701c40b2808300d201c4297824e810701c4041852f02da11b4171408380e2020c053801908d6022413d828529aa045a044c3eb029a159400683c103ba4e4c18e871b02223b4417288bc8107020c0448537011601c4053408b80e2022c046852f012609f40b6409380e208ca046c19101ea091431f8670811701c40f5408980e20592041c07102ca00ac0388045009601c40228727076e020c42b805d04f64e4c1d1973a810701c4022807d822a08ca031c63f00c501c60018091008e048403e81bd078e0f2413d810b023a1834038407d80fa011c041830b025259bc00191508107000c048807d077a00fc217878f048e1f3431f80830396000448180df029e46ac1074083a0823ecc0dd82f880fb000c04883bd007e10bc023802b0e4e072c6c9802722961e3c3e58f490e5e0c740bd40578022015a03dc81b05d501e6241809e80d311ac2368d09022d014e115804b801a0af201dc22f044e06da015c19d0023003403c91852c6600ec008832f0e42045c03d9309179609ec025805310fe00ac8db845701fe05f41e4804526be01a203dc079230a52f40724079a30a0cbc8288d2f2c5501de90787cb02fa1d7cb0d92ef0add004605e803b0022025a031c0d90069000600c800080ab088c00182cc8003000429b805480b71d9435440558026015c1de800d000201540c7814703f609140fa852f011501561f580568003000402c80568003003402b80790026015c1de805b03d650ac1f5818f043a0e5402a852d01160d2402385e3077e000202ac0b3011100061de83c5050a045c0b680550126503c03d8001047a0624636405ba856018c1da83bd02ca011c02e811500b5018e1de818f072a09149b6844d037610a403183c504f601d69a0810080c70efc0ff842480b70f1413d8285022e046c763816c80af015c02d801700ae018c001829f02fa0244051874927ea5ebc0ae833b2681018e00b80631b1e0542031c0170f3a1a5c0c1807d01b213f403b405b812202a202bc01700ae016c1d34057802e015c04880fa80af005c009852f02fa000c03a81170d16015c031407582fa045c00186e7139204840ca8cb70379018e09082190419016e0cd95430d1e060c6c8405788721a9c12b82810379005e07a863f05d1004e00b8ff1267e004c02b827b0162054c1e54057802602c408b817d0d16152c354846b04d5004e02b80b102fa016c00680b1002e1e2c001806b00ea0a34031863f0f921cbc00991670a5251ec7a64063801a02c4001801f0f1601ac03a828d085217642a580130f8603e40238c6100fe018ca0887fb2c7e3da2009c0b10026045ca85846b01ee01e203ac0b1022e004c00680170f1617642a587cd0f9618fc397853729fa1c6ca0d80f901c20314a8590212bd206ec07f8e0f08d6412c0bd80f7066a07e2035c2f52b7603d202dc0b10105005e00980b1002e175c961846b022e016c0be806b00060232035c0b1002e4b0c02d817d022e175c235806a80b7005c02d85d9016200342a580c724ea01742a585d9001a016c063811f1d9e005c93a8cf109521e7431895fb2389005e2ec80170f3a12a403a8483043501d602d85d9001a152c00b80c702623b3c9268d7514ca004c00f8075052a144414440758a96003400b805b0bb2031c09880578162017200bc0b100261764006854b02fa005c02b97af0f16045c345909d0d4e11ac080858101f201d405187310432082203ac2b90f92190c1074057802e02c40be805b02161764009800d0a96015c24197990f8601d4044827b2676060434a80a48167076c13f815c81130f1404883b502b901d610f816900ea065a00bc05b0bb202c404497990f86099c00b8046814b360c0234089800602c4009811700b6042c00680890356087ca3081ce811305f408b81250461016e05880130bb2344c8e0811708d6016c001808902fa023634586a9110e06aa044c5d9237203e42a5924b249a299411b851105dd016e058805b008d01de69797a3084d016e2ec80b1238211ac689805b022e05f4035d7af2139016e2ec91c1090a152c9268159025d01661de8038801303d410f8009022e006438e822b001a089401ecf492fa20c7405d4009843e4dfc0be80f50d2e1a84004822b0abe18d426d800d044a41047a497d103760c7439787190052131409d402d83760744820822a80530f3400c822b208206ec014842b0a8200d431f80648053088c00c822b208206ec7a4831d27ea4b74397817d0d2e358c38c8117098a04aa00cc00b0e3a006200ac0150f860064155800d051a1f3417287cd0ebe00a200ac6350556190c00a800305a5005631a8015055500a63e1860505861f3a00dc00301ad00660068019007a00641f983eb047205a200cc00f001a0b8400d8019039d006e005869102260e549a0827b05420a3c1a1831d10ea1c5c71a8d0880330fac054400f80760164005c1130076045c004800f0032033411c800b228e1f5c00d81eb026a56c432181350c72))) (q (q (ReplayFast.packedGroup 6 0x53940004025a19e000200dcfbb000100663db8000802f17f400040159ef20002009cfb50001003e048800d0171002e3da80008013000c0194005804a008c0e24003801a00043da800101220044001800b2c6652f421d83c70792013c00490cf000a14fc00f801b010a539c08e90f71f6a1dc42e94009800200440488009000617f4033804107ea0052005c001001e17f4633801723ba024400880030032004c3ec81d71f6a3de404c87730f7a00d40058e9a8033000c6b983c88027003c00b8011045203c47e0825c801f005c04880090006019cbbe8013001d005e000800301220614033801729ce0c8a00bc001000602440c280670012005c0148001003208f400b8003012206140338fa7001200442df801b036604a463394e7018200ac5478731040241d4721401980320f22014c5fd1c7900660148017001238340018091030a019c7d38011025206a44d08f75000a596400d8e3f0002191463394e701821d0400c82988053000400b80091c1a000c048818500ce004452583c9025226847ba8c6729ce03043a08a8f00331cc47134017803200040018091030a019c0048011047a005c1ea80290b7e06cc0948c6729ce03040158a8f0e62080483a8ede805300a4000402b800641244e140178122005a00cc01100060244004801700020064014c0030122061403385fd04c1006600c8003012206140338fa70012004400d81fd0002000c0088091030a019c7d3801b07aa00244d08f752cb23cec2c78c6729ce03043a082990e623b7a00dca47149617045224019800602440c28fc100cd005e5258015a092291a004c00d0006013400084290006108c21083c901fe5e4400b85fd001217942f8813d03a202b400881050029005e00083c70792013c214842104de108c07f80171c123b4ca918f78802f10a40f940159e76024400540138026042483b818c8027074c9008176802321bc000400faefa0f2a005c0030c8e190c53c4009833e1a0a003cf8100030004043800680030064000800901a203e403c80068013002400b8001002614dc1419503001e3d0a004c00b0002004c0048395002204b40058009072a0044000801307d6540c00a4011800e1cbc9a08a0b1ac5002600380010026002413b400f898a001c39791ac8017001c0008013034a00262a38160800f001c00d8009001e002c4bc805280130024007800b0022000409b80490169003e003800f0852006c2a386470c0e06ec0148003084602440af4029801e10bc0048011001a029c12c816d088a04044be401b801e10bc00080130029003e0038001002650340fb4009807a003400483eb005600dc00340098002003402382391d6a0172003c01900aa002401580070e4e000406880f90026011c0248c6104ca160408f8473001e38d4110832d0e6a130400d40098002012c00080d10052045c00880010026003400c80a7005a07ac0ab816d050a08cc824844512f9001e0088117000e01540188009001a006401c8dc1005a0e5450f942a8013000400982050012061c3384031800e015400080d10053045c000800d008e0064053802d050a00c2003c04500520004009842d007e09a4101878d012259443e5820f02fa1cbcbab8721000d00fe00080d1234611ac08b8721008600fa022c029022e00ac00080d103c607bc8d1888702fa079434b81dd00a20fac02240558002012e068809c8053000407c8669005100fe08886a4807b00640224037851a018200dc01b00a500c62f7972311a6042c235805b078900b600080132c3601aa00dc001002600640ab800d081e0a34a06800d081e10ec1468001002600640ab961b008e006c2f7802d0c7e03848af805e805b0004006828d0026504a00dc0010026055c82381ea803300047d38046802f000400981568023007c000400f81f201ea004c2050c8a0692003c03d03f50006007816b000e00241de8011002e000401583eb00fa0532000c017000e00241de800d07d608cc0538163072a25f41a1825b029a0c7438f80d3000202eca818156802f002400b800d00e9005e00483bd000e08cc004802b0e4200441de811507d60034023805d051a077487d831d017601da008c2a7001301540038243000e003c00b8003003200240088057053e006c0488003032a06643c6943b001a011c01f87cb0b7e0f1c96e872f23b24b1c0be823d22ea497a00dc003001e004414f842908420c7404881952b2a0d0a004c01700060034048803f051a072cbe892dd00123d24397817d04c60c7434b8d632f9e1c6408b87050329006608583c9002f001c00b4015801a09c2003c00d0032001c1de8165001e001c1de8039000e028400d828d005a0fac0ed839502321134b2896d302fa084c00a84db01a61c7c0478081006e053200ac01b000e0ef4050828d005a0facb6981bb27260c74b28817d002a096c02587812c36016401891030272076202cc25b01b20bac262806909bd00263c78009028a1f2a025c7cb0e5e1cc487d817d063a1a5c6b18719290a045a016c00f0036001c1f58059002a02440ae965102fa01bc03980298fae077a00dc2bd000f001c00c801b045500263c787cb0e5e00247a440078472001a004c31d218d001e112800f043e3d2418e842b0446001c03297d10c7e02ec004871f1b81001e00a800f01d2087c21980070052093a007c0710a6e) (ReplayFast.packedGroup 4 0x160475284bd272e00ca010c0130f02004400d800b000a000c0ea80330c8a01fc9cb803b24be108c2ae87cc803b0a6400e8acb16da0fac590401d80562dc2002c00900261dcc00a87bd0036000400c8007004a01fc078801d000a0084290965901da5e2427484c28043226c75292291e4603b200ece93003e15ea002c01b004a001c00c8001000a01fc00180212f1212bc28790eb1efa009c00e915d02861fca010c0010032041400d8025000e00b4010807f0986008c44d8ea5216e00bc0b887f300524d5495f4023804a001c00a87bb002601fc261813f0ee2041a010c019003600543dd80050042001c2118421044e3d1c9d8807f2f19008621d9633297a381415196df05ce0a6a002c0130ee200543dd801b00420014b1994bd1c0a1c4a002c0210012006c000802d000e0094002842108463d1c8ee822700460c4cac1827880470dbc07140218012004c3b880150f76006c0038025015e05d47e640058012006c0008019005a001c0128003004651a4ac180ef210259640028029095a01fc0108316800b000c0d0800502e1008e00d8001005a000c01880230fca000c016800906de0acc1368fcc806349b4004402d8036004c00a8025000e00643b887bb0d625ef487186d6805310ec014402b87d62c92014c2970b362d2404a8ee48003)) (q (ReplayFast.packedGroup 2 0x2c0028025000601fc9cb81b90076489c752801d09ee082c636401d804a004475280bf0196004c2af801b00160014003800300fe06e401d90eb01363e5c86f83ae8027004c3b980150f7a006c005802d000e0094001801f2b221604235801c803f000c0098773002a1ef400d8011001600140128021003e) (ReplayFast.packedGroup 1 0x2000c00b803280030064012800700020014001800d0122003c00481e92906085a004c09100d9001600480130abe00543de801b0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44360 : (runProg 6 (evenMask 217) (s44360,get4 s44360 0) p44360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h89 h94 h96 h100 h104 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s44360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z691,Z5023,Z691,Z691⟩,⟨(R u28 Z1409 28),Z5804,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z7179,Z2295,Z2295⟩⟩,⟨⟨Z188,Z3986,Z188,Z188⟩,⟨Z877,Z5163,Z877,Z877⟩,⟨(R u100 Z1751 100),Z6218,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u104 Z2497 104),Z7392,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4703,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z987 28),Z5338,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2748 117),(R Z7685 u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u28 Z554 28),Z4853,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z6894,Z2183,Z2183⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3471,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),Z5064,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5840,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),Z7223,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z291,Z4150,Z291,Z291⟩,⟨Z906,Z5193,Z906,Z906⟩,⟨(R u100 Z1793 100),Z6350,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z7454,Z2560,Z2560⟩⟩,⟨⟨Z472,Z4753,Z472,Z472⟩,⟨(R Z1046 u53 53),Z5384,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6761,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7780 u116 116),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z577,Z4877,Z577,Z577⟩,⟨Z1220,Z5557,Z1220,Z1220⟩,⟨Z2222,Z6928,Z2222,Z2222⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3547,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z771,Z5088,Z771,Z771⟩,⟨(R (R Z1604 u96 96) u127 127),Z5998,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2402,(R Z7263 u116 116),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z321 71),Z4294,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z941,Z5266,Z941,Z941⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6478,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2623,(R Z7562 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z490,Z4779,Z490,Z490⟩,⟨Z1088,Z5409,Z1088,Z1088⟩,⟨Z2083,Z6811,Z2083,Z2083⟩,(R Z2876 u127 127)⟩,⟨⟨Z615,Z4907,Z615,Z615⟩,⟨(R u28 Z1291 28),Z5744,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2243,(R Z6990 u116 116),Z2243,Z2243⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3729,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z810 u96 96),Z5113,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1700 65),Z6106,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2450 u127 127),Z7299,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z970,Z5304,Z970,Z970⟩,⟨(R (R (R Z1946 u40 40) u46 46) u166 166),(R Z6646 u116 116),(R (R (R Z1946 u40 40) u46 46) u166 166),(R (R (R Z1946 u40 40) u46 46) u166 166)⟩,⟨Z2665,(R Z7610 u116 116),Z2665,Z2665⟩⟩,⟨⟨Z531,Z4803,Z531,Z531⟩,⟨(R Z1128 u94 94),Z5466,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2138,Z6855,Z2138,Z2138⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z650 u69 69),Z4944,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5772,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2274,Z7073,Z2274,Z2274⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z701 u94 94),Z5034,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5814,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7190,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z887,Z5169,Z887,Z887⟩,⟨Z1755,Z6238,Z1755,Z1755⟩,⟨Z2507,Z7414,Z2507,Z2507⟩⟩,⟨⟨(R Z436 u89 89),Z4735,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z997,Z5367,Z997,Z997⟩,⟨(R u7 Z1996 7),Z6737,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),(R Z7703 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u28 Z558 28),Z4861,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,(R Z6899 u116 116),Z2188,Z2188⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z736 71),Z5071,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5850,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z7229,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4171,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z910,Z5201,Z910,Z910⟩,⟨(R u100 Z1799 100),Z6378,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7460,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z478,Z4759,Z478,Z478⟩,⟨(R u117 Z1053 117),Z5390,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6775,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u126 Z2815 126),(R Z7792 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z585,Z4884,Z585,Z585⟩,⟨(R Z1229 u96 96),Z5579,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,Z6943,Z2230,Z2230⟩,(R u28 Z3081 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3587,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,Z5094,Z780,Z780⟩,⟨(R u32 Z1614 32),(R Z6022 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u63 Z2415 63),Z7275,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z947,Z5275,Z947,Z947⟩,⟨(R Z1897 u53 53),Z6570,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2651,Z7579,Z2651,Z2651⟩⟩,⟨⟨Z503,Z4785,Z503,Z503⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5422,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2099 57),Z6817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z628,Z4916,Z628,Z628⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5754,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2249,(R Z7007 u116 116),Z2249,Z2249⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z162,Z3795,Z162,Z162⟩,⟨(R u1 Z819 1),Z5146,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1706,Z6122,Z1706,Z1706⟩,⟨Z2454,Z7304,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z365 71),Z4603,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z975 28),Z5317,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1951 104),(R Z6694 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2671,Z7627,Z2671,Z2671⟩⟩,⟨⟨Z540,Z4807,Z540,Z540⟩,⟨(R u7 Z1137 7),Z5471,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6878,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z654,Z4950,Z654,Z654⟩,⟨(R Z1393 u89 89),Z5780,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2278,Z7103,Z2278,Z2278⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3428,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z705,Z5042,Z705,Z705⟩,⟨Z1459,Z5821,Z1459,Z1459⟩,⟨Z2326,Z7195,Z2326,Z2326⟩⟩,⟨⟨Z265,Z4042,Z265,Z265⟩,⟨Z895,Z5175,Z895,Z895⟩,⟨Z1763,(R Z6286 u116 116),Z1763,Z1763⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7423,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z453,Z4743,Z453,Z453⟩,⟨(R Z1017 u92 92),Z5373,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6748,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7716 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u28 Z562 28),Z4866,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1195,Z5506,Z1195,Z1195⟩,⟨Z2198,Z6910,Z2198,Z2198⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z745 71),Z5078,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5866,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u126 Z2386 126),Z7242,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4183,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z914,Z5208,Z914,Z914⟩,⟨(R u100 Z1846 100),Z6398,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2607 u116 116),Z7485,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z482,Z4763,Z482,Z482⟩,⟨(R u117 Z1062 117),Z5395,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6782,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u63 Z2830 63),(R Z7828 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z594,Z4891,Z594,Z594⟩,⟨(R Z1233 u96 96),Z5718,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,Z6960,Z2235,Z2235⟩,(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z795,Z5099,Z795,Z795⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z7287,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4362,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z954,Z5283,Z954,Z954⟩,⟨(R u117 Z1905 117),(R Z6594 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2657,(R Z7586 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z518,Z4791,Z518,Z518⟩,⟨Z1108,Z5426,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6835,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u104 Z2912 104)⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨(R u28 Z1346 28),Z5759,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2258,Z7038,Z2258,Z2258⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3823,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u65 Z847 65),Z5152,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1739 100),Z6154,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7337,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4631,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u28 Z979 28),Z5321,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1955,Z6713,Z1955,Z1955⟩,⟨Z2679,Z7631,Z2679,Z2679⟩⟩,⟨⟨Z545,Z4816,Z545,Z545⟩,⟨(R u7 Z1145 7),Z5478,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6885,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u121 Z2955 121)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4961,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1398 28),Z5791,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2282 100),(R Z7126 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z714 7),Z5054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5829,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z7200 u116 116),Z2334,Z2334⟩⟩,⟨⟨Z270,Z4103,Z270,Z270⟩,⟨Z902,Z5181,Z902,Z902⟩,⟨(R Z1789 u36 36),Z6322,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2547 121),Z7440,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z461,Z4748,Z461,Z461⟩,⟨(R (R Z1021 u92 92) u116 116),Z5379,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z6755,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7730 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4871,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1205,Z5546,Z1205,Z1205⟩,⟨(R Z2213 u171 171),Z6918,(R Z2213 u171 171),(R Z2213 u171 171)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z751 71),Z5082,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),Z5974,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2393 126),Z7257,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4278,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z926,Z5220,Z926,Z926⟩,⟨(R u100 Z1853 100),Z6434,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2612 u116 116),(R Z7510 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨Z1076,Z5401,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6791 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u117 Z2855 117),(R Z7849 u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z598 u92 92),Z4901,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u57 Z1248 57),Z5736,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2239,Z6978,Z2239,Z2239⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z805 u96 96),Z5106,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u65 Z1692 65),Z6070,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2438,Z7293,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z337 7),Z4562,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z966,Z5292,Z966,Z966⟩,⟨(R Z1919 u69 69),(R Z6622 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2661 u116 116),Z7601,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z523,Z4796,Z523,Z523⟩,⟨(R Z1123 u94 94),Z5459,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u104 Z2924 104)⟩,⟨⟨Z644,Z4935,Z644,Z644⟩,⟨Z1384,Z5766,Z1384,Z1384⟩,⟨(R u100 Z2270 100),Z7054,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3318⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,⟨(R Z859 u89 89),Z5158,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1744,Z6178,Z1744,Z1744⟩,⟨Z2487,Z7350,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z392 1),Z4675,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z983,Z5330,Z983,Z983⟩,⟨(R u104 Z1965 104),Z6720,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z2689 u36 36),(R Z7658 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z550,Z4821,Z550,Z550⟩,⟨(R u71 Z1158 71),Z5483,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z6889,Z2171,Z2171⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z680,Z5015,Z680,Z680⟩,⟨(R u28 Z1404 28),Z5797,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2286 100),Z7167,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z693,Z5024,Z693,Z693⟩,⟨(R u28 Z1410 28),Z5805,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2310,Z7184,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3990,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z879,Z5165,Z879,Z879⟩,⟨(R u100 Z1752 100),Z6222,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u104 Z2498 104),(R Z7393 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨(R u65 Z424 65),Z4722,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z988 28),Z5363,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1992 7),Z6732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2749 117),Z7698,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z555,Z4854,Z555,Z555⟩,⟨(R u71 Z1169 71),Z5491,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z6895,Z2185,Z2185⟩,(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z723 7),Z5066,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5841,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),Z7224,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z293,Z4154,Z293,Z293⟩,⟨Z907,Z5197,Z907,Z907⟩,⟨(R u100 Z1794 100),Z6366,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2576,Z7457,Z2576,Z2576⟩⟩,⟨⟨Z473,Z4754,Z473,Z473⟩,⟨(R Z1047 u53 53),Z5385,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 Z2058 104),(R Z6762 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z2809 126),Z7781,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z579,Z4878,Z579,Z579⟩,⟨Z1221,Z5570,Z1221,Z1221⟩,⟨Z2223,Z6932,Z2223,Z2223⟩,(R Z3069 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z773,Z5091,Z773,Z773⟩,⟨(R Z1605 u127 127),Z6002,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2404 63),Z7264,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z942,Z5268,Z942,Z942⟩,⟨(R (R u100 Z1868 100) u116 116),Z6502,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2632,Z7563,Z2632,Z2632⟩⟩,⟨⟨Z491,Z4781,Z491,Z491⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5410,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z6814,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2878⟩,⟨⟨Z620,Z4912,Z620,Z620⟩,⟨(R u28 Z1302 28),Z5745,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2245,Z7002,Z2245,Z2245⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,Z5142,Z811,Z811⟩,⟨(R u65 Z1701 65),Z6110,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2451 u127 127),Z7300,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4594,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z972 28),Z5305,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6650,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2667,Z7614,Z2667,Z2667⟩⟩,⟨⟨Z532,Z4804,Z532,Z532⟩,⟨Z1129,Z5467,Z1129,Z1129⟩,⟨Z2140,Z6866,Z2140,Z2140⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z651 u69 69),Z4945,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5774,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2275,Z7078,Z2275,Z2275⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z702 u94 94),Z5036,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 Z1414 28),Z5817,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7191,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,⟨Z891,Z5170,Z891,Z891⟩,⟨Z1756,Z6246,Z1756,Z1756⟩,⟨(R u57 Z2509 57),Z7419,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z440,Z4736,Z440,Z440⟩,⟨Z999,Z5368,Z999,Z999⟩,⟨(R u7 Z1997 7),Z6739,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),Z7704,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z559,Z4862,Z559,Z559⟩,⟨(R u71 Z1175 71),Z5497,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3500,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z739 71),Z5073,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 Z1554 32),Z5854,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2380 126),Z7239,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z297 u69 69),Z4179,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z911,Z5202,Z911,Z911⟩,⟨Z1805,Z6386,Z1805,Z1805⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7472 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z479,Z4760,Z479,Z479⟩,⟨Z1054,Z5391,Z1054,Z1054⟩,⟨(R u104 Z2064 104),Z6776,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z2816 126),Z7793,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z587,Z4886,Z587,Z587⟩,⟨(R Z1230 u96 96),Z5584,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2232,(R Z6944 u116 116),Z2232,Z2232⟩,(R u28 Z3091 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z785,Z5095,Z785,Z785⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6026,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u63 Z2418 63),(R Z7276 u116 116),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z948,Z5278,Z948,Z948⟩,⟨(R u117 Z1900 117),Z6574,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2652,Z7581,Z2652,Z2652⟩⟩,⟨⟨Z514,Z4788,Z514,Z514⟩,⟨Z1103,Z5423,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z6820,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z629,Z4918,Z629,Z629⟩,⟨(R (R Z1340 u92 92) u94 94),Z5755,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2252,Z7031,Z2252,Z2252⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3799,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z823 1),Z5148,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2461,(R Z7305 u116 116),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z366 71),Z4613,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z976,Z5318,Z976,Z976⟩,⟨(R u104 Z1952 104),Z6698,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2673,(R Z7628 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z541,Z4808,Z541,Z541⟩,⟨(R u7 Z1139 7),Z5473,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6879 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u121 Z2949 121)⟩,⟨⟨Z657,Z4952,Z657,Z657⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5781,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u100 Z2279 100),(R Z7105 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3430,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),Z5045,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5823,Z1461,Z1461⟩,⟨Z2328,Z7196,Z2328,Z2328⟩⟩,⟨⟨Z267,Z4058,Z267,Z267⟩,⟨Z897,Z5176,Z897,Z897⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z7425,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z456,Z4744,Z456,Z456⟩,⟨(R (R Z1018 u92 92) u116 116),Z5375,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6749,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7727,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u28 Z563 28),Z4868,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 Z1196 32),Z5540,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2207,Z6914,Z2207,Z2207⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z746 71),Z5079,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1566 63),Z5958,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2388 126),Z7244,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z5211,Z915,Z915⟩,⟨(R u100 Z1848 100),Z6414,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2608 u116 116),(R Z7486 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z483,Z4765,Z483,Z483⟩,⟨(R u117 Z1064 117),Z5397,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 Z2071 104),Z6784,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2848 u53 53),Z7829,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z595 u92 92),Z4892,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1234 u96 96),Z5720,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2236,Z6962,Z2236,Z2236⟩,(R Z3120 u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z797,Z5100,Z797,Z797⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,(R Z7288 u116 116),Z2431,Z2431⟩⟩,⟨⟨Z334,Z4403,Z334,Z334⟩,⟨Z958,Z5286,Z958,Z958⟩,⟨(R u117 Z1909 117),Z6602,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2658,Z7587,Z2658,Z2658⟩⟩,⟨⟨Z519,Z4792,Z519,Z519⟩,⟨Z1109,Z5428,Z1109,Z1109⟩,⟨(R u121 Z2121 121),Z6836,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2913⟩,⟨⟨Z637,Z4927,Z637,Z637⟩,⟨(R u28 Z1347 28),Z5761,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2261,Z7044,Z2261,Z2261⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨Z181,Z3824,Z181,Z181⟩,⟨(R u65 Z849 65),Z5154,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1740 100),Z6158,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),Z7339,(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4654,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z980,Z5322,Z980,Z980⟩,⟨Z1957,Z6715,Z1957,Z1957⟩,⟨Z2681,Z7639,Z2681,Z2681⟩⟩,⟨⟨Z546,Z4817,Z546,Z546⟩,⟨(R u7 Z1146 7),Z5479,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z6886,Z2164,Z2164⟩,(R u121 Z2956 121)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4964,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5793,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u100 Z2283 100),Z7141,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z716 7),Z5057,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5830,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z7201,Z2336,Z2336⟩⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,⟨Z903,Z5184,Z903,Z903⟩,⟨(R Z1790 u36 36),Z6334,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2548 121),Z7441,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z467,Z4749,Z467,Z467⟩,⟨(R (R Z1022 u92 92) u116 116),Z5380,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z6756,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7773,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z573,Z4873,Z573,Z573⟩,⟨Z1209,Z5549,Z1209,Z1209⟩,⟨Z2217,Z6920,Z2217,Z2217⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z754,Z5083,Z754,Z754⟩,⟨(R (R Z1601 u96 96) u127 127),Z5978,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z7258,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4285,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z935,Z5229,Z935,Z935⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6442 u116 116),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2613,Z7518,Z2613,Z2613⟩⟩,⟨⟨Z487,Z4775,Z487,Z487⟩,⟨Z1077,Z5403,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6806,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2858,(R Z7852 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z599,Z4904,Z599,Z599⟩,⟨Z1256,Z5738,Z1256,Z1256⟩,⟨Z2240,(R Z6980 u116 116),Z2240,Z2240⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z807 u96 96),Z5108,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u65 Z1694 65),Z6078,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z7294,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z339 7),Z4566,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z967,Z5296,Z967,Z967⟩,⟨Z1924,Z6626,Z1924,Z1924⟩,⟨(R Z2662 u116 116),Z7602,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z525,Z4797,Z525,Z525⟩,⟨(R Z1124 u94 94),Z5462,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2926 u116 116)⟩,⟨⟨(R Z646 u69 69),Z4937,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1385,Z5768,Z1385,Z1385⟩,⟨Z2271,Z7059,Z2271,Z2271⟩,Z3319⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3868,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z864,Z5159,Z864,Z864⟩,⟨Z1746,Z6186,Z1746,Z1746⟩,⟨(R u104 Z2489 104),Z7366,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z984 28),Z5333,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u104 Z1966 104),Z6722,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2690 u36 36),Z7663,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z551,Z4824,Z551,Z551⟩,⟨(R u71 Z1161 71),Z5485,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z6890,Z2175,Z2175⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z683,Z5016,Z683,Z683⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5799,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2287,(R Z7168 u116 116),Z2287,Z2287⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z696,Z5027,Z696,Z696⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5808,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7187,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z882,Z5166,Z882,Z882⟩,⟨(R u100 Z1753 100),(R Z6226 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u104 Z2500 104),Z7400,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4733,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z989,Z5364,Z989,Z989⟩,⟨(R u7 Z1993 7),Z6733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2752 117),Z7701,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u28 Z556 28),Z4857,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,Z6897,Z2186,Z2186⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z725 7),Z5067,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5844,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z7225 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R Z294 u69 69),Z4162,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z908,Z5198,Z908,Z908⟩,⟨(R u100 Z1796 100),Z6370,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7458,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z476,Z4757,Z476,Z476⟩,⟨(R Z1049 u53 53),Z5387,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2059 104),Z6764,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z2812 126),Z7783,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z581,Z4881,Z581,Z581⟩,⟨Z1224,Z5575,Z1224,Z1224⟩,⟨Z2225,Z6937,Z2225,Z2225⟩,Z3071⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z774 32),Z5092,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6014,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2407 63),Z7272,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4306,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z943,Z5270,Z943,Z943⟩,⟨Z1871,Z6506,Z1871,Z1871⟩,⟨(R Z2634 u179 179),Z7569,(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z492,Z4782,Z492,Z492⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5415,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2885⟩,⟨⟨Z625,Z4914,Z625,Z625⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),Z5750,(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨Z2246,Z7005,Z2246,Z2246⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3793,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),Z5143,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6114,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2452 u127 127),Z7301,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4598,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z973,Z5310,Z973,Z973⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6666 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2668,Z7615,Z2668,Z2668⟩⟩,⟨⟨Z535,Z4805,Z535,Z535⟩,⟨(R u7 Z1132 7),Z5468,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,(R Z6867 u116 116),Z2145,Z2145⟩,(R u57 Z2946 57)⟩,⟨⟨Z652,Z4946,Z652,Z652⟩,⟨(R (R Z1390 u89 89) u92 92),Z5776,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 Z2276 100),Z7091,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z703 u94 94),Z5037,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1418 28),Z5818,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2323,Z7193,Z2323,Z2323⟩⟩,⟨⟨Z262,Z4030,Z262,Z262⟩,⟨Z892,Z5172,Z892,Z892⟩,⟨Z1757,Z6262,Z1757,Z1757⟩,⟨(R u57 Z2515 57),Z7420,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z450,Z4741,Z450,Z450⟩,⟨Z1002,Z5370,Z1002,Z1002⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6744,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u117 Z2761 117),Z7708,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u28 Z560 28),Z4863,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨Z2194,Z6902,Z2194,Z2194⟩,(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨⟨Z35,Z3501,Z35,Z35⟩,⟨(R u71 Z740 71),Z5074,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5855,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2382 126),Z7240,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R Z298 u69 69),Z4181,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z912,Z5203,Z912,Z912⟩,⟨Z1817,Z6390,Z1817,Z1817⟩,⟨Z2596,Z7483,Z2596,Z2596⟩⟩,⟨⟨Z480,Z4761,Z480,Z480⟩,⟨(R u117 Z1056 117),Z5392,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6777 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u126 Z2818 126),(R Z7796 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z590,Z4887,Z590,Z590⟩,⟨Z1231,Z5712,Z1231,Z1231⟩,⟨Z2233,Z6955,Z2233,Z2233⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z788,Z5096,Z788,Z788⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6030,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u63 Z2420 63),Z7277,(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4350,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z950,Z5279,Z950,Z950⟩,⟨Z1902,Z6586,Z1902,Z1902⟩,⟨Z2655,Z7584,Z2655,Z2655⟩⟩,⟨⟨Z515,Z4789,Z515,Z515⟩,⟨Z1105,Z5424,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6830,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z631,Z4919,Z631,Z631⟩,⟨Z1341,Z5756,Z1341,Z1341⟩,⟨Z2254,(R Z7032 u116 116),Z2254,Z2254⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3800,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u65 Z840 65),Z5150,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,Z6138,Z1729,Z1729⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7323,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4614,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z977,Z5319,Z977,Z977⟩,⟨(R u104 Z1953 104),(R Z6702 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2675,Z7629,Z2675,Z2675⟩⟩,⟨⟨Z543,Z4810,Z543,Z543⟩,⟨(R u7 Z1141 7),Z5475,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6881 u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,(R u121 Z2951 121)⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨(R u28 Z1396 28),Z5786,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2280,Z7114,Z2280,Z2280⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z710 7),Z5048,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5825,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2330,Z7198,Z2330,Z2330⟩⟩,⟨⟨Z268,Z4062,Z268,Z268⟩,⟨Z899,Z5178,Z899,Z899⟩,⟨(R Z1787 u36 36),Z6302,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2542 121),Z7435,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z459,Z4745,Z459,Z459⟩,⟨(R Z1019 u116 116),Z5376,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7728 u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z564,Z4869,Z564,Z564⟩,⟨(R u32 Z1197 32),Z5542,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2210 u171 171),Z6916,(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z748 71),Z5080,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1590,Z5962,Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z7245,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4246,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z916,Z5214,Z916,Z916⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6418,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2610 u116 116),(R Z7488 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z484,Z4766,Z484,Z484⟩,⟨(R u117 Z1067 117),Z5398,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 Z2072 104),Z6789,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2852 117),(R Z7830 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z596 u92 92),Z4895,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u57 Z1239 57),Z5723,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2237,(R Z6969 u116 116),Z2237,Z2237⟩,(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨⟨Z87,Z3647,Z87,Z87⟩,⟨Z799,Z5104,Z799,Z799⟩,⟨(R u1 Z1672 1),Z6058,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z7289,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z335 7),Z4535,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z961,Z5287,Z961,Z961⟩,⟨(R u117 Z1911 117),Z6614,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2659,Z7597,Z2659,Z2659⟩⟩,⟨⟨Z520,Z4793,Z520,Z520⟩,⟨Z1114,Z5429,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R Z6837 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u104 Z2914 104)⟩,⟨⟨Z638,Z4931,Z638,Z638⟩,⟨(R u28 Z1349 28),Z5762,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2264 u36 36),Z7049,(R Z2264 u36 36),(R Z2264 u36 36)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3825,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z853 65),Z5155,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1741 100),Z6166,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7341 u116 116),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z387,Z4655,Z387,Z387⟩,⟨(R u28 Z981 28),Z5324,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1961 104),Z6716,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2684,(R Z7641 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z548,Z4819,Z548,Z548⟩,⟨(R u7 Z1148 7),Z5481,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z6887,Z2166,Z2166⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5012,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5794,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2284,Z7142,Z2284,Z2284⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z719 7),Z5058,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1473 u61 61) u157 157),Z5835,(R (R Z1473 u61 61) u157 157),(R (R Z1473 u61 61) u157 157)⟩,⟨Z2339,Z7218,Z2339,Z2339⟩⟩,⟨⟨Z287,Z4126,Z287,Z287⟩,⟨Z904,Z5185,Z904,Z904⟩,⟨Z1791,Z6338,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7442 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z469,Z4751,Z469,Z469⟩,⟨Z1023,Z5382,Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6757,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7778,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z574,Z4874,Z574,Z574⟩,⟨Z1212,Z5553,Z1212,Z1212⟩,⟨Z2219,Z6923,Z2219,Z2219⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z758,Z5085,Z758,Z758⟩,⟨(R (R Z1602 u96 96) u127 127),Z5986,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2396,Z7261,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z319 71),Z4286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z938,Z5233,Z938,Z938⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6446,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2619,(R Z7520 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z488,Z4777,Z488,Z488⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨(R u104 Z2076 104),Z6807,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u117 Z2863 117)⟩,⟨⟨Z606,Z4905,Z606,Z606⟩,⟨Z1288,Z5740,Z1288,Z1288⟩,⟨Z2241,Z6983,Z2241,Z2241⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3665,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z808 u96 96),Z5109,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),Z6086,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2448 u127 127),Z7296,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4571,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z968,Z5298,Z968,Z968⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,⟨(R Z2663 u116 116),(R Z7603 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z526,Z4799,Z526,Z526⟩,⟨(R Z1126 u94 94),Z5464,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2131,Z6853,Z2131,Z2131⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z647 u69 69),Z4942,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1386,Z5769,Z1386,Z1386⟩,⟨Z2272,Z7064,Z2272,Z2272⟩,Z3322⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3955,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z873,Z5160,Z873,Z873⟩,⟨(R u100 Z1749 100),Z6202,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u104 Z2491 104),Z7367,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨(R u65 Z415 65),Z4699,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z985 28),Z5334,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1975,Z6727,Z1975,Z1975⟩,⟨(R Z2691 u36 36),(R Z7683 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u28 Z552 28),Z4849,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z6892,Z2177,Z2177⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z685,Z5019,Z685,Z685⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5800,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u100 Z2288 100),Z7173,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z699 u94 94),Z5031,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5809,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7189,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4014,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z885,Z5167,Z885,Z885⟩,⟨(R u100 Z1754 100),Z6234,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2503,Z7412,Z2503,Z2503⟩⟩,⟨⟨(R u65 Z431 65),Z4734,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z990 28),Z5366,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1995 7),Z6735,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),Z7702,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z557,Z4859,Z557,Z557⟩,⟨(R u71 Z1172 71),Z5494,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z6898,Z2187,Z2187⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z733 71),Z5068,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5845,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7226,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z295 u69 69),Z4170,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z909,Z5199,Z909,Z909⟩,⟨(R u100 Z1797 100),Z6374,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7459 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z477,Z4758,Z477,Z477⟩,⟨Z1051,Z5388,Z1051,Z1051⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6772,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u126 Z2813 126),Z7791,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z583,Z4883,Z583,Z583⟩,⟨Z1227,Z5578,Z1227,Z1227⟩,⟨Z2226,Z6942,Z2226,Z2226⟩,(R u28 Z3080 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z777 32),Z5093,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6018,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2413 63),Z7274,(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4330,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z945,Z5272,Z945,Z945⟩,⟨Z1893,Z6518,Z1893,Z1893⟩,⟨(R Z2635 u179 179),(R Z7576 u116 116),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z493,Z4784,Z493,Z493⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5421,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2095 57),(R Z6816 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨Z626,Z4915,Z626,Z626⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5753,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2248,Z7006,Z2248,Z2248⟩,(R u63 Z3231 63)⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨(R u1 Z817 1),Z5145,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6118,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2453 u127 127),Z7303,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4602,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z974,Z5316,Z974,Z974⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6690,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z2670,(R Z7616 u116 116),Z2670,Z2670⟩⟩,⟨⟨Z538,Z4806,Z538,Z538⟩,⟨(R u7 Z1135 7),Z5470,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6868,Z2151,Z2151⟩,(R u57 Z2947 57)⟩,⟨⟨Z653,Z4947,Z653,Z653⟩,⟨(R (R Z1391 u89 89) u92 92),Z5777,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u100 Z2277 100),Z7096,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z704 u94 94),Z5040,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1447,Z5820,Z1447,Z1447⟩,⟨Z2325,Z7194,Z2325,Z2325⟩⟩,⟨⟨Z263,Z4031,Z263,Z263⟩,⟨Z894,Z5173,Z894,Z894⟩,⟨Z1758,Z6278,Z1758,Z1758⟩,⟨(R u121 Z2535 121),(R Z7421 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z452,Z4742,Z452,Z452⟩,⟨Z1008,Z5371,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6746 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u117 Z2764 117),Z7714,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z561,Z4865,Z561,Z561⟩,⟨(R u32 Z1193 32),Z5501,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2196,Z6906,Z2196,Z2196⟩,(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z742 71),Z5077,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5860,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u126 Z2384 126),Z7241,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4182,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z913,Z5206,Z913,Z913⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6394 u116 116),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2605,(R Z7484 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z481,Z4762,Z481,Z481⟩,⟨(R u117 Z1058 117),Z5394,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6780,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨Z2825,Z7827,Z2825,Z2825⟩⟩,⟨⟨(R Z593 u92 92),Z4889,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1232 u96 96),Z5714,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2234,(R Z6957 u116 116),Z2234,Z2234⟩,(R Z3118 u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z791,Z5097,Z791,Z791⟩,⟨Z1659,Z6034,Z1659,Z1659⟩,⟨Z2428,Z7280,Z2428,Z2428⟩⟩,⟨⟨(R u71 Z332 71),Z4351,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z952,Z5280,Z952,Z952⟩,⟨(R u117 Z1903 117),Z6590,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z7585,Z2656,Z2656⟩⟩,⟨⟨Z517,Z4790,Z517,Z517⟩,⟨Z1106,Z5425,Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2908⟩,⟨⟨Z632,Z4921,Z632,Z632⟩,⟨(R u28 Z1342 28),Z5758,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2255,Z7033,Z2255,Z2255⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3818,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u65 Z843 65),Z5151,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1736 u36 36),Z6146,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7330 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 Z368 71),Z4615,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z978 28),Z5320,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u104 Z1954 104),(R Z6710 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2677,(R Z7630 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z544,Z4811,Z544,Z544⟩,⟨(R u7 Z1143 7),Z5476,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6884,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u121 Z2952 121)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4958,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1397 28),Z5790,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,Z7124,Z2281,Z2281⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z713 7),Z5049,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5826,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2332,Z7199,Z2332,Z2332⟩⟩,⟨⟨Z269,Z4086,Z269,Z269⟩,⟨Z901,Z5180,Z901,Z901⟩,⟨(R Z1788 u36 36),Z6318,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7437,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z460,Z4746,Z460,Z460⟩,⟨(R (R Z1020 u92 92) u116 116),Z5377,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7729,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4870,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1200 32),Z5545,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2212 u171 171),Z6917,(R Z2212 u171 171),(R Z2212 u171 171)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z749 71),Z5081,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1591,Z5970,Z1591,Z1591⟩,⟨(R u126 Z2391 126),(R Z7246 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4254,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z917,Z5216,Z917,Z917⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6422,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2611,Z7508,Z2611,Z2611⟩⟩,⟨⟨Z485,Z4768,Z485,Z485⟩,⟨(R Z1070 u69 69),Z5400,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6790,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u117 Z2854 117),Z7831,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R Z597 u92 92),Z4896,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u57 Z1242 57),Z5735,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z6973,Z2238,Z2238⟩,(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z802,Z5105,Z802,Z802⟩,⟨(R u65 Z1689 65),Z6066,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2434,(R Z7290 u116 116),Z2434,Z2434⟩⟩,⟨⟨(R u7 Z336 7),Z4554,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z964,Z5290,Z964,Z964⟩,⟨(R u117 Z1914 117),Z6618,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2660 u116 116),Z7598,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z522,Z4794,Z522,Z522⟩,⟨Z1115,Z5458,Z1115,Z1115⟩,⟨(R u121 Z2125 121),Z6838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u104 Z2920 104)⟩,⟨⟨Z641,Z4932,Z641,Z641⟩,⟨Z1358,Z5763,Z1358,Z1358⟩,⟨Z2269,Z7050,Z2269,Z2269⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3854,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u65 Z856 65),Z5157,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z6174,Z1743,Z1743⟩,⟨(R u104 Z2485 104),Z7349,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z982,Z5325,Z982,Z982⟩,⟨(R u104 Z1963 104),Z6718,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2687 u36 36),Z7656,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u28 Z549 28),Z4820,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u7 Z1149 7),Z5482,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2167,Z6888,Z2167,Z2167⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z679,Z5014,Z679,Z679⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5796,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u100 Z2285 100),Z7155,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3470,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),Z5063,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z5838,Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z7220,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z290,Z4130,Z290,Z290⟩,⟨Z905,Z5190,Z905,Z905⟩,⟨(R u100 Z1792 100),(R Z6342 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7453,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z470,Z4752,Z470,Z470⟩,⟨Z1044,Z5383,Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z6760,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7779,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z576,Z4876,Z576,Z576⟩,⟨Z1215,Z5556,Z1215,Z1215⟩,⟨Z2220,Z6926,Z2220,Z2220⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3546,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z770 32),Z5086,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5994,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2401,Z7262,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z320 71),Z4290,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z940,Z5263,Z940,Z940⟩,⟨(R u100 Z1859 100),Z6458,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2620,Z7535,Z2620,Z2620⟩⟩,⟨⟨Z489,Z4778,Z489,Z489⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R u104 Z2080 104),Z6809,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u117 Z2864 117)⟩,⟨⟨Z609,Z4906,Z609,Z609⟩,⟨(R u28 Z1290 28),Z5741,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z809 u96 96),Z5112,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1698 65),(R Z6094 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2449,Z7298,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z342 7),Z4582,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z969,Z5301,Z969,Z969⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6642,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R Z2664 u116 116),Z7604,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z529,Z4802,Z529,Z529⟩,⟨(R Z1127 u94 94),Z5465,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2136,(R Z6854 u116 116),Z2136,Z2136⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z649 u69 69),Z4943,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1387,Z5771,Z1387,Z1387⟩,⟨(R u100 Z2273 100),Z7068,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3323⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3978,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z875,Z5162,Z875,Z875⟩,⟨(R u100 Z1750 100),Z6206,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u104 Z2495 104),Z7379,(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z986,Z5335,Z986,Z986⟩,⟨Z1977,(R Z6729 u116 116),Z1977,Z1977⟩,⟨(R Z2692 u36 36),Z7684,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z553,Z4852,Z553,Z553⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z6893,Z2180,Z2180⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z689,Z5022,Z689,Z689⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5802,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2291,Z7177,Z2291,Z2291⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44360 ok44360)
