import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38362 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1572928) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 9150639019429028773972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510599237843) (lf 7969660049559096819724) (lf 121510599237843) (lf 121510599237843)) (node (lf 1728691) (lf 999907981276201030) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322647) (lf 1130534358286712852) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029609626) (lf 7305649324896429572116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227907)) (node (node (lf 15944730714125) (lf 9372062976718496792620) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1130511270018580522) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 8781541976481743814682) (lf 15369789635) (lf 15369789635)) (lf 3424565)) (node (node (lf 94569074278532) (lf 9371981922920320254016) (lf 94569074278532) (lf 94569074278532)) (node (lf 1486237360290619458) (lf 891797393312530440) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 9224444023324234498250) (lf 882806693175001126) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3359083))) (node (node (node (lf 1409359877) (lf 1736788) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 9150639028225121796196) (lf 11879702695) (lf 11879702695)) (node (lf 5973270551) (lf 882782497342226444) (lf 5973270551) (lf 5973270551)) (node (lf 17114800375) (lf 8781541996272953114686) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013707411) (lf 8634085118581622439964) (lf 12013707411) (lf 12013707411)) (node (lf 21072691242) (lf 1130493676758532122) (lf 21072691242) (lf 21072691242)) (node (lf 1008927827197329564) (lf 891813891221798932) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195149)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (node (lf 11953940559313576148996) (lf 138002266783818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 118759604551712) (lf 15369543845) (lf 15369543845)) (lf 3440961)) (node (node (lf 126455515504802) (lf 9371900862525073948744) (lf 126455515504802) (lf 126455515504802)) (node (lf 6376005711) (lf 855775192826560520) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 7969930279830390702118) (lf 69826438324327) (lf 69826438324327)) (lf 3424633))) (node (node (node (lf 4899086345) (lf 126458467762266) (lf 4899086345) (lf 4899086345)) (node (lf 106114751783085) (lf 138001997414408) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 936849886958714892) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 8781650087062056714310) (lf 2089211) (lf 2089211))) (node (node (lf 116558702747794) (lf 8486367059599694495788) (lf 116558702747794) (lf 116558702747794)) (node (lf 96114251527134608588390430) (lf 16845832224) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 7305703369191469744150) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211543)) (node (node (lf 999903581552459926) (lf 8486529194683838267446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736546106405347394) (lf 1130522267282505802) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15503777959) (lf 7969759141945038684196) (lf 15503777959) (lf 15503777959)) (lf 3293515)) (node (node (lf 96218878664867) (lf 128657088397396) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714439) (lf 114361557975048) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 891813893100847152) (lf 140203773485263) (lf 140203773485263)) (lf 3473791))) (node (node (node (lf 647199) (lf 8043555121041219354652) (lf 647199) (lf 647199)) (node (lf 1396180759832092710) (lf 1130507969470382092) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 51133398212635) (lf 7010456383720266088468) (lf 51133398212635) (lf 51133398212635)) (lf 69826438225983)) (node (node (lf 6107144219) (lf 136350985551916) (lf 6107144219) (lf 6107144219)) (node (lf 175926223028272) (lf 1130525563267301412) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 891797393312579610) (lf 123710025179345) (lf 123710025179345)) (lf 3260711)) (node (node (lf 11476983971) (lf 128655746220096) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 765693303332175880) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925227) (lf 8191237164420267802660) (lf 1925227) (lf 1925227)) (lf 3440987)) (node (node (lf 11068532859376786292772) (lf 139653278580836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 972891874627551240) (lf 6107603027) (lf 6107603027)) (node (lf 811091) (lf 8781623053369664536624) (lf 811091) (lf 811091)) (lf 1409068)))) (node (node (node (node (lf 548883) (lf 126456722931776) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 9150593986731289870426) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 6051225687487578062860) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007253) (lf 999910180299456586) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 126454307012636) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 1130494776001740822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 828753600833699860) (lf 6510321755) (lf 6510321755)) (lf 3326211)) (node (node (lf 86322065875085) (lf 8043645207327418089526) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 1130522265135022122) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 891802890870751264) (lf 15772442819) (lf 15772442819)) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 116561655005256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 96760244731912) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224444022773874507946) (lf 972878685722574886) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3260783))) (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (node (lf 12819226795) (lf 137998104625160) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 6125057699778824273932) (lf 6375923735) (lf 6375923735)) (node (lf 17114783927) (lf 8191327250706466537534) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161207443) (lf 9150638988642703196188) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 138001058578458) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 7305766418486741418004) (lf 8523620447) (lf 8523620447)) (lf 3326221)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1130511271360757822) (lf 117111478853765) (lf 117111478853765)) (node (lf 13208400242012121219142) (lf 999903577189629984) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227973)) (node (node (lf 3288653861) (lf 9150593976835685220424) (lf 3288653861) (lf 3288653861)) (node (lf 7449731147) (lf 972868784883023880) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 828759099868315690) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539321))) (node (node (node (lf 1206980094371930116) (lf 126458870415456) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12953460909) (lf 138003608223752) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493385) (lf 6051207677487115059220) (lf 123709622493385) (lf 123709622493385)) (lf 25502253148)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 140200686117039) (lf 138002668584992) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144036915530023070) (lf 891813891356016662) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162395)) (node (node (lf 10625756950164884652048) (lf 9150639002936354357302) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457663258823) (lf 1130534362313244752) (lf 126457663258823) (lf 126457663258823)) (node (lf 9076870067985174806694) (lf 7969786163542802956324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244369)) (node (node (lf 95669055742114) (lf 125358956118106) (lf 95669055742114) (lf 95669055742114)) (node (lf 12396644407632502259728) (lf 882809985133166600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9372022478413690945710) (lf 1071957878195994672) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 105563585773596))) (node (node (node (lf 1433745) (lf 7379517370382741323804) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 1130525561656688652) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955625001034) (lf 7674539170375017906196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 1720444884026638398)) (node (node (lf 87421711769747) (lf 8634058105779951190060) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691421873) (lf 134702523793446) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095056) (lf 7305649328194964455450) (lf 123709958095056) (lf 123709958095056)) (lf 3162411)) (node (node (lf 15235113123) (lf 9150539929242110165056) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 909808493555515400) (lf 119310502125765) (lf 119310502125765)) (node (lf 59930565173291) (lf 7969903257133114802212) (lf 59930565173291) (lf 59930565173291)) (lf 3408225)) (node (node (lf 130304007577771) (lf 136355146301546) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295916739) (lf 5682263784414951669772) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 972881985465417790) (lf 2007267) (lf 2007267)) (lf 128654404042796)))) (node (node (node (node (lf 1335429) (lf 1638472) (lf 1335429) (lf 1335429)) (node (lf 7449485359) (lf 9150621008329054142554) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 7231817308207136849932) (lf 121510330671253) (lf 121510330671253)) (node (lf 991351) (lf 999917876880851032) (lf 991351) (lf 991351))) (node (node (lf 114361021636748) (lf 8043735265026314502172) (lf 114361021636748) (lf 114361021636748)) (node (lf 136902151184567) (lf 1130507970141470742) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 8781397857995132813332) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 103914386137229) (lf 9371810780636921724982) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161600707) (lf 1130507971886301232) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750594628) (lf 101166210138144) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3359035)) (node (node (lf 3691372583) (lf 128656283091016) (lf 3691372583) (lf 3691372583)) (node (lf 119860593516738) (lf 118753161641992) (lf 119860593516738) (lf 119860593516738)) (node (lf 7315693613) (lf 8191210143922015158310) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 16844587016) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557378146326) (lf 7305658327697637818380) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 206716307161176) (lf 8781541999571487998020) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1220629) (lf 7379517379178834346028) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 1130514567479771162) (lf 4362592311) (lf 4362592311)) (node (lf 123710025195727) (lf 7305604289999667413014) (lf 123710025195727) (lf 123710025195727)) (lf 3260687)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 1130522266477199422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911075) (lf 972891874627551264) (lf 16040911075) (lf 16040911075)) (lf 3227975)) (node (node (lf 162730942447652) (lf 9371981927318366765128) (lf 162730942447652) (lf 162730942447652)) (node (lf 14027448523) (lf 882802288551657480) (lf 14027448523) (lf 14027448523)) (node (lf 16040943847) (lf 891813892698193962) (lf 16040943847) (lf 16040943847)) (lf 3391869))) (node (node (node (lf 95118293049477) (lf 126459138850916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388643) (lf 1130485979237498892) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454554312) (lf 7305586274501646270484) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2007229)) (node (node (lf 10604437650) (lf 9150485875051465343020) (lf 10604437650) (lf 10604437650)) (node (lf 864796144030826654) (lf 1130494776941264932) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690018337) (lf 7969849206241004863510) (lf 53332690018337) (lf 53332690018337)) (lf 3178785)) (node (node (lf 1335331) (lf 7822320312737077985344) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 693631310173929480) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 936849888569327652) (lf 2040039) (lf 2040039)) (lf 3391829)) (node (node (lf 128654538793122) (lf 139652607492186) (lf 128654538793122) (lf 128654538793122)) (node (lf 14027448521) (lf 999903577189629960) (lf 14027448521) (lf 14027448521)) (node (lf 16040730801) (lf 7969849220534656024624) (lf 16040730801) (lf 16040730801)) (lf 119857237147676))) (node (node (node (lf 1695919) (lf 9371765730346996776988) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 137998641659924) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350171) (lf 747678904554356756) (lf 122610379350171) (lf 122610379350171)) (lf 1148555360443678942)) (node (node (lf 86871888846994) (lf 8486511174787770613804) (lf 86871888846994) (lf 86871888846994)) (node (lf 106115624304824) (lf 1130514568285077542) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913040483) (lf 7305703371390492999706) (lf 6913040483) (lf 6913040483)) (lf 3309867)) (node (node (lf 6778298403) (lf 9150566950839874437184) (lf 6778298403) (lf 6778298403)) (node (lf 14564270279) (lf 693636807732150280) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 8191327236412815376420) (lf 61030076604459) (lf 61030076604459)) (lf 3375461)) (node (node (lf 130303739125901) (lf 9150566961834990714964) (lf 130303739125901) (lf 130303739125901)) (node (lf 981901281160872082) (lf 6272559594774731063308) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023651) (lf 909834889216999492) (lf 2023651) (lf 2023651)) (lf 109963377180726)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 9150621011627589025888) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 738667307118886924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 7969876249829001691198) (lf 8523800631) (lf 8523800631))) (node (node (lf 5570207763) (lf 9150566931048665137180) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 1130517865746268182) (lf 16644513974) (lf 16644513974)) (node (lf 14832853149) (lf 7969786154746709934100) (lf 14832853149) (lf 14832853149)) (lf 3227913)) (node (node (lf 990895282651873428) (lf 8486403093894271664182) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8338874188302428700867) (lf 1130525564072607792) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 104465953177632) (lf 15369789637) (lf 15369789637)) (lf 3277119)) (node (node (lf 100617059360931) (lf 8265096218100487585864) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053962173398212802) (lf 936838887815544840) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941733) (lf 7674737338654227218470) (lf 1941733) (lf 1941733)) (lf 3506547))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 138000520839176) (lf 4362477615) (lf 4362477615)) (node (lf 8120901717) (lf 855785093665898508) (lf 8120901717) (lf 8120901717)) (node (lf 16712130777) (lf 7969930297422576746566) (lf 16712130777) (lf 16712130777))) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (node (lf 69823350956087) (lf 137999715434528) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 828752501456273430) (lf 140202833862815) (lf 140202833862815)) (lf 3195157)) (node (node (lf 14966579355) (lf 8412724203990356328502) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1130517868967493702) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 7231871364596804927524) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 58827026571307) (lf 119860995244116) (lf 58827026571307) (lf 58827026571307)) (node (lf 13893198023) (lf 104465953177608) (lf 13893198023) (lf 13893198023)) (node (lf 17114718439) (lf 8191327239711350259754) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 94568470151309) (lf 139653412798566) (lf 94568470151309) (lf 94568470151309)) (node (lf 2523156) (lf 1130494775330652172) (lf 2523156) (lf 2523156)) (node (lf 136354476007624) (lf 6125012668180596998164) (lf 136354476007624) (lf 136354476007624)) (lf 1126034063100707004)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 1130507971080994852) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12986944728738600517712) (lf 747682203089240090) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293473)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 675621309442588680) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 7969849213937586257956) (lf 1876169) (lf 1876169)) (lf 3359063)) (node (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 1071964470836232200) (lf 15101206673) (lf 15101206673)) (node (lf 1712305) (lf 7969885249331675054128) (lf 1712305) (lf 1712305)) (lf 128653330300956))) (node (node (node (lf 2214731789) (lf 8043681221830785957916) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1130500273425743892) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 891794094777696276) (lf 122610245001371) (lf 122610245001371)) (lf 3162371)) (node (node (lf 119857371898002) (lf 9150620983040286703660) (lf 119857371898002) (lf 119857371898002)) (node (lf 1597507) (lf 1130534359494672422) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 891813891624452122) (lf 6913024067) (lf 6913024067)) (lf 3211569)) (node (node (lf 827429) (lf 8634085138372831739968) (lf 827429) (lf 827429)) (node (lf 14564335817) (lf 101165136265224) (lf 14564335817) (lf 14564335817)) (node (lf 131407411962059) (lf 828759099599880230) (lf 131407411962059) (lf 131407411962059)) (lf 3359079)) (node (node (lf 103915460010125) (lf 9371954912317672259668) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933972254741) (lf 7231790286609372577804) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 1071964475802632260) (lf 2056403) (lf 2056403)) (lf 125356540198966))))) (node (node (node (node (node (lf 286725) (lf 116561118134336) (lf 286725) (lf 286725)) (node (lf 8707709976289488486540) (lf 9371999948313946046548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 8191020978444014092300) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 1071965575314260038) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957257) (lf 119857237147676) (lf 5435957257) (lf 5435957257)) (node (lf 135801968320663) (lf 1130488178931875862) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 7969732111551181389844) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3252619)) (node (node (lf 51129237069845) (lf 7379562420672666271798) (lf 51129237069845) (lf 51129237069845)) (node (lf 5570650179) (lf 1130512369530224682) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 747687700647411744) (lf 15369789603) (lf 15369789603)) (lf 3473717)) (node (node (lf 125355869642914) (lf 9150639008433912496192) (lf 125355869642914) (lf 125355869642914)) (node (lf 1486246156383641666) (lf 972862187813158920) (lf 1486246156383641666) (lf 1486246156383641666)) (node (lf 9224444023324234498218) (lf 891813892429758502) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3441003))) (node (node (node (lf 2483101701) (lf 1785946) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 9150639029324633423974) (lf 12819243183) (lf 12819243183)) (node (lf 6376022087) (lf 891789696731185164) (lf 6376022087) (lf 6376022087)) (node (lf 16712130791) (lf 7969903271426765963326) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 9371954881531346681884) (lf 14161191059) (lf 14161191059)) (node (lf 21072691226) (lf 1130494776270176282) (lf 21072691226) (lf 21072691226)) (node (lf 1826911) (lf 936849887495585812) (lf 1826911) (lf 1826911)) (lf 3244301)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853827) (lf 138002669437008) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 130854232637472) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3522881)) (node (node (lf 126456052375714) (lf 8265123239698251857992) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 882796790993436680) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833871) (lf 8191291208715307974694) (lf 61030076833871) (lf 61030076833871)) (lf 3449251))) (node (node (node (lf 1188989885118226436) (lf 128657491050586) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879702701) (lf 138002265882632) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 972878683977744396) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 8191327257303536304202) (lf 2056427) (lf 2056427))) (node (node (lf 116558232961156) (lf 8633941012189639344172) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372719) (lf 138001460477984) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621479582) (lf 8191147084731138834454) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227927)) (node (node (lf 53328528777233) (lf 8634103147273783115830) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263121064130) (lf 1130525565817438282) (lf 113263121064130) (lf 113263121064130)) (node (lf 131407143526599) (lf 828759099465662500) (lf 131407143526599) (lf 131407143526599)) (lf 3342667)) (node (node (lf 129204361732267) (lf 136353669906516) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040845519) (lf 118759604551688) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 936849889374634032) (lf 140203773485231) (lf 140203773485231)) (lf 3539327))) (node (node (node (lf 647215) (lf 8412490002516081475612) (lf 647215) (lf 647215)) (node (lf 1396180759362191382) (lf 1130512367516958732) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909905995) (lf 7231817312605183361044) (lf 52232909905995) (lf 52232909905995)) (lf 1720444884563640414)) (node (node (lf 6107160603) (lf 139649520484396) (lf 6107160603) (lf 6107160603)) (node (lf 175926223028256) (lf 1130534359360454692) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961617) (lf 936833390257373210) (lf 123709890961617) (lf 123709890961617)) (lf 3309863)) (node (node (lf 12013854883) (lf 136352327729216) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 101165002031112) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030211084387) (lf 7674737337554715590692) (lf 61030211084387) (lf 61030211084387)) (lf 3277151)) (node (node (lf 97318390292645) (lf 128658296356966) (lf 97318390292645) (lf 97318390292645)) (node (lf 745555) (lf 999917870841004040) (lf 745555) (lf 745555)) (node (lf 203417570787410) (lf 882809992917844030) (lf 203417570787410) (lf 203417570787410)) (lf 116559775957036)))) (node (node (node (node (lf 548899) (lf 128655746220096) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 9371954915616207143002) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 6125012663782550487052) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1071967774337515594) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 128653330300956) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 1130496975025029142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241869909) (lf 7010510426915794632724) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 103914386186389) (lf 8486367065097252634678) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 1130525563669954602) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 972867685371379744) (lf 15772442787) (lf 15772442787)) (lf 3408183)) (node (node (lf 125355869642884) (lf 119860189937736) (lf 125355869642884) (lf 125355869642884)) (node (lf 129206509461699) (lf 12348293128) (lf 129206509461699) (lf 129206509461699)) (node (lf 1941613) (lf 999900283486847014) (lf 1941613) (lf 1941613)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1917034) (lf 4630618117) (lf 4630618117)) (node (lf 16040452267) (lf 137998641561608) (lf 16040452267) (lf 16040452267)) (node (lf 7986733079) (lf 828752500785184780) (lf 7986733079) (lf 7986733079)) (node (lf 16577781943) (lf 8781623061066245931070) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 9371999917527620468764) (lf 12013756563) (lf 12013756563)) (node (lf 12684992669) (lf 1130507970409906202) (lf 12684992669) (lf 12684992669)) (node (lf 6510338079) (lf 8191210134026410508308) (lf 6510338079) (lf 6510338079)) (lf 3162383)) (node (node (lf 4228112411) (lf 139650191573046) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 1130512370872401982) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 936857579513495584) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342661)) (node (node (lf 2617548809) (lf 9371954905720602493000) (lf 2617548809) (lf 2617548809)) (node (lf 6375989319) (lf 101166478606344) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 7305703380186586021930) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3187075))) (node (node (node (lf 1206988890464952324) (lf 128657893703776) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 11879686289) (lf 138004682096648) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 6493929535256949604372) (lf 136904298930389) (lf 136904298930389)) (lf 2056429)) (node (node (lf 2080563219) (lf 7822320301741961707564) (lf 2080563219) (lf 2080563219)) (node (lf 140200686117023) (lf 138003205521440) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 936849887629803542) (lf 1843297) (lf 1843297)) (lf 3195163)) (node (node (lf 87046201075363972919820304) (lf 9371999931821271629878) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457663250626) (lf 1130534362850115672) (lf 126457663250626) (lf 126457663250626)) (node (lf 1892581) (lf 855785095276511268) (lf 1892581) (lf 1892581)) (lf 3260753)) (node (node (lf 1053937981860438178) (lf 126458467762266) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1513254010252492816) (lf 891817184522125320) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958125) (lf 7231979457584931782704) (lf 1958125) (lf 1958125)) (lf 109961632350236))) (node (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 1130534357749841932) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 7969687075554907602964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 140204310388959)) (node (node (lf 120407194837147) (lf 9150566939844758159404) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389105) (lf 138001058676774) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062288) (lf 7969732114849716273178) (lf 123709958062288) (lf 123709958062288)) (lf 3195179)) (node (node (lf 8338730055520019054755) (lf 9371900858127027437632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 936830091722391560) (lf 13490512069) (lf 13490512069)) (node (lf 59930564976683) (lf 8191264186018032074788) (lf 59930564976683) (lf 59930564976683)) (lf 3440993)) (node (node (lf 103915460059301) (lf 139653681234026) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 666609712812425228) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 999903583229689918) (lf 2007251) (lf 2007251)) (lf 136350985551916)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (node (lf 3154468903) (lf 9371981937213971415130) (lf 3154468903) (lf 3154468903)) (node (lf 9003002018649834406084) (lf 7305604284502109274124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 1071975470918910040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 9371900838335818137628) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1130511268676403222) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 6494019607249497178132) (lf 6241820701) (lf 6241820701)) (lf 3383707)) (node (node (lf 121506572181645) (lf 109963377180726) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 1130512369932877872) (lf 15235342531) (lf 15235342531)) (node (lf 1603340847750594596) (lf 891803990382395424) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3391803)) (node (node (lf 6912598055) (lf 136352864600136) (lf 6912598055) (lf 6912598055)) (node (lf 128656686538946) (lf 101166075904008) (lf 128656686538946) (lf 128656686538946)) (node (lf 1941739) (lf 7305793449980110340134) (lf 1941739) (lf 1941739)) (lf 3359091))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 137999715434504) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 828755799320117260) (lf 1777753) (lf 1777753)) (node (lf 25233924214) (lf 7969930296323065118788) (lf 25233924214) (lf 25233924214))) (node (node (lf 1946329107) (lf 100067101294636) (lf 1946329107) (lf 1946329107)) (node (lf 4362592303) (lf 1130517866014703642) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862875) (lf 7969687076654419230742) (lf 140202833862875) (lf 140202833862875)) (lf 3293455)) (node (node (lf 6375858207) (lf 9150539923744552026166) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 1130525565012131902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007367) (lf 999917870841004064) (lf 15504007367) (lf 15504007367)) (lf 3342663)) (node (node (lf 162730942447624) (lf 9150639012831959007304) (lf 162730942447624) (lf 162730942447624)) (node (lf 14027448519) (lf 891809487940616200) (lf 14027448519) (lf 14027448519)) (node (lf 17114718443) (lf 972878685991010346) (lf 17114718443) (lf 17114718443)) (lf 3416479))) (node (node (node (lf 774704907479523460) (lf 128658162139236) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 1130488178260787212) (lf 12282388627) (lf 12282388627)) (node (lf 123159866671304) (lf 7674521155976508391444) (lf 123159866671304) (lf 123159866671304)) (lf 1941725)) (node (node (lf 12215050386) (lf 9371846803936382615596) (lf 12215050386) (lf 12215050386)) (node (lf 1144019871287656622) (lf 1130496975964553252) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332689952801) (lf 8191210135125922136086) (lf 53332689952801) (lf 53332689952801)) (lf 3211553)) (node (node (lf 2617548835) (lf 8265042170506912530496) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 76967961526280) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892553) (lf 972878685588357156) (lf 1892553) (lf 1892553)) (lf 3424597)) (node (node (lf 1417261) (lf 125359358771296) (lf 1417261) (lf 1417261)) (node (lf 15101206735) (lf 891820483057057800) (lf 15101206735) (lf 15101206735)) (node (lf 1941713) (lf 8191210149419573297200) (lf 1941713) (lf 1941713)) (lf 123155772080156))) (node (node (node (lf 113261375897744) (lf 105563585773596) (lf 113261375897744) (lf 113261375897744)) (node (lf 135802102669479) (lf 1130493676355878932) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 101165002129428) (lf 121510733439179) (lf 121510733439179)) (lf 1148555360443678910)) (node (node (lf 981871590655615122) (lf 9150593961442522431532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115624304816) (lf 1130517866820010022) (lf 106115624304816) (lf 106115624304816)) (node (lf 7181475939) (lf 7969786158045244817434) (lf 7181475939) (lf 7181475939)) (lf 3326251)) (node (node (lf 368677) (lf 9371927879724791709760) (lf 368677) (lf 368677)) (node (lf 119311039013061) (lf 738672804676943880) (lf 119311039013061) (lf 119311039013061)) (node (lf 58830516477995) (lf 8781623046772594769956) (lf 58830516477995) (lf 58830516477995)) (lf 3391845)) (node (node (lf 103915728511141) (lf 9371927890719907987540) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 6493920523659648335884) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 936856486981271620) (lf 2023635) (lf 2023635)) (lf 1490998)))) (node (node (node (node (lf 106663500726404) (lf 126457259802696) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449468967) (lf 9371981940512506298464) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834291348) (lf 747674506507845644) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 974951) (lf 7674737351848366751806) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 9371927859933582409756) (lf 1812127763) (lf 1812127763)) (node (lf 136352328261814) (lf 1130525562327777302) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 8191147083631627206676) (lf 15101305045) (lf 15101305045)) (lf 3260681)) (node (node (lf 990895282651873420) (lf 9150485880549023481910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 1130534360165761072) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 107764488110112) (lf 15369789605) (lf 15369789605)) (lf 3350935)) (node (node (lf 127005338427555) (lf 8412670170690432434248) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 972867685371379720) (lf 1695823) (lf 1695823)) (node (lf 1941677) (lf 7969885243834116915238) (lf 1941677) (lf 1941677)) (lf 3252619))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (node (lf 4362477613) (lf 16845832200) (lf 4362477613) (lf 4362477613)) (node (lf 6510288969) (lf 882806691430170636) (lf 6510288969) (lf 6510288969)) (node (lf 16712130745) (lf 8781587036667273412678) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 8043645201829859950636) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956079) (lf 137999849668640) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612367) (lf 8191093041535610290198) (lf 140202699612367) (lf 140202699612367)) (lf 3227925)) (node (node (lf 12819095703) (lf 8486511180285328752694) (lf 12819095703) (lf 12819095703)) (node (lf 4899528771) (lf 1130525565549002822) (lf 4899528771) (lf 4899528771)) (node (lf 16040911015) (lf 7305658340891777351716) (lf 16040911015) (lf 16040911015)) (lf 3195211)) (node (node (lf 7181017131) (lf 123159530176596) (lf 7181017131) (lf 7181017131)) (node (lf 14966972619) (lf 107764488110088) (lf 14966972619) (lf 14966972619)) (node (lf 17114718415) (lf 8781623050071129653290) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 94568470126724) (lf 136355146301546) (lf 94568470126724) (lf 94568470126724)) (node (lf 20669825044) (lf 1130496974353940492) (lf 20669825044) (lf 20669825044)) (node (lf 1117015867454554312) (lf 6272586620770541846548) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 2089087)) (node (node (lf 2080612379) (lf 125355869110316) (lf 2080612379) (lf 2080612379)) (node (lf 1144019320927797406) (lf 1130512369127571492) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12986944728738600517664) (lf 101165404782618) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326241)) (node (node (lf 11476967587) (lf 123158187999296) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 693635708220506120) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711983305) (lf 8191210142822503530532) (lf 16711983305) (lf 16711983305)) (lf 3490135)) (node (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1008921229322158224) (lf 936857579513495560) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 130857723101360) (lf 8191246178216592326704) (lf 130857723101360) (lf 130857723101360)) (lf 136349911810076))) (node (node (node (lf 3288473613) (lf 8265042150715703230492) (lf 3288473613) (lf 3288473613)) (node (lf 100617327796375) (lf 1130507970007253012) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 936830091722489876) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)) (node (node (lf 1286173) (lf 9371981911925203976236) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1130500274902138922) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 936849887898239002) (lf 6913024035) (lf 6913024035)) (lf 3309873)) (node (node (lf 6778363941) (lf 9150593972437638709312) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819716) (lf 972859988789870600) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 131407411962027) (lf 7305703377987562766374) (lf 131407411962027) (lf 131407411962027)) (lf 3408231)) (node (node (lf 130303739076749) (lf 9150611997831264501844) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200349672429731908) (lf 7305577262904345001996) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2056371) (lf 909835988728627270) (lf 2056371) (lf 2056371)) (lf 128655075131446))))) (node (node (node (node (node (lf 548869) (lf 123158187999296) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 9372062998708729348180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311307530389) (lf 8781316788803793485836) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 936859785516154954) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 123155772080156) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 137998775877654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 8191093040436098662420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260675)) (node (node (lf 18143888187405) (lf 105565330604086) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644392003) (lf 1130514568553513002) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 792723697592205344) (lf 15772475619) (lf 15772475619)) (lf 3506485)) (node (node (lf 1026915284114751620) (lf 9371999937318829768768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1486246157188972619) (lf 90162369658888) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9224444023324234301610) (lf 909828290939273254) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162479))) (node (node (node (lf 4630585349) (lf 1835104) (lf 4630585349) (lf 4630585349)) (node (lf 16040468655) (lf 9372063008604333998182) (lf 16040468655) (lf 16040468655)) (node (lf 5570617367) (lf 936825693675978764) (lf 5570617367) (lf 5570617367)) (node (lf 16712130743) (lf 7969930293024530235454) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403111059) (lf 9150620974244193681436) (lf 10403111059) (lf 10403111059)) (node (lf 21072527386) (lf 1130496975293464602) (lf 21072527386) (lf 21072527386)) (node (lf 6510338139) (lf 972878684514615316) (lf 6510338139) (lf 6510338139)) (lf 3260685)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 138003608961118) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 936853181466918944) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 126456052433063) (lf 9150566955237920948296) (lf 126456052433063) (lf 126456052433063)) (node (lf 5302214727) (lf 891803990382395400) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 8191327237512327004198) (lf 61030076833839) (lf 61030076833839)) (lf 3473785))) (node (node (node (lf 1155085) (lf 139652607492186) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 138002668584968) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 7969885229540465754124) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 8781623067663315697738) (lf 2056411) (lf 2056411))) (node (node (lf 954848892909928580) (lf 9150449846254446313516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691372703) (lf 138001997414432) (lf 106115691372703) (lf 106115691372703)) (node (lf 9371954918371161129118) (lf 8781442895090918227990) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277079)) (node (node (lf 53330676293661) (lf 9150620988537844842550) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177416278210) (lf 1130534361910591562) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726941383) (lf 7231916400593078714404) (lf 135805726941383) (lf 135805726941383)) (lf 3178833)) (node (node (lf 129204227498147) (lf 139652204838996) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 122058139484168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 972878686393663536) (lf 140203773452495) (lf 140203773452495)) (lf 94568469331996))) (node (node (node (lf 1216014783430770704) (lf 9150359765465805717532) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 105015777091763) (lf 1130514566540247052) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 7305604288900155785236) (lf 52232909840411) (lf 52232909840411)) (lf 1720444884563640382)) (node (node (lf 6107127827) (lf 8265096202707324796972) (lf 6107127827) (lf 6107127827)) (node (lf 175926222913568) (lf 1130496976098770982) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 972862187813208090) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408169)) (node (node (lf 15235080355) (lf 139650862661696) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 855765297221763080) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 61030211084363) (lf 7969885242734605287460) (lf 61030211084363) (lf 61030211084363)) (lf 3318163)) (node (node (lf 103915728511147) (lf 136354877866086) (lf 103915728511147) (lf 103915728511147)) (node (lf 680003) (lf 1071975465952673800) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 891817192172601406) (lf 2023669) (lf 2023669)) (lf 119858310889516)))) (node (node (node (node (lf 1161964990027153412) (lf 136352327729216) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3288719399) (lf 8634103167064992415834) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 828747003226963980) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523817079) (lf 972891881070067792) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 136349911810076) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651826838) (lf 1130500273559961622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869853) (lf 7305658332095684329492) (lf 6241869853) (lf 6241869853)) (lf 3449251)) (node (node (lf 103914386186381) (lf 8633941017687197483062) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 1130534359763107882) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 999889283538255904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424567)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 108856349032456) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742821) (lf 1071957877524906022) (lf 7315742821) (lf 7315742821)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 2031736) (lf 2483200005) (lf 2483200005)) (node (lf 12819226791) (lf 137998775795720) (lf 12819226791) (lf 12819226791)) (node (lf 7986536471) (lf 7969732107153134878732) (lf 7986536471) (lf 7986536471)) (node (lf 1144050661371723958) (lf 7674737355146901635140) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14161240211) (lf 9372062967922403770396) (lf 14161240211) (lf 14161240211)) (node (lf 105565801250972) (lf 1130511268944838682) (lf 105565801250972) (lf 105565801250972)) (node (lf 8523604059) (lf 8191246162823429537812) (lf 8523604059) (lf 8523604059)) (lf 3211535)) (node (node (lf 6375596059) (lf 8265096208204882935862) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404162) (lf 1130514569895690302) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13208400238163494748198) (lf 972886377069330464) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162439)) (node (node (lf 3288653833) (lf 9150611991234194735176) (lf 3288653833) (lf 3288653833)) (node (lf 7449731143) (lf 972870983906312200) (lf 7449731143) (lf 7449731143)) (node (lf 13503584176538181550126) (lf 7969786166841337839658) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3219847))) (node (node (node (lf 86321394720901) (lf 136354475212896) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953460881) (lf 1103463281961631756) (lf 12953460881) (lf 12953460881)) (node (lf 136903762026697) (lf 828744804740546580) (lf 136903762026697) (lf 136903762026697)) (lf 2056413)) (node (node (lf 1252030385236402194) (lf 8265042159511796252716) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 140200551833775) (lf 138003608223776) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051153) (lf 972878684648833046) (lf 53332690051153) (lf 53332690051153)) (lf 3244315)) (node (node (lf 10625756967207516225552) (lf 9372062982216054931510) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1646665) (lf 1130534363252768862) (lf 1646665) (lf 1646665)) (node (lf 16711999717) (lf 882806693040783396) (lf 16711999717) (lf 16711999717)) (lf 3293521)) (node (node (lf 128654538801323) (lf 128657491050586) (lf 128654538801323) (lf 128654538801323)) (node (lf 1513262256791076880) (lf 936853181466918920) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1958097) (lf 7305766433879904206896) (lf 1958097) (lf 1958097)) (lf 1277980))) (node (node (node (lf 1433759) (lf 8412535038512355262492) (lf 1433759) (lf 1433759)) (node (lf 105015777091735) (lf 1130485979774369812) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350227) (lf 8191048004439824875540) (lf 122610379350227) (lf 122610379350227)) (lf 140204310388927)) (node (node (lf 120407060603027) (lf 9371927868729675431980) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 1130507971215212582) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709823844560) (lf 828753601236353050) (lf 123709823844560) (lf 123709823844560)) (lf 3244331)) (node (node (lf 1351717) (lf 8486484164185122619456) (lf 1351717) (lf 1351717)) (node (lf 119311039013063) (lf 972858889278226440) (lf 119311039013063) (lf 119311039013063)) (node (lf 61030076801099) (lf 7969930278730879074340) (lf 61030076801099) (lf 61030076801099)) (lf 3490145)) (node (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 6051198665889813790732) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 1071961177267748926) (lf 2007219) (lf 2007219)) (lf 139649520484396)))) (node (node (node (node (lf 1335443) (lf 119860189937736) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 9150639022727563657306) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 7674539165976971395084) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7305793463174249873470) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 8265123215508996046876) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1130512368188047382) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 7010555462912068419604) (lf 15101305051) (lf 15101305051)) (lf 3178761)) (node (node (lf 846763051944411276) (lf 7822320307239519846454) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 14161633475) (lf 1130514568956166192) (lf 14161633475) (lf 14161633475)) (node (lf 1603336999258325028) (lf 936839987327189024) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440955)) (node (node (lf 6912663591) (lf 139651399532616) (lf 6912663591) (lf 6912663591)) (node (lf 128657491869899) (lf 882795691481792520) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726117) (lf 7674728331454972461094) (lf 15906726117) (lf 15906726117)) (lf 3391859))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 137999849668616) (lf 1450033) (lf 1450033)) (node (lf 6510288981) (lf 7969759128750899150860) (lf 6510288981) (lf 6510288981)) (node (lf 206716307161176) (lf 8781623064364780814404) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5704491029) (lf 9150404810258172526636) (lf 5704491029) (lf 5704491029)) (node (lf 8523358271) (lf 1130525562596212762) (lf 8523358271) (lf 8523358271)) (node (lf 123710025195679) (lf 6125057705276382412822) (lf 123710025195679) (lf 123710025195679)) (lf 3326223)) (node (node (lf 10671579287) (lf 9371900852629469298742) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 1130534361105285182) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504007335) (lf 6494001601647080685604) (lf 15504007335) (lf 15504007335)) (lf 3408201)) (node (node (lf 1400875) (lf 9371999941716876279880) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 936845484885409800) (lf 14966989007) (lf 14966989007)) (node (lf 16040943823) (lf 7969849217236121141290) (lf 16040943823) (lf 16040943823)) (lf 3441021))) (node (node (node (lf 85771571798148) (lf 139653278580836) (lf 85771571798148) (lf 85771571798148)) (node (lf 100067571941522) (lf 137998104789004) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354476007636) (lf 8191029990041315360788) (lf 136354476007636) (lf 136354476007636)) (lf 1941693)) (node (node (lf 12215107735) (lf 116559775957036) (lf 12215107735) (lf 12215107735)) (node (lf 1144019871287656606) (lf 1130500274499485732) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332555735073) (lf 8781541974282720559126) (lf 53332555735073) (lf 53332555735073)) (lf 3244321)) (node (node (lf 2885984291) (lf 9150485886046581620800) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 101164465094664) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999689) (lf 999900283352629284) (lf 16711999689) (lf 16711999689)) (lf 3490133)) (node (node (lf 26941055131685) (lf 126458870415456) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206729) (lf 936856480001851400) (lf 15101206729) (lf 15101206729)) (node (lf 1941681) (lf 7305793455477668479024) (lf 1941681) (lf 1941681)) (lf 125354795368476))) (node (node (node (lf 1187857) (lf 9371810766343270563868) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1130494775867523092) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245066955) (lf 855765297221861396) (lf 122610245066955) (lf 122610245066955)) (lf 1148555360443547838)) (node (node (lf 119857371906203) (lf 9371954890327439704108) (lf 119857371906203) (lf 119857371906203)) (node (lf 106115624272048) (lf 1130522264866586662) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806307) (lf 855785094605422618) (lf 6778806307) (lf 6778806307)) (lf 3440941)) (node (node (lf 6778363941) (lf 8412724209487914467392) (lf 6778363941) (lf 6778363941)) (node (lf 14027399365) (lf 747680004065902600) (lf 14027399365) (lf 14027399365)) (node (lf 13355938164705535475786) (lf 828755801064947750) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3424613)) (node (node (lf 97318390243469) (lf 8634085149367948017748) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995624981) (lf 828743704692031500) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023603) (lf 972885284000301124) (lf 2023603) (lf 2023603)) (lf 116560447045686)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 9150639026026098540640) (lf 7449600047) (lf 7449600047)) (node (lf 6376071239) (lf 101164465258508) (lf 6376071239) (lf 6376071239)) (node (lf 7986798647) (lf 7969885257028256448574) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 8412724189696705167388) (lf 10134659219) (lf 10134659219)) (node (lf 16644571321) (lf 1130534358420930582) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 855785094202769428) (lf 15101304989) (lf 15101304989)) (lf 3326217)) (node (node (lf 990895282651824268) (lf 9371846809433940754486) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55531042054213) (lf 138001461477438) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 108863999754272) (lf 15906676933) (lf 15906676933)) (lf 3375425)) (node (node (lf 127005875298467) (lf 8634031099575349706824) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 999889283538255880) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 8191246172719034187814) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 882795696851353733) (lf 123159932829786) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 3288702993) (lf 138001460477960) (lf 3288702993) (lf 3288702993)) (node (lf 8120967257) (lf 891813890684928012) (lf 8120967257) (lf 8120967257)) (node (lf 16711884985) (lf 8191327255104513048646) (lf 16711884985) (lf 16711884985))) (node (node (lf 85771907383428) (lf 8265006130714777223212) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341879) (lf 138000118136864) (lf 8523341879) (lf 8523341879)) (node (lf 140202699612319) (lf 6494001593950499291158) (lf 140202699612319) (lf 140202699612319)) (lf 3277077)) (node (node (lf 14966579351) (lf 9150593966940080570422) (lf 14966579351) (lf 14966579351)) (node (lf 5302198343) (lf 1130534361642156102) (lf 5302198343) (lf 5302198343)) (node (lf 16577781959) (lf 7969741127546529169444) (lf 16577781959) (lf 16577781959)) (lf 3244363)) (node (node (lf 7181033515) (lf 125358553464916) (lf 7181033515) (lf 7181033515)) (node (lf 16040714443) (lf 108863999754248) (lf 16040714443) (lf 16040714443)) (node (lf 17114718383) (lf 855785096081817648) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 385041) (lf 139653681234026) (lf 385041) (lf 385041)) (node (lf 1499191) (lf 1130500272888872972) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 6493947549655459119124) (lf 1794139) (lf 1794139)) (lf 69826975227967)) (node (node (lf 1946378259) (lf 126455380754476) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 1130514568150859812) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 855768595756744730) (lf 123710025212121) (lf 123710025212121)) (lf 3211559)) (node (node (lf 12013838499) (lf 125357211287616) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 81366008102920) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040009) (lf 7305793448880598712356) (lf 2040009) (lf 2040009)) (lf 3359067)) (node (node (lf 59926672416781) (lf 128658162139236) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728595) (lf 972886377069330440) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8781541988576371720240) (lf 974947) (lf 974947)) (lf 139648446742556))) (node (node (node (lf 5435957261) (lf 9150485866255372320796) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 1130514567077117972) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 972858889278324756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195139)) (node (node (lf 18143888236565) (lf 9150638997438796218412) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 138001058709546) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 972878684917268506) (lf 15504023779) (lf 15504023779)) (lf 3375413)) (node (node (lf 125905692565667) (lf 8634103152771341254720) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 84664543035400) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 7969786164642314584102) (lf 131407411765419) (lf 131407411765419)) (lf 3424615)) (node (node (lf 6936768500368374268044) (lf 9150621005030519259220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544200349672429731860) (lf 7453151215494289850380) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1859795) (lf 936857586492899398) (lf 1859795) (lf 1859795)) (lf 139650191573046))))) (node (node (node (node (node (lf 286739) (lf 125357211287616) (lf 286739) (lf 286739)) (node (lf 8707709976289488437388) (lf 8634085152666482901082) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121510330785989) (lf 828744804203675660) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007269) (lf 972888582535184458) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 125354795368476) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1130493676490096662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 6494001592850987663380) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 51129505521677) (lf 7822284278442500816950) (lf 51129505521677) (lf 51129505521677)) (node (lf 13356277955) (lf 1130517867088445482) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 101166075904032) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 125355399856260) (lf 9372062987713613070400) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519692063694914) (lf 91262015504392) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224435015574619766954) (lf 936849888703545382) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3244399))) (node (node (node (lf 1409392645) (lf 1867876) (lf 1409392645) (lf 1409392645)) (node (lf 11745452199) (lf 9372063010803357253738) (lf 11745452199) (lf 11745452199)) (node (lf 7986733127) (lf 972854491231813644) (lf 7986733127) (lf 7986733127)) (node (lf 17114783975) (lf 8191291221909447508030) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013723795) (lf 9371981903129110954012) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 1130500273828397082) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 999900282278887444) (lf 69825498701915) (lf 69825498701915)) (lf 3293453)) (node (node (lf 6375612447) (lf 128655075131446) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 138004682702958) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808136231) (lf 972881979022753824) (lf 61029808136231) (lf 61029808136231)) (lf 3195205)) (node (node (lf 1035927981531652258) (lf 9371927884122838220872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6375989323) (lf 936839987327189000) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 8781623047872106397734) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 9887652997286160605188) (lf 125359358771296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 106114751766673) (lf 138003205521416) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 5682272796012252938260) (lf 66526963769417) (lf 66526963769417)) (lf 893021)) (node (node (lf 116558702747780) (lf 9371810775139363586092) (lf 116558702747780) (lf 116558702747780)) (node (lf 140200686117047) (lf 138002265882656) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621381278) (lf 855785094336987158) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3326231)) (node (node (lf 10625612834976808796176) (lf 9371981917422762115126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457260597442) (lf 1130525566220091472) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407143297191) (lf 7305703376888051138596) (lf 131407143297191) (lf 131407143297191)) (lf 3211601)) (node (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 130854232637448) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 999900284157935664) (lf 140203773452463) (lf 140203773452463)) (lf 100066027552796))) (node (node (node (lf 1302673) (lf 7084369465202851627036) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 1130517865075179532) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 7453178241490100633620) (lf 50033349713947) (lf 50033349713947)) (lf 1720444884563509310)) (node (node (lf 10404368998033204142098) (lf 9150539918246993887276) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115691421881) (lf 1130500274633703462) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958095064) (lf 828752501724708890) (lf 123709958095064) (lf 123709958095064)) (lf 3457321)) (node (node (lf 12013887651) (lf 8265096213702441074752) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 891794094777597960) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030211084331) (lf 8191246171619522560036) (lf 61030211084331) (lf 61030211084331)) (lf 3375457)) (node (node (lf 97318390292621) (lf 139653412798566) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 5534689831825006821388) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 936853188446388286) (lf 2056437) (lf 2056437)) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (node (lf 4228259887) (lf 8634112174264247173210) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 7010456379322219577356) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 999913478834339920) (lf 8121147495) (lf 8121147495))) (node (node (lf 14027202705) (lf 139648446742556) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 138001058545686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 8191102047635353419796) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 121506572230797) (lf 9150449851752004452406) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 138001058758704) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 792724797103849504) (lf 1876069) (lf 1876069)) (lf 3522871)) (node (node (lf 6912532515) (lf 126457259802696) (lf 6912532515) (lf 6912532515)) (node (lf 129207314768067) (lf 114354578259976) (lf 129207314768067) (lf 129207314768067)) (node (lf 7315742765) (lf 7969849215037097885734) (lf 7315742765) (lf 7315742765)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 2080894) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 137999044263944) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856315781190) (lf 828753600296828940) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2039929) (lf 7969885260326791331908) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 7084369473998944649260) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 828747003898052630) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3244303)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 1130517868430622782) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13208400242012120989734) (lf 1071965570347876384) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3211591)) (node (node (lf 3288637449) (lf 9150620998433449492552) (lf 3288637449) (lf 3288637449)) (node (lf 7449862223) (lf 101166881308680) (lf 7449862223) (lf 7449862223)) (node (lf 110621361574202983892762670) (lf 855785095679164458) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3375485))) (node (node (node (lf 95118293082253) (lf 139653010145376) (lf 95118293082253) (lf 95118293082253)) (node (lf 864788446912544912) (lf 1130484879725854732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136904298930377) (lf 7010438369321756573716) (lf 136904298930377) (lf 136904298930377)) (lf 2056381)) (node (node (lf 100066162565266) (lf 8486403088396713525292) (lf 100066162565266) (lf 100066162565266)) (node (lf 140200551833759) (lf 138004682096672) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690018385) (lf 7305766419586253045782) (lf 53332690018385) (lf 53332690018385)) (lf 3277083)) (node (node (lf 10625756967207516209168) (lf 109964048269376) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 44535120453701) (lf 666609712007053320) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504023753) (lf 891813892295540772) (lf 15504023753) (lf 15504023753)) (lf 3342673)) (node (node (lf 128654404575394) (lf 136354072559706) (lf 128654404575394) (lf 128654404575394)) (node (lf 12396644407632502259728) (lf 972881979022753800) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958065) (lf 7674701315354766327856) (lf 1958065) (lf 1958065)) (lf 116558702215196))) (node (node (node (lf 1695903) (lf 9150404801462079504412) (lf 1695903) (lf 1695903)) (node (lf 135802505339063) (lf 1130488178797658132) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350219) (lf 738671705165398036) (lf 122610379350219) (lf 122610379350219)) (lf 140203773386943)) (node (node (lf 120407194820755) (lf 8412724198492798189612) (lf 120407194820755) (lf 120407194820755)) (node (lf 869299194305118384) (lf 1130512369261789222) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 828759098794573850) (lf 1859683) (lf 1859683)) (lf 3260715)) (node (node (lf 303139) (lf 8634058116775067467840) (lf 303139) (lf 303139)) (node (lf 14027399367) (lf 999880487445102600) (lf 14027399367) (lf 14027399367)) (node (lf 61030076801067) (lf 8191291207615796346916) (lf 61030076801067) (lf 61030076801067)) (lf 3514795)) (node (node (lf 103915460059277) (lf 8634058127770183745620) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 6124985642184786214924) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 891820490707484740) (lf 2056439) (lf 2056439)) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 9371999951612480929882) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 7969687071156861091852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040503) (lf 7674728344649111994430) (lf 1040503) (lf 1040503))) (node (node (lf 1812111379) (lf 8634058096983858167836) (lf 1812111379) (lf 1812111379)) (node (lf 136352328261814) (lf 1130514567211335702) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853205) (lf 7305703368091958116372) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 990878240020267148) (lf 8265042165009354391606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 1130517867491098672) (lf 15235375299) (lf 15235375299)) (node (lf 1603340847750348836) (lf 101166478606368) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3522875)) (node (node (lf 10847144912193109418018) (lf 8043735289215570313288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128657491845314) (lf 891802890870751240) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906726061) (lf 7969876236634862157862) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 11074183301) (lf 128657088397396) (lf 11074183301) (lf 11074183301)) (node (lf 3288719405) (lf 138000118136840) (lf 3288719405) (lf 3288719405)) (node (lf 5973385289) (lf 7969786150348663422988) (lf 5973385289) (lf 5973385289)) (node (lf 25233924184) (lf 8781560015069509140550) (lf 25233924184) (lf 25233924184))) (node (node (lf 10182981046450943836164) (lf 9371765739143089799212) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738356211759) (lf 1130534358689366042) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862863) (lf 6493992586751244533782) (lf 140202833862863) (lf 140202833862863)) (lf 3178773)) (node (node (lf 12819095707) (lf 9371927874227233570870) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404100) (lf 1130514570432561222) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 828753601907441700) (lf 16577847527) (lf 16577847527)) (lf 3490121)) (node (node (lf 3154485291) (lf 9372062992111659581512) (lf 3154485291) (lf 3154485291)) (node (lf 16040730831) (lf 972874282441244680) (lf 16040730831) (lf 16040730831)) (node (lf 16040943791) (lf 8781541985277836836906) (lf 16040943791) (lf 16040943791)) (lf 3539325))) (node (node (node (lf 94567664820356) (lf 128658296356966) (lf 94567664820356) (lf 94567664820356)) (node (lf 2523172) (lf 1130493675819008012) (lf 2523172) (lf 2523172)) (node (lf 136354006204616) (lf 6051225691885624573972) (lf 136354006204616) (lf 136354006204616)) (lf 1810621)) (node (node (lf 100066162565266) (lf 119858310889516) (lf 100066162565266) (lf 100066162565266)) (node (lf 1144019871287591070) (lf 138001058660388) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332287299617) (lf 738675003700281370) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)) (node (node (lf 2886000675) (lf 9371846814931498893376) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 972854491231649800) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040037) (lf 1071957877390688292) (lf 2040037) (lf 2040037)) (lf 3539285)) (node (node (lf 26941055131661) (lf 128657893703776) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027399313) (lf 972885277557686280) (lf 14027399313) (lf 14027399313)) (node (lf 15906513073) (lf 7969876242132420296752) (lf 15906513073) (lf 15906513073)) (lf 126454307012636))) (node (node (node (lf 1140957193) (lf 109961632350236) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841255) (lf 1130496974890811412) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 882786895388737556) (lf 122610245066907) (lf 122610245066907)) (lf 1148555359906676926)) (node (node (lf 119857237680274) (lf 9150611975841031946284) (lf 119857237680274) (lf 119857237680274)) (node (lf 106115490054320) (lf 1130525563401519142) (lf 106115490054320) (lf 106115490054320)) (node (lf 7181492323) (lf 882806692369694746) (lf 7181492323) (lf 7181492323)) (lf 3457325)) (node (node (lf 303109) (lf 8486511185782886891584) (lf 303109) (lf 303109)) (node (lf 14564270277) (lf 792716001010696200) (lf 14564270277) (lf 14564270277)) (node (lf 13355938164705535475754) (lf 7969759143044550311974) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3457381)) (node (node (lf 130304007577741) (lf 9150593983432754987092) (lf 130304007577741) (lf 130304007577741)) (node (lf 51133264076869) (lf 7010429357724455305228) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056419) (lf 999906881764573252) (lf 2056419) (lf 2056419)) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 139651399532616) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 9372063005305799114848) (lf 11879702699) (lf 11879702699)) (node (lf 6376071191) (lf 855760899175350284) (lf 6376071191) (lf 6376071191)) (node (lf 974903) (lf 8191246185913173721150) (lf 974903) (lf 974903))) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 4228210715) (lf 137999044313114) (lf 4228210715) (lf 4228210715)) (node (lf 14832803997) (lf 882806691967041556) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (node (lf 11953868501719538221060) (lf 138001998348358) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906676901) (lf 114361557975072) (lf 15906676901) (lf 15906676901)) (lf 3408193)) (node (node (lf 100067236438178) (lf 9150539933640156676168) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436465223) (lf 101166210138120) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 8781541983078813581350) (lf 1957999) (lf 1957999)) (lf 3408249))) (node (node (node (lf 4899020805) (lf 125358956118106) (lf 4899020805) (lf 4899020805)) (node (lf 11215908654132681342992) (lf 138001863180296) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901705) (lf 909828289194442764) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521802424) (lf 8781623065464292442182) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 8412580083304722071596) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341871) (lf 138000520839200) (lf 8523341871) (lf 8523341871)) (node (lf 1144037465621479630) (lf 828753600967917590) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162391)) (node (node (lf 14966841503) (lf 9371954895824997842998) (lf 14966841503) (lf 14966841503)) (node (lf 6912811079) (lf 1130517869235929162) (lf 6912811079) (lf 6912811079)) (node (lf 16577781927) (lf 828755800930730020) (lf 16577781927) (lf 16577781927)) (lf 3260747)) (node (node (lf 10994736874783114616866) (lf 126458065109076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 14966972615) (lf 111063023042568) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 882806693846089776) (lf 140203773485287) (lf 140203773485287)) (lf 3441023))) (node (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 138001058463756) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189259) (lf 828747003763834900) (lf 52233044189259) (lf 52233044189259)) (lf 69826975096895)) (node (node (lf 50029725442067) (lf 128654404042796) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 1130517866685792292) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 882790193923620890) (lf 123710025212113) (lf 123710025212113)) (lf 3227943)) (node (node (lf 15235063971) (lf 126456722931776) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 738671705165299720) (lf 48933166948361) (lf 48933166948361)) (node (lf 136354878750920) (lf 7969876235535350530084) (lf 136354878750920) (lf 136354878750920)) (lf 3391835)) (node (node (lf 59926403915789) (lf 136354743648356) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 1071965570347876360) (lf 696403) (lf 696403)) (node (lf 974931) (lf 8191327243009885143088) (lf 974931) (lf 974931)) (lf 109962706092076))) (node (node (node (lf 2214731785) (lf 9371846795140289593372) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322663) (lf 1130525562193559572) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 828752501322055700) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 18143888236557) (lf 9371999926323713490988) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 1130507971483648042) (lf 5570601027) (lf 5570601027)) (node (lf 15772459235) (lf 7969849208440028119066) (lf 15772459235) (lf 15772459235)) (lf 3391797)) (node (node (lf 125905692565637) (lf 9150620994035402981440) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 101165404733448) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207851638955) (lf 855785095410728998) (lf 129207851638955) (lf 129207851638955)) (lf 3457383)) (node (node (lf 8707709976289488486564) (lf 9371981933915436531796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544200348022960848916) (lf 7674512144379207122956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1859763) (lf 972886383511928902) (lf 1859763) (lf 1859763)) (lf 109964048269376))))))
set_option maxRecDepth 524288 in
private def p38362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c1358afc8d9f1e2c3674f4b835e075452188e9842e191432183a90ae223a40df86eb0cfe1ab40328085153e11945664f49961e06bc51d4f458c9e192c11686c103fe3d127a3c64f0c82019c7784f458022192c7a0c5db164f023402b46c18c863d0216ac64f0c96190c16a86c11dc208b459381ff1e8305840e84b279dc23bd45934f3586ce0cc278ec2dd028d3bd632082eb04d60b4a770c6c115c62be40d58a4a8d831b0416a81f516363b8477a4f1185ba09741694ee1845a0564770819e94d704a406646c194d60b5479f8acf00f2088c327864d1e822c3479a8f1d027e04ec09b8b4d153a2adc08d80ff01363c0478886430c823cac032821315f2067c12e80cd0d7e1b0433d867f0da21b2c0a480e7094e06f44554f1d85aa3cfc11186411e393cd616a8f3f0446190479a8f1d9e3a0b5a79aca6b05aa2b3c00a8f23156e03fc7a08b0d0c9e192c102815915f2084c00c80791e221914321806f027e04ec1cc8b4d153a2d14780809b08ca3cd27a1c7ad0d953d0653582d51e7e2b3c03c8f110446074c32286430c82078c0e88ae3002a00640148f23156e03fc023869f0cf61b247a082d700de04fc09d8399169a2a745a2809b08ca039a7a0c2d51e3a3cfe327864b0c863cf6101820704523ce279dc2071e73056c0e84f3787761322396c7ab0e593cd607380650d963cce3d686ac85ab0b545934f318da20522795c09b1e553cbe32082d700e60b741cd814700ca3ca678586d08d1b191407a42d58c821a3416a8b1b05d60b5c793c067049d0b5678d8b0d05aa075457181d714d600cc3468acf14963ca407d80531e4e3bf2794c0851e22082c794813f027604dc5a68a9d156e3c04796c09b00ca3cae35586ad0cf619fc36886cb029212940734f298c820b6c793c26b1e4b06b457c4f23826e3b9a790c6d31e0b1eb435c42d59e462c9c1758b1b1e0a0b54320818315c606a457c8f2104d60b6a791cf050c820b5c790c2d5045a088c57c8b1b0352060c5714f058c8a190c033813f027604dc5a68a9d1e0a2d14749842916793c7e3dd87929e3b0bac5934f1b8c863c4a371c6870dc53c6613680ce9e2f1b8c03286870d653c563228f0c9e2708a40e64183830600440c54f11823e19140908123156e3c3454e4f0f89922d32786c0a501f13c2e3d586aa9e0b2adc5678f050c9e1934322846510c23c2608d8f07823200c402b4f0581f603f407f8a8114d63c0e01880529e03191432183ab074e3bfe59e8e9316890b5616a868d845a088c57c868d16350b5616a864105a6292c59382eb163606b40d78af91df22b8a77ec6411df7019c03482da9df305640cf4ef7835a2c6a77acaf90d1b06b452542d58d1a0b5431e8b269ddf08b4349c15903411a362ac86930c82240432188fd055e2344525854b11f213dc30a8eef0efa1a343df86649ddf14a4777852a9de7128c27446938c221a4a778c2f705ad1a4e15782d508663964320855911a6190c47f86310f3a1a4c3bc854b11f613dc294852b14963bbe1ab81ad1692176458d4e598c1a19945a5ce590c610b5616a86430aae2d2c47e4eed860e0d1a775c013003206025a5c2d50ab22d2c32088d11202152c47c861509ee3bac3df868d0efa14a41ac8a4a9dd7190448082af0cc93ba630a86651dc71ee434987af8f5e192216ac2d51dc53b9e32280f89dc70abc7714ee5877e1322771ca9d1696190c3208e5b11fe3b8c469854f11f613dc30786330f3a1a4c3bc84210a513b8e21f8b4a9cb7183472d4ee184d62c9a16ac26d164d0b4e16a806d05a53b7e32186410462172476ec06f05ad1c3e2dc86728d231a443874edb85461c44349879d0c653ad675a87109db3058c0b286029daf0ff43aa86350d1f1a3c3d34ed58c1a199a756cead0e213b4e12c8ed18f3e1bfe3d986fe9d9f1a343d086309d9b1e84346872105c13b2e33d874507953b2630d833f085d3b1e09f82d71d8b01c42634ec38c4a1814148863e9d833a0c00d4ebf82b600cc0c24ebd8c32199a384c7bb0e113aee2c986589d73051417147018e020b8c34687209d6f1ee475ac7bb0df93a1612c86491d0a1c02759c19504c11d4e3d187529d63190431086729d5f0bac2ed86530c7a13b23aec7bb0eb93ab63dd879c8f2f178c3b087a30f2d1d663dd87589d573a8c3014ea98f461c02753c24d048a01ca752c5cb0cb13a8e00a80170a193a8615486589d3f08a40e441cb844e072a3b5c63109b21e843d1876a9d3b10dc74dc3df07f53a660078017065d3a5e01c83369d2b056c0f581c89ceb0c3c73a4e9387720c3c1cc4e91817a00540c34e8f80ce01ac2604e8d8c823a2e15386589d131e2c3624e87868a14ce299853d0c051dd632487751d0b1e8c3da4e8382ba057c3014e8187720d0a73fc621097d39f61e180729cf70e741e64e798c0a188431f4e778f561d1273ac3b9072139ce26f86589ce3290c2328a489cdf0c247354e6d87660d9c261c307068912fe261806f097d39ae1d883909cd3192417087b10f661c7a733c7bb0f5d399611581cc9cc705840e44e618c66144c72fc79f0ee71ecc3b94e5d8c0217cc09a81370511396e31986651cb31e7472bc7bb0f71395605680f29ca7184c31a4e5187d20fac00d4e4f82c2089c0d34e4d89121294234c3e308d1392e21e843f12a5392621e843f122d391e4bd843b12a9) (ReplayFast.packedGroup 6 0x28363228643095a283276dc6191db53fb63098eda9fd71904321885c9fd319043218a270c8a12b450a4fe78c2618ca7f2c85d095a210a3d0c7a30f413f8e35980649fc32aac78a8a909fbf0f542764fdd9e2a2aa23a8c7b30ea13f6e1cc8b2c9fb3074457f498585ba243247fc6410c8623fc15a88c292970bac554490d8c82190c48682b1057a2612486c6410c86252c15a890c9faf185c25486669fab2cb41d48b349fa3190c7e84fd3826e0b6a7e8c1cf039a00540368ee69e2b04d478a4fcd8c8a3f327e7c645003e00845308a7b1f9b027c08480f68f731eec3dc8ed48d731ae43d686969de32a942b88ab0831708d477886c103162bac0d68a3a9ce339c45174ef19f9a1904118818b0c9e08d47784fcd8462062c11a86410c8601bc09d813f0b923dbc2a38b1f1f973d845924fc7876e01ca7d2c20b041a2b927a5cb0b14df10a4581418b846a3d2c33d859f055e3f1c5378fa504d62a8c51a81af15a200dc0c0801503153e967a582350cf63f1c1188fc91f263c6c32286410c860b4c16d82dd00de04fc2e4853b15ca3e9457b820b0df63e9e1d583a71f4d29be118864f0c9a04647e5826b1dfa067c008805314de1f127e5c64f0c9a046455d8aa314ea03f43e24fc98c8204ec13682da9f8f08d433d82310c8204dc79182db002a003c1358a3503023ef60d78ad09eb7027c7914f0380ce3c0a537cf5b14de293c07e8a5294df041407f8a6e9eb729c454f810114a93d2e327864d1e96003c79181ad1f6628c40198037023628a451581050f893c6609d8f189e973ef47918f5b0b3e0abc0d68fb3031628ba3f2c6410c86179e7a585c88317193c32685e70c8a19042fc87ed0fca396c07087eb0f8a18f408c80c3031614842094fbd802a3ef27e2c3991f870ec42ed4fc1958e048c54b4f5b8cfe047c7ad8f931dce00540078fbd83023eca7c9cf93150604845424f5b8cfe047c322864104da3c5416d80711eb604b409084c915993d6e0d68a2e9e8b047c55e812102462a9478a8a8a8cff08d433f4f419eb6169e35886e100ca169c0cb46e98f561ba2341c13f099119fe16a867b035a19fc1d483ad112d19fe16a867b1f7a06b404282111f8228dc03286ad0d5e19fc34186eb0dbe3d147e181d71e8228a27e1c2d50422019435786830dbe1ab433f86eb02ae19040df8571112e149c0cb825d0df60b741694f419f66192c0198f409e8b055c108864103a606fc2b88a43112e3dfc2938f451e22065a7e0c6430452073479f81ed1f653efe3228643160a3a4c5814fbd8cf606b45184fbb82ae149c0cb4fb98f361b7a7dbc0cd15153ed6040807b14513ece0d481ad14653ec609d826d01a93ebe36a8fab8f361a6244bc6450c86290c7498a408cf70b5410886c10c823e947d5813b04da0b4c16d82dd00e208a457280cf1e2a2a8c55d81211f52193c32686450c86190400b809d073229d408c8af101fa15c444b806508ca1aac57b867b098a1b44265814a9f571b047d28a891f56048c55d4fab8d822a2416a8fa90422019435586af0cf61a0c36886c31f562b9455d8f9d0c8a190c32080cd04ba0b4c16e814d099612fc57b8429094a12a45778a171d263eb62b88af09f57190c11481d102b62b440d78a349f53191432183a9075a3e9e5788e9315dd3e960408a349f3b024c04d8f9c9f471914320842909922bda7d0c2571d6a0a8a7cfc7bb0e213e767918aa29f3701bc16d4f99810a02045184f9784ae3e5676886329f27048c0948a9e9f232bc42938b369f1f1eb43504f8d8c8a190c5518ab10a4e3a4c5574e678bc6192473387929dc73b8c3334f8b96723e145a34f1f8bc63c7c3b84f898066014a7c3c6dd0f5a1baa7c2c3bf1ed93e0e09080ff00ca01247c0c6ab0f561a7a7bfc3b11ee13df61d483ad166d3dee399868b80ca1a2c35a4f798d5e01927bbc2fb00ca0d043578f758f361cc27b9c15103a13dc6322864307293dbe32786410bf617bc14582f705a53db6322864109913dae00a81d09ed308a40e84f638c8a190c1d483ad1eb32c547498b129ea715c41808465070d29767498b3a90c31b0c06646c185aa1b04430822d0c9e190452e82f705a60b5c12e827d023e04fc09b8f529e9f026c7ae4f459e8a0e8c5224f4b87361bea52ec2d50d82218458748e9876201ca430cf3f1e3608b4327864d0c8a190c320826b05b6067c037811f027e04dc00c815102b2046c1cc88e9157e2a9c52e8ad515f62c6458a80ff08ca076443048e99e9e3d2c47481d503ae295a7a5cf4b15b93d3e327864d0236191452d8ad3154a2af45828b0b03b603fc23288608d8308b436081591e9e0b5432786411eb2047c09f813b026e0bdc169825d1ec53d9e7af80649ebb3d740324f658f361b0a7b1cf53161d3d862148a8e9ebf1b0c3cd86ae9ea72a3c51d821101022aa47a9809b1ebb1ac47adce8901993d66116864f0c823bc27a2c2111e8a1bee03286b3047e1a1e34386fa9eaf3d3455a813115053d36094812d15353d262b88a969e8b02240408a448d8308b432786410d820b5c16d826b05ed29ce3d586be8d833d14327864b045a1b040ff82d500ce047c09f813b026e3d3410b8a73033e09ac7a44a7395aa2a1c5508ab915c202141d78f2d01f603f4029803114e53d560328f0b9e161a527a9cb25075e01927a8c22d1e9f09ac0cf4f4d845a)) (q (ReplayFast.packedGroup 6 0x3f340e9804714d1427609c86450c86426c5a18e9316760e7c7bf8b46a13701bc03686410c860e941d48b3b169a422e2a385c8856f0adc09c825d127e2bdc8148b0b204601bc03686450c86067c00c8f1d07322d342b88b42856f24fc09b811f00da1914321908b20962bb455d8fa7212e42545728fd103a2074c00a815b01ee2b4407d82b70f5a1a840238a5920be06bc57342b78d5a1b4c03282b7028d425649f907d204601bc03686410c864254578857115f2172484cc4290a722bba84bc01f004229647e68a74a12b24fc83e86450c863a4c2148aee9f4f19143218fa6a11701bc03686450c82190c8458f01874e0ebc1d58f010b92151c1ca8b36a127087458650918ae21744567508ba11640a412e8137023e01bc03686450c86067c00a801901ee0e6407d8ac7165a2c1403f821500ca1aac3d586d1211f0ac40a3508ba052097483e902300da422c2b881a50a8229ba846c06d1df1422e12e907d00da06942148f1d0a822cf2844c3530681420e29281a0a103134c1e7507d9e2a24fc54490291516408c03786450c863c7454e8571072a2a5a78ec06f00da19043218a6d8a76172249fd023027204dc78a811f0c8a24fc5428a91153601fc10c907b20fa3c740328a510d56007c3d5869f03562a1c8208a8b14da03dc07d81bb008d41f678a893f035a2a3249fc93f20fa41fe03f8f99157d41f649f907d1e2a04dc2fd85ef031a0a3c8118139023e01bc03681ad03562c4458c8abf15aa41d43c586c50dae41ac49b9078a04f0ebc780493fa04604dc0d5907f204e01b40d5908320fa3c5409b85fb0bde063414790230272047c037893f20ea1e2c49b90810272409483585cf169924de3228641056a24da840c1ab2106408c036806f023e04e483e8f15026e17ec2f7818d051e24fc83a878b02ae1914321857121020e545a15081843241f478a81370bf617bc0c6828f023e19143208643075e198403289370d5e1e6c36f81970a4e41ac5638e93158941ae36b86c5023e19140668093094a03dc07d8148927f19343209085211219343208ae10b9e1764571893f15bd409e84681ab210641f478a81370bf617bc0c6828f027219044889081204e4214845906b15c142360d5908320fa3c5409b85fb0bde063414782dd2102409c842908b15a609247e8508b827219343209089a0822c2c2e785d9161a2c1c49fc4e90cc2134c49f50878f161c62842cabd20822ae2841c07f010617645645027843241f48118139023e01bc03690750f161b1436b87190582409c83cc11f0c8a41e2840d07d204604e409b811f00de01b43228ac315b201fc8208aff20ea1e2c36286d720f303340a3809320f141f6811813720fa097c0d681ab162241fe83f8ad89e530194794814ca0ff410457f806f0c8a190c2e78b350ae20e54596507d826e3c5483e81ad1fdd41f678a8f1d14a2007c09c8a9b20f604dc5488219150a01fc08f806d00ca1aac3d586d10d3e019c3228a6d01ee03ec0a3804705ba074c1274a6d9e2a2a1404f8a6d020a012278ecf1502722a6c83d813715220864542807f023e019435587ab0da23f340d58a871e3a3e2283dc6450c860e9c1d58a971d262a5283cc0fb01ed3fbe588825f15193c7607d8f15023e2a1c5428f1d1fdd41de08f806700da193c325820515723c7412750758426055c32086430d621b8403281970a4a168c2e48f01169941ce32082231fa53cce00680651e6619f256ac64315aa3ce457d507184da3fd2837cac305d60a72836c09d20d141060ad9040a0d719842e78ae2a0d304f40685067853e2c32394c79b0e5141960ad8202a0c7087c57250618b9e2b9a78cc09d1e311cce38d8732a0b3082482f8ae5042e416282fc64303ce073282ec37708ad416e7d490598b9e2be282bcff320ab3b4412b50539f020192828c03303da413e0ad8180a09b1ab40324e7780ca0f3c73b86aaa09701fc55d5049812e02545518f151511411e57d9045853e2c42821c0fb01fe3e2452f50418c86078c0e7503f84d60bca7a8c1591ea1033e09d80cea07701dc81d503d8c5e0a7281dc04700863eac35150398136033281bc641026e40d611182d6a0673fcc0d886e70f4940c6327864d0c8a08841278067011603d4817cee7013e0472816c64f0c9a191400780370066047407b502b856a0b82814c6432011409e5668661204b173c56750238c8620aa810c7bd0e271ecc389501f80fe048c0a380cd203b3d9436a501b84b21c1c39287a91fe540663a7871b0d51405e1d99015860e0d0a353c077003e06fc02386f10eca1a9a809caa12023022c0fa824ea01f0dbc1a44f89811607d47c4500d8f421c82345c68b0e9d402e15a8fa0a013058411381d0a00f1e7c7f95005906e02d43ec5003899612fa800c0331fff07d402b4ffd8442067a7fdc6331e1719243cf87b30f61217638186e78f221b9a3fdc0651e16010a388c7110c82190c3fd82bd10b93fe604e80d28d1f1a3c3aa4ff784423be27f7c64f0c9a01b40338fef049d3fd632082eb05a51c4632187110ff53fce30686329fe3191407c80f50c9e193400a800f013e06047f7c1f502393fa633d8ae69db715040d24a0d8f7a1d7e3d9875e8e233fac30c8edb05461c4438a87170f761e8c39286fd0e1a1f0c12b826102f206545068fe90ccd283675e8a0d0a9a191432184ad141d) (q (ReplayFast.packedGroup 6 0x19140d68b19094a41da377c03701791b86001825d027e3fd459286e103562b5a370c1b9155201fc08f806f2082410c57e8f2b042601941d38f711641000e09f807f0372047c037806d035a1b8481181ab154e2a848208aa520ea1e2c36b8aa9028e0bac07d80028dc3047c0d6807f013640e480f86c501f603fc3c580030d621b840d5893f05d6297c7c48ad68d030acc03f81b9023e1a0437781ad15a22aac588809b2072407c35f80fb01fe1eac5388a610d2a010c7c4802315b12b4634086ef035a0acc03f806d0c9e190c10c81ab15a20734598809b203e03ec07f800305e60a7c52d8f8915a52cc60dc864300da073408f9023154e2a940ab85d90b9e2acc55b83a30ae201947c686af1f72065a568c6ef0d0206ac0d682b30372193c3268ad1154e2a840fa811b0492000a568c64f0136407c07d800314ff0924179468185661a04377c6ef15d929a614f8ae48ddf1bbc52c81b9154601b4321829f15ca074482f815b1f7a2b9a377c1b915460acc03f811f00da190c07f81470dae0a7c3c58ae50d4a07340e98699803e011a340c1b900fe047c037806d0c9e193412f8aab14fe026c37780fb0232046c534814700620bcc36a86d720be1e6c3c58aff0d021a64358821300ca2b44021800d069a0cf417c834316552b4603380231ffe2b62377c25f15a10ace32082dd0566097416986ef04be29a4568ca71037203240a086450c822cc425f84cb15a12cc6033801d003e01545304ad183722aac03f811f00861a643cd86d515a2052253fc06d0c8605440ab8fd894e303240dc81410c8a19041a68a7f165e29c4594835f1662138425f4a7183720324538814095a3019c53ac0fd01fe29ec2d38a6094e301bc3228641097e13845988421202a2caa534c1b90c820974169825f0192050403f811f00de191407d8a7102921b543cd869914d20d3425f8a7f165e1384598842106be29d253fc34d00de0d5c1ae8a75965640545944a718372190412e82d301920504322900294d3193c32681b90236190412e82d304be2aac0648141094601fc0218023035a29a47f74985a0060522377c2dd0c820acc12e82d305622bb22d3c03100a90ace16e807f0372047c033806d0566000c55190390d7e1b143d5878b0d3e1ac43778065130a2b4401181af15ce093c82c81d30b4e29624c2c1b915460b7403f806700da08e45738f89049e29640e988ab803e169a377cfa715ee04fc57682df20b62b9a001c1b900de191432181ad00062a9c81181ab154241042e78ab7072a3bc2001c11f035a01fc81c86c50f161ac43708003035624fa001c11f20721b143c586bf0f561a7c4c286ef0005168e29285c8800701fc033806d0356093c0e980030b46086c2e78a6e800701b432181510006074452d85a781fe011a2d1c6b1023e0194370806f00da19143208643032e14942e48a6f0b46169c50b80e1115529be586904115c51bbe08f90390d8a1e2c37786e10d6201fc037806700da19043218157042601940cb8525049e17240e981bf20ea168c14f813f1669261603f811f00ce01b44c290390d8a1e2c35886e10dde06b40d5893f20be093c80881d315a6055c10985cf037e01940cb85a315c524fe08f806f00da19043218ad502ae084c03281971ec614942e48b1a85670b74159864f0c9a06e408d811f130a40e40d581ad0d861e6c366809b01f601b449f80e708ca29a456a8b19036a04fc8234a6980da417c8088ae115a604fc14f8ad8930b06e403681ad0356404c553493f8c9e19340dc811b00da06b40d582b715ba404458a42b780de3dc2159c1b901f601fc064811f00de19143218aa3013640e436286c30f161e6c35886cd01ce0acc1ca8af08567047c2fd85ef08ca2bdc09f828f15da2614159837f00c906e608f806d0c8a17ec2f786431e2a04dc09c893f20fa0adc0dc828f20962bb457b8abb212e42545728fd103a2074c00a80f701f629a416f893715ce41ac82f878b14b21a940234a69a12e412c0a3901f0dae41243c58a750d4a3f340238a58837301bc03686450c82190c5348f0114d240a415b907d026e047c0dc8aff157a01fc53780650d5e29c43cd800110c129be814806f00da1904321821d161a17242a38a6e94e341f48148abd00fe04dc57f8a69056e047c033806d0c8a1aac35787ab0f361a7c36886c3019a41e404982dd05be03dc57d80fb049e29c40e98046837329fc15b907d026e047c0dc80011f9e3d9e06682151ecd06e653f8a69056e41f409b811f00da19140dc80f7002a024c06686c50f161ac40328215042e068459a854708522caa53fc07f1f3240b455f41b9837241fc09b81b9212203ec5349023023e019453881bb14fd424610a820b162106e607d8a692046047c0dc902d14e206f40324a71856e41f408f86450c821aac35786b10f561e6c3c586d10d86033404a8a7120d6052483bc4a9108929c652a8fcd14e140b6811807f01062b247bf9091158d06e607d90292046047c022807714fe074c0dc81d900ca1aac3d586d120ee0564816818094ff01dc534907d026e047c037804720761a841a687ad0d5a01942148215042e2cac59a8547069129a681482b720fa04e409b811f00ce01b43228b33159a2c2c03f8215213a019435586af0f561e6c34f86d10d8641e406682dd05be024c0008095163203dc53f824f01f6) (ReplayFast.packedGroup 6 0x1b432286431536119454b839920920c245494ae1a0ee409449b80032052047c064813b15c22bfc59a821700ca1ab43d6873b1f963d4c5964fcb800640a4812811f20ee24dc59a8aff042e0194037806d0c8a190c53dc39920920c2459448ab81ba22ac09f8a7a9e07085c8424a7b915604ec35f80031dea3f2a455c0fb20ee409449b86bf000640a408f8aff166a2b0c10b80fd01fe019453d8a610d5a3e2478187ad15b2074c33e86eb115541de8128937000640a408f904b00ca41dc83d5085951641f62148b0aa0f7409449b8003037201bc03686450c8641bc1cc904906122ab283bd077000640a4812811f126e412c03286b10f161d8c357879b0d861aac3d586d120f60a7c5868b07157a41f482d8b0b0cc2134c2575083881e116a83ed07b000640a4812811f126e412c03286af0f361b0c35587ab0da201bc3228643157a416c5858465072a2c1283dc003205241ec14f8abd01fa29da83dc29f01f6000c8148067157a03fc2d38a5aa0f30d5c02150778bb21afa83ac429152d41be0019029037241ae8118ef1156d41862b88386a0b706e40019029154a047c09e8a8b211e40e282cc6450c821984232889aa097085484950498d5e1e6c39882f900320d4c8418340a05b09740cf5025926e000c81481b9075a2adc58682d520270a7c59a50118c8a190c3a4874f0f361c6c39886b50682019417c8301042a0e64582500389a639da7ffd003079d3f6e77a8b249f3b3bd45474f1d9f561d2235fc0030d7e3e745888f1d0d813e9e320864321153e760dc86bf154e000c814829f15f51afe0018f1d0d7d3df67b88b368d7f06e400186bf0d8240a45618abd053e2a7a569ce93168522ae001902915fe01bc32286430046055400681bf05f215c47ed48618f36218235fc1b9000640a408f806d0c9e192c45589370d82176c3458ad303a607fc0ac8f7f0342067c2a0825d1e56019437d86af05be1e6c55586bf15c13cae7be8b3d074a2d12570cb33027a2a42569c1af000640a40dc8ae115a62b62570c00300da2b82780c6ab00c92c067bf8b2c9157000c037806d0c8a19043218f01094606e40019029023e01b449b86c102821a2c0d788ab05be1bec0e98ae115a72a8414f8ad295c305640d08a698a96060a455c8ab15b124de78e800291572c74138908c8d1742441078afe800706e408f806d0c8624dc001813b15c21a2c5518abb15da2bdc7d3807f11562b9c16f86fb03a6073453448ab8b9e22aa345c68b115624dc0d685cf16312b8e29c8b128d1722ac2cf81ad1602173c03f85cd0d160e8458b468b9156167c5808ae1023e1a2c5714b01a04a2afa571c06f0c86190403688ab0b92173c29c85cd16262c5c2698357079d2b86455800302762b8410c820d0b9e2c42570c8ab000604ec576820f20c122ae001813b11562b46568821b043a2bb2568caf904322cd2455c003027601b432188ab15f22cd45688b0d03a2056c0d58ae295a306e414f8ab69157000c09d8937037222ac57b8b33156a2b4449f4a5d94ba2d0a568c06d0c860744543c15b03562b82455ca87000604ec08f864f0c8a19041d788ab05e62b4479580650d5e1e6c3988b011ffe2aec5768af115ce19847ce4fff80da06b47ecc1ab15a93e7616f846512e53cae0dc8b3095a322ac0dc8ad116632a8c0d68aa691570ebc54381b9023e01bc32286431156408c5518b31154a3bc403285711d260e643578f8d155e0be4184879b155a1cc48444b318372299682081ab154122ae56888ab157606ac84248ab875e2a1c08f80650d5e1e6c3988ad116021ac43c587630d561eac34f8003027606e4036864316623e743308f2b08ca2c140e6905f03a622ac5324f9d80da190c57f81cd20be074c4558a609e57047c25784d31e563dbe2ec8b069e5706e4036864f0c9a1914320905f2082046c44d80ff0356295a598c64f0c9a19143208aed15e22b94330846520be046c52c80ff11352c06037806d0c8a190c1be839900320be418481d116022b945988fbe95a30ebc543811f00ca1ab43d6873b000604ec03786450c860e545684b318a4e4222568c3af053e2cb423283858ae20e12543c003027606e4036807f010201dc54f8ac3157e295482f82b7853e2af2001c00300da190c54482b7151607440ad81ab150d0ade0018a89056e2a740d685cf15190ade0018a89042624dc54d907b03722a0c08f82b7152e11942b88a8500fe019435687ad0e760e1249bc003037204fc09e8a9115062a240d681ab151a2a1c820829f151519ee036864302a2055c0e88a8a8007000c49b867b159704fc561467b926e19ec0018acd035a2b0455f841f159618f48374a5f8f661e542f149378cf6000c0dc8937153d24fe14f8b0a926f06b40d58abf053e4212484c4cb079d1afe36190388d030ad4320892a8cf7000c55d42b3856224da0c8c6450c82242415e897280070acc3408003032219ec12e8ff515d519ee0c882b30d02000c09f8af71f4e3e740dc8aa300fe047c0369039203e1afc36280ff0f561e2c52c86d10d62417c0a6806515ca134c10b8af30ba22be20c8c681027e0acc00180c900de01b4320864315ce3dbc33d81910b911b86183840f065d064684c8af6800704fc00186e1127e1b5c3c586b100fe047c03781ad03222c6403283a71ee22c5249fc11f00fe053432086e1027e)))) (q (q (ReplayFast.packedGroup 6 0x1eac3688003212a2b1685884d31589429e001864115da429c16b50958d661d943c68217212942ce10b80030c822bcc59781570a4e0b6c12e8196a163190459582d705ba052c56250af853e22aa856c3b11e97023c0394a9385f20e5a455c0030c8222ac7a5902915262bfc11682db04fa423e2148a8a9e9722ac7a5908f0452087c855caed215306b4588508f9e96423c7c850a785d62baa847c6450c86423a59ac2d516693d2e45586430c8a3e447498aff1e963e44852c6450c8642927a5cf4b15163f2457e48ab9f22191432188ab214b01c41ca509d9efe2c5a849c64b0bb522ae7c880e51156424c807d029204e04b482580650d661d943c68b0d0cc216b429286450c86403c0d048ab800601d40408077010622ac03983b1162e417c533509381ca190c3228f912126423c84e50a3803e012a84ec66101ca409c09682af15a2019435987650f1a2a4c57290958a4e16b2849c6450c862c34847c1d1201f00641cb4f9188ca423c84e846521260394813812d211e0824232821f162a02048148b4504522cb43308071212a4284292900f1f21428603286b3213f1d943c685aca13301fc5635093853e2c12847c0e508ca2d148478b05042e4254813812d2126019404085d91629424e232908f160a04b40018641212542560728465212a4264582829f213b2cb4116822321372bc40d68b14a133192c10f85daa12b119459f808301ca2d14813812d000619040dc8b05042e0194849c6af0f361b0c849829f165a0b6c12e827d20722612849c0030c822bc414f8b2d05ae2c860d68b2105d62c52847c4650373190c81481b8a11b0ef47b8508b873a0c04844c357068141ee1758b249d97019476586aa950f190c8148a86a0df2c5429d905b835a2bc2824c64f0c96190c0e681d100e6056c82450138742020c76dc357094a0f3a072c0e101ca416c76d9013046241bc59950139536000c320906f16660b6c16b825d05ba407c5664edb8c8a190c76d9012a0ef07540c55013a026119482d80e501c2000c3208985165a08c416d82d704ba0b7480f8ac6a0b7416c8378b3304623f24592506f8c860a7c585902904562a1e0e88a8715ed416e23290130c8a190c76d8b2d04623f245905049811a081a812c6430456074400c8645077a0e62809c29f08ca19143218edb1e23190c5829029045606e276dc3bd072906e60e88af102b605060d58adc800706e40a080810106000c5538ab31efe17448374b018a820d2253acfa71626174459c4a71969a10a454e493796662cbc2328b0091572c2c58384651efe2c12001c141010201fc0018abf11563bd456048ab828201fc0019029157a0a7c5614141800606e4037806d0c8a190c4558141155e3a4c7d3906e8d7f0e145964141926e1afc09f806f0c8a190c53a814114e23a4c8124a719ee23caa0a0ca75126e01b4037800311561afc09f8f53027a050408f86450c86019435586ad0f561eb434a873b20263c447498edb053e2cb453890611e0700140214edb853e2a4253ac93700da01bc00188ab0d7e04fc7a9813d20523c0c76d46bf800640a453a893700da01bc4558f5305aa085c35f8b3b9dea2bf253ac93700061afc4558b3b028240a408f806514ea3bd416a905b2092190c3228e93023e019435687ad0e761aac3d58695028241dc8308b20a0ef01bc17c800506860d34021505b91562c7a824c003161340a457e4a758d5a1eb439d86cb023e01bc03386450c8629d4073800916120a7c5958b351d2641845964b098d621e2c3b18aff16062af45858b0d0cc212bc26584d309a22c1c5848fcb86da0f6a53ac06701f63f2c14f8a7515853f2e322864115fe2c2c5868f9d8cc2211235ac6b500c9261654d8465152d0506455800300de01b43228643028204fc7a989851f3a3f2c7498fa7204b0a7c7ea4fcb827e22ac00190291e593e768148b031f4e3c0a7a9cf53042a085c5958fa716693d4e8148aff16063e9c8254985823e01940a080e11ea61aac3d586d1023e1914320829f13093d4e357879b0d861aac3d586d1027e000c8148aff20b62af2796cb031e230a7c5954f039f7e0ea45864effa0963d4a76dc0032052047c03286af0f361b0c455806d16062a2c81c825d1db5050645586bf0372000c814811f0c822a4c59d8eff02823c0c16a821700ca1aac35787ab0f361b4436180e11e5a2a6c7888acc9e5b0384001902911562a4c0dc8eff02823c0c16a82170d7e2cec08f86450c8611947ce8e93158e3cb454b4f9d9156047c5628f2d15293c0e35f80030372050477a88ab00de01b47d38b1e9dff000c4559029152604ec14f8aca967701bc03686450c863bfc8138b3b21362b4a77fcfa70ba22cec1d08b3895c319143218efe959719143218b2b16663a4c2328b2c95273efc2328b0a915706e40019029023e24dc81288ab156e2a9483d821700c922ae4558ae120ee409449b81b9000640a408f8a931e0601947e58aca9e072b8483b86bf0006047c35687ad0d96039c04d8f9d15212a4e4558ae120ee409449b80032052047c54980651e063f2e09f8f5395fe085c59a4f03800640a40dc8acb82823c0c16a4a93a0ee047c32286410d561eac3688a93130b26145654a938d5e1e6c36186ab0f561b4457086bf000606e408f864102823bd45608a931e23051c788903895272b84812800300de) (ReplayFast.packedGroup 6 0x4ac03286af0f361b7c03880df0c8a190432190cb0a4e284c14f82bd0cc22c2c7b9819682830e140a0839b216505060a08aed070a000c322864115b6132277bc745079d2b6e06f83bf07860eec5958b35165a149c180908b07021cbc56cc7ad0e7505060a0839f07460e742e78ae082830e1400186450c8205042644a6f843e01ca0a0c12b070a0efc1e18ad100ca1aac3d5874502823bdc577414187860efc1dd8adb053e04ac03286af0f361cc4537909d0a4e41048458140870b037c3228643214e3c0c1c28b3315da2cac0968e93165a173c56880650d5a1eb439d8ad907013c0e322864307420e7452e4385870a429c00185cf15a2432432186451d2604ac0328f0321a60a7c35687ad0e76037c8688a6ea1a70d3417c83429e073c0c14f86ad0f5a1cec06f800316520e047df4f038d561eac34a8f02a1930a7c5818b29843e190c0e68a63849601ca1c2d0a701be191432180710736298c5998b2b025a3a4c1e08b2d15a22cd403286ab0d5a1eac3d6869f0e760e040028b29070a2bfa594c6431f2207348648a6095b3190c3228e93165a0be417e8b2903562b641b58521219f00ec1984a638736429c06f86450c8604ac5318ad100ca1ab43d6873b219a3a4c86590cf21a319143208f9d07022d0a867d0a701be298c1cd812b15a2019486590cd0d621e2c3b190d1219e0d3435987650f1a1abc3cd86df05f2002c1a38525032e0af42d650d182560e6c57b8af90cc212bc2698abaa19f1aac3d5874507360f2a866cadb15dd298e095839b00e2190c1de83c1166e2bbc10c80650d561ab43d587ad0d3e1cec1c08005053e2c0c7c881cd14c643260e9804a95b70a7c58181ab20822b6a853c0df0c8a17dc2f7864106720e7c1ab85cf15a215248538b3315da2cd409690c8a14f173c568839f025601942e786af0f361cc435587ab0e8a1a548658357073e3c0c8448527214e2bda865c29f14dd4326293806514261aac3d5874509520f3a52ac017072d0396180829f1e21037e00180e514aa037c03a807f0102020c5618abf04462b24863c3b500e52b8e32086430462172429c8ae3218b06b457740df81ca1914320800301be132285ac0d90c8204847c98ac3167709f416d4a5b8c8a190c1cc40df81ca192c1da83c30bb6000c320807114aa03941df90b501ca0f0c1da864b0bb6000c320807114aa03941da80df165e0b5c1758b2281bf0e6c52a80e507862cd406f821701c6019435587ab0e8a3bda06fc0e507860ed432580df0bb51a86108821b15cd037e52a80df20522cec57f40df94aa03941cd80710006190407180e10d42037c7c88aff05ae0bac57e40df94aa03941e18b3507760e6c52d8a590436037a350c01f00921a843d687471ded2b761da83bf1671295656e807f00ee020455f829f14a9430e110807294ab2af47c88a5494cf299c7c88b06a1830d741e44fa7845e3e9a85fcfaf029942963208643214942f60d68ae2a1730efc1e18b3c96830d641ab8b4109c22cfa32ec65d1ccd2b7614f8adca14b08bc5364fff876a0f0c5a44ef78c8a19047ff4add81ca3bdc56e507b8c8a190c79bc3bb07293bde322864100063cda56ec0e500062a1c83d8ef7043a04ac07280030c8a190403286ab0f561d1456e9029214a42be81486450c8242bc859c0031ed942be1da8b071fff0d5c7ff4add9dee087409580e5213a037c56e80e5215e42c600186450c823b9457750af800619143208ee521612b7610e812b2136000c322864115ba2b9c85180710991428e32181d102b63ef256ec0650d5e1e6c39880030c8a1904293908b09920ed452bc1ad162d037e03280e50006190c10f90411f2207340e881d302a2037c7c286ab0f561a7c8518a6281bf019435687ad0cfa1aac3d5869f14ae008c0d58af114b20c0406f4a578d5a1eb433e86ab0f561a7c56e8a570602007c06fc0df008d427610e812b00ca1abc3cd8731000619143208b0515ca4274852cee51605427600186450c82149c8458b07212b0ed42644ef781ca2a1c77b507b9f0a3caa77bcb0d20522be477b8a6f961a40a457c81ab14dd417e8098b37073a173459c5013874a0e7c2e68b3e9fb7083c10c8ae695971904321822b0a721722543c6450c82000c455c3c30991039607288ab150e0a7c5998ac5958a2b2a543c8ab161640a457b8937043e2a1a7c8c21f20bd2b2e57b8fdb0d812b1649b80030c82088c83d82d6926f06b458c40df81be0032455c0e500063e444559095053e2b1403f8083126e08b485786c0958b22ac0728f91212a0a7c59a8217204e04b4322864300ca1aac3d58745158a1b045658edb21762cba562c0e5204e22ac7c89095053e2b1459a4a938c8a190c5494ac580060884856812d042e03845628b2f1dea2c8a562c22100ca1aac3d586d10c861914749800320262b12549ca93211142567c890a51f22000c84a807f0102020c84e90afa15a2b2284ac8ab01ca42bc59a82170c8619147c88e93204e04b403286af0f361b7c84a90b7217242cc85dc3b1072942e6813812d166a085c809c0650d561eac3a290129fd33fa457550b795de42c60d68b12a12b0394813812d115642bc59a821700ca1abc3cd86df0c8619147c88e93000642b485884ad2129429e8408abaa12b04b410b806501c2425485350b596560b5c1758b1ea16342cc59c50958d56)) (q (ReplayFast.packedGroup 6 0x6e415f8b3b1e9906e61de83c3126e40a40388141000619040dc82d705b60b74135827d210a1f94105893e8fcb050449f8b250fca41d249fcb1908522a320dcc357028206e41de89372052050406f8aff15f62c141078a06926f0f1c0a0864b126e176a350cad10d423b8249bc141078624fc0968936927f0f0c0a0893702822c740da893f161f3e941098ae6927f2c74001864100e224fc16b82dd077a050458787e516422bc23f2c0650d5e1e6c39886ad0f5a1cec06f830121160e1c29281bb0fc92c3e0388b0f08523f245464b1d80e224fc0a08643152207440ad8f11163a08347de4b1d80e2050458e4f118c8601c4001864105ae0b7454881cd03a60ef403286af0f361cc478887e50a4a06b48458af09e2301c458ecfd915cd2a4657d8a7b835a2b9249bc93715ed24fe1de8141127e42ac53ac14101be3f6c7888a0780ca0c0453d493f86ae05040dcd0911d9505060018235028240a411081b90736281c58e8a75127e2cd41d48f4b152124fe8138003127e3d4e7c2896c963b281c1cd822106720e9454890ad0ba23caa548cf71167d281e1cd839f07460e745708fa71ef906e60a082210006281c0dc8141044240a411a80030c822a447b082db04ba09f458e8a7505aa3d4c10b80650d5e1e6c3618f4b1ed93d4e0018f52963b2b145a4821700ca1abc3cd86c31eda0ecc58e4f6da0722a627b0ca9103720504110902900063bd47b0829f1ea53d867a58b2e9ea73d2c5834ef5958a0a7c59783b316552d265608b4907662cf2562cb0707662c0a560c3b707822ce2548c1b90282000c322864115223bd47a98ac105aa3db421484c915893d4e54881410006190411082db04fa06e481480df1ea60b547b68429158a0ed41dd8b07167e085c7b04f6d95220504001864104420b6c13e81b92052037c54c8a8b215a085c54b8f6180ca2b7c56c86ac9ea70edc5698eff88522a62548c1b90282088481480df0006173c5484ad387860edc5a34a919dfe019435687ad0e762a4457f8b2f166a42b456f8b2c9523019414f86ad0f5a1cec0dc8141044240a406f8003160e42b4547caf5160929ee35687ad0e760e020dcc1410442000c0dc8a07825642d235fc4c9057d06e60dc81410006190411082d7140e3a9a0dcca070282000c0dc86bf15222ccc7c28b2a8d7f281c0a0822103723d4c03286ad0f5a1cec81480df0c8a190c2e78a8f0d7d06e650381b914f52a4681480030c8a1904264893e94f7050481490b3127e2cca0dcca070282088481480df0c8a190c0dc8eff00ca1ab43d6873b151e2bfc59a8adf14f62cb2547c6b10f161d8c0a0902901be2b4c86541b986ae050481480df151e2b0c25181b920052a3e0a08221140e190432185c90a4a40a41ab82b720224202503c141044240a4001864115220abc16d8ef5216a097413e8a0716122a3c16a4b1da0722a52547cafd042e0194357879b0d8640e45474b0987822c7a56ed01d0299281e54881410006190411082db04fa0b5c16e82af216a3bd406f8645140e0b547b08ac507762b7410b80650d561ab43d587ad0da21cec25f84cb15be05345634adf8602418256ec1411dea2c22503ca9102823bd41e18b2515220504001864104420b6c13e83c3078e193427482af216a40a406f86450c86423c56e8065037a285c2548a0695bb0ef454881410006190411082db04fa41d435687ad0e76037c57a4a9195222b7409582bf077e2caa56eca91028240a42e78eff01be191432180650d5a1eb439d8add0d7f2bfc5958b351d261afa56ec1412052173c77f80650d621e2c3b18a9101be432c56e829f16160efc5814adda0522b4e33084af053e134c55e4a918282000c56e812b02522b4c5484add828240a42e78eff01be019456e86ad0f5a1cec56f8b3307762cb457ac30107012b7e0a090290b9e3bfc0328add053e40a458586ab0f561d148574add8b9e05040018add15be2b4e5698b1c95bf10a45484add878e0ce425183c5053e0504110900e95a709c47fe801501ad0afe095812d166506e61e3864d09a613a432286410c86282c50381bd057e2bfa072c6af0f361cc4845908901ca2cb20a0c003028206e456985cf04460b5481383ad07523e2c8568f2b1f0a2d0a569c39b073e3db47814ac18ba22c8a1c2c0030c82088c16b82eb158106e60a080030c82088c16b82eb0372048456041b98b9e050416a82230006190416b82eb15d6000c320814104460b5c17582dd0436019435581ab0f562b0456b86d12086051a0a0c1410372176459741b98006191432081b9073613241c2496d8c8a0e6c32183951e550e161cd86450c86173c8138b4d075a0ea456990c8837306e40a090b301be19142fb85ef0c82190c03883b5077e0f0c1dd8fff15ba2bcc59f85490a4e283c5098571056a42744b68249039906e60a08003070a06e4579808f00e60a7c83141b982820e142e78adf21960a7c32186451d260ce40018f7315ea3efc10f81b89ee72d1c5858f6f811e29ba57ac00315ea01cc10f8f6e95eb0364327864d011e022c5338ac9023603fc82c4adf81be000c32285f70bde19042a490c92196149c509829f0cc22ca458543858282173c5688385219a0ecc579829f160e41040d58ade870b037c32285f70bde190419c8549070a2bdc5798af915b71984509841d067e2bd41bc89a6870b) (q (ReplayFast.packedGroup 6 0x13345a488611e2a03e400a809303a22b142b88a5314cb3a4c8568b3894a7298450983b3166d218655983b3155d210e03880df2046000c3228643076a3ffc1dd8ab3167e03e42b8801503a22c1a266c42300e2037c00184cd215a2acc5a38f151dfd133606f81b90b9e2b440389023000619142fd85ef0c86210c78a80f9051e005404981d114c201fc2138acf0ae22b1a213c5ef0bee0ce42a48b0b099a109a421c0df20462adc5518a651de1108e1cd80710b9e037c00186450c86020c211884303722a1c814904b14a63c5407c8015012606845478e93152a01947fe86af04ba2182547c3c70a820f12543c0df0846210c0dc85cf15a22a1a421c0712046000c85c8f850776210c2b88b36950f020c1cd8071000619143218a531e2a03e400a809303a229847498aef152a29ee12f8f5c94c30e6c8118a6100ca1abc3cd86c314da15c457887e5152d29b654e87e515f129861cd8ae51516097c0328f5f1f6d294e041839b00e2037c81186450c862abc55b8e931de241047c881cd1542294c0e9806500463e04025442380e2173c81180030c8a190c2118f1501f2005404f81d1209615bc0d0852514c20eec533835701060e6c0728a7d00421fea530c5cf14c2108a2b7c0710c86191400180f9002a07440498f15204617ec2f7828f14c20eec2b78a67825e2a7454b86b38ae22a2a2b7d04b01060e6c811856f099a0194357879b0d861acc2938a9d0fcb097c066456f867217bc2fb854901060e6c038864101ca2d1457887e50ade2a5a530c3390c86191400180f9002e0f1c1cb83c494bb037c0dc83390bde17dc2a4904b0c822d345858af71536149c2b7c15704be3d044a344cd961a149c57244278c822c345728a8b0cc2097c4a3442381060e6c06f9023156e087452e9029154a3bc42b78567077606e455a80650cc21aac35887ab0f161d143b18edb095e133421384231ccd297606f8ab720462a8c5308ef107762972530c0df14c9297606f8ab71546149c19c821d01060f1c1cd81b9078a0194357879b0e622a4a507c68d01f2027c5078072942701fc0418ac8941f022c08e496d8e5a1a521c2c0df000619143218aab070a2bfa421c0df000619143218aaf070a2c0a3f2c0df000619143218ab1160a0e167b580f8837304bc0998a9b1e2a2ad20a0c3571d9503967bd908a81bf037c03f8081157e039406f807f0709039606f808100fe2afc06f808100ee020c2ec8b17165e0a7c53340df8282037c0dc80e505aa1b0415f82b3835a3ea20dcc1b9053e037c07286450c863f54749896c81cb173406f80e50006191432182b316723a4c59f83a71f150ace06f80e5074a0eac59f907b168d064615981908373037c0a080030372409c15f86bf075a0ea47a986cb8c8a190c52e46bf961a40a479242bf9ec62c6a0dcc0df03720afc7df83a7150e2c2a15fc3ab202641ec58541b987364094565905e81bf05040dc80df057e1b0435f42bf81be0394001864104620b6c50985cd15e609f48528a99158210a456940df837203940a080df0c8a190c50782bf20521a2c03286ad0f5a1b2c375873b0fca210c536829f165e2cd45958e93165a15c483080090016039c0df80fb03a6075c5308a75811a0162536c8430fca039450781b902820afc814868b00ca1ab43d6873b01be19143218a6d165e2cd456f90bb165929b614f884381ca0afc8148b0715fa210c77a8b03126f0dbc580484390860afc8148aff0282037c001864f126e0acc1798190926f40a4322864104e213248424843857e40a40728b07141e06e40a0868b00ca1ab43d6873b01be0ec454747e581ca0afc3208643045e210c14f87e5165d210e11790290c82190c58387e5876e29b2359cfad15f10afe0dc87e5126e0394507884315a2019435987650f1a284c57c8aef21622bcc1d982bf15ed24de0dc893703721f9406f81411086424c2f785f7067215240dc86450c82284c57c8ae514ea42cc56d8af694eb01c48514a13835a06e2507c12b02422b0a421c5cd037203940d68af2837303940a080df000619143218b170372284c58d8a0f1626281c1d98a7515f615c44214a7584524122507c6c115ce2c6c32285f70bde190c19c85270a92283c0d58a750ae23dfc58a4a7595f608a456a41b981ca050458b8b110256284c58d821d00ca1acc3b2878d03722c4c1d98b11163608748598b19057f19842d6836f0a4a0d220dcc1411426039406f82bf162e06e41da90b2857f40a415f4a13828203942e68b16857f0afc57d40e581ca0e7c1d1839d1e062a1c5704a078c8a190c7ac40e5878e050432580e50bb51afe0d68fe881cb039400186410d7e08c416d8a07214a09ac5844a078282284c5038ae294272c4c1e08fa715c51afe07286bf205242941e08f2c8d7f039435f87e5053e050407286bf140e29ec56590b6940f0f0486246bf82822c4c1e08acb208d03961e381410c9603942ed41b9867217bc2fb85490c8a19045888ae716362c643308527142503960dc835701be191432086430b3e039415782310b92154c2a889a71cb62692072c1b9214a000c32286410d7e039415f8937853e1f960d68aec857f050482240e582820afc0728fdb041a2bb2072c2bf03721904321806514f6409411585a301c90afe0a08b1115f6409453a41b9878e050432585db126e01c400186410786) (ReplayFast.packedGroup 6 0x17ec2f786410c860acc10482d705b60b7412e856f1e2a1a3407c828b01f6005404982eb03a22c3c529456f8282000c320820905ae037c551820d12962a9a159c14100061914321845f01f200547b486c5070a050481186cb05aa0acc2b746cb8d8a0e6c0a083850c82190c11885c915c60e9483746c5a0460e140a0845f08c608a4118856f05aa2a442b8905a88c7191400180f901261a3407d8f150282190416b82db05ba097403286ab0d5e1eac3cd86d10d86051c0668a8488bf117c1c2c14101be000c2fd85ef0c82088c16b82db05d63f74145414181be000c322864302822aac07c8017070a0e5c596438581be05047f08aab0c8a000c07c8093002a0e1483f902308c62bb48148aff0d1615c459a822f0d8a1b2c0988b330fcb0f0c85246cb8d7e0192362c39b074a3e9c59546bf8d5e1e6c361902d0199118e1c290a902830e140a082bfa11a190c3228e9301be000c32582bf155e03e400b8fc4857f190c322800308c60afc52a80f8857f037c00186450c822a0c15f842909922ad2231c003057e296c00b80d0857f192c7e14141a046050415f902908463c545338141057e40a42118645000603e404f8093002e00541c2907f1e2a412c23186410d7e2cdc54b8a7d00421b14032839b204e13245a146c58d561abc3d5879b0d2a1b0c02180cd069a097436246bf82820afc81484230c8a000c07c809f0126005c00a838520fe3c5482584630c821afc032839b074e0ea478746bfa04640a435586af0f561e6c34a86c30d7e15c45818a771f6e008412e8043069a1b160cf807106851afe35587ab0d2a2a0459e802100860d341e2c541068d0afe231838501be000c322864108be3c5415f812f03723b9454a42bf870a118c15f905b140d0afe0a08ad1070a117c78a907f0c8a000c07c801501260f1436281b50d960afc1d486be8d973f440e98645000603e4049868d01f641fc78a80650d561abc3d5879b0d3e1b0c36581ad212e011c52c81ed1f791b2e54687e515cd1b1636290b3141d118e0a083852046118c81484231e2a41fc2b78a670846191400180f9013e412c19c8f2b0c8224fc3658a7d0042019435587ab0d2a010c1ab8b4110861312365c64500061904264904b00ca1aac3d586d10d2a408c322800301f2027c34680fb076a1b2c2b88acf14bb0b7c0a3493f88463c548118a870d6641f42b88a708d671acc54e456f962a2bec2b88b1a88c705041c280df08be118c0dc8a650ade210a231c38502822b4422f8645000603e404980151e2a41fc32083c509920504568838508be3c5483f8645000603e400a8093078a29741c2845f1e2a06b449f43c58c8601c40e88a6082830504852838502820f1422f80030c8a03e400b846315de295e29c834a88c70e140a083c508be000c32280f9002e06b41c28b13217a0d2a22fc0df1661109e231845f1ccd0f160a090a502820f14532838520fe109c1158a572135299606f80030c8a190426481b894af0c041d28fdb00063c5403286ad0f5a19f45488a5714bb3e8c5444a578c8a000c07c809f0126055c0068021035a29e2213c6450006190432185c900e6149403a85cd09923f6c06f81b921360e940728426878b050406f8ab1070a037c55380030c8a190426480df074a083c04081b900ca1aac3d587450b9a2acc1ab83ca82830e1406f80030c8a190c038839b076e0f0c1e08a1303720f1478a80f9002a024c0e8868b02822c4c54a80650d5e1e6c36181ad019a40b45774141870a01c43228003078a03e400a81410ff714ec0d0468ba1221a2c57d46cb942629dc583802120f105061c283b70282109e52b8af282830e6c1c28fdb01be0f0c0dc83b7142605021e2c0df078606e41db8a1307820e6c5538ab3155e083c0a0438581be408c00186450c86173c1e28aab1fc22cd407c8fcf002e0e1410b8571165a3a4c1cc8b2b07360ec41dd8a13165e2ccc1ab81310ff50e161e28385043e2bfa1e2c5cf0006191432183c5084e40a411084cd072a108a213c3c501be000c3228643084e1b2c7498399155e1cc600b80f88d97109c2e78ad1078a000c32285fb0bde19043988f15099a0a3c264821f1e2a037c81186410372283c3628fbf0d962bc454b866104be06ec12188b68d8b191400180f901263c5481183a90ae22b94545825f019a1b143c586b100ca01fc55e4a0f81be06e4322800301f2024c78a8b4d14da409c362878b0d622974032473180062ca42114427878a000c32286410992173c56883c501be000c32286430372109c1be8399002e0be41848ee7155a2adc7c68353075a0d04398879b0d5e0194430cf7f1425109e2f785cf078a408c00185fb10c2283c78a84cd051e087c2138a650ae22a1e83a8b4294cb3c545384a5d80fe2b3a507c0df00062acc7b7842290c3173c19c8f2b01be06e456883c52046000c32285fb0bde020c4308f1501f213341478093043e109c52e80650d5e1e6c3618a6d08523d22430c08306723cac06f8ab715462ac429380e4899b193c3268645141d108e06f906a878b408c00186450c8601c421184cd20520f145a48ac50ae2299459b83b3167d0f1603885cf2052218478a800310860ce41e290ad1dfe2d1a1e2c5d90789294e545901f1579218606f902300062acc55b90ad1de1133606f8423108606e403885cf2046000c322864315a2))))) (q (q (q (ReplayFast.packedGroup 6 0x191423f45878c86161a240c6450901120e322848288fb191423e45238c0e148a20dc6090835105e30484168827182420944198c1210622c2c6430b09162632185888b03190c2c0463f8c0a18fa242c645090905061be8140837304ac0dc46df8006225a364c30f1d011b160018a488d87000c52346bf80062912359c00314811ac60018a3e8d5f000c51a46ad800628ca355c00314611a360018a2c8d17000c515467b800628a22b9c5090035133638187910ded045e15381fe822b045c32b8114860b1d141e64303806202f215bc5b30ced050603285fb0bde050478a86c4828301940a08ff50cb9064638d87428283197412e806504461904175907105ae3e4c09f8141056e09740c880650446190417582d7027e019c8388f93000628d45248a37074e084c0ab824f03a606fc26686ea8323050403282230c820bac16b813f20e23e4c0c882b7a0823e4478d81d3000628bc5188e71146628a404d802901fe01e402380e70d3e06f63d586c88323000c356414180ca088c32082eb05ae04fc037806720e23e4c11a82af0c8a190c5448a83150a19ec54d8985074e093c0e9819115160504109896f037e285c37686f105c21e6c3b2871f0dbe1d043d98197070e1e5430a8303060a178a0c8c06520e2088c32082eb05ae04fc5418985150a193c32686451f22046c52880ff11050506320864315161acc10985d10b922a6429280871e2e065a032c65d000628f40018a4302821afc814868b0c9e0bcc15b8f15000628e47cc8a2d146204bc16f81bd145602542b9813914920e9c03286ab0d5e1eac3cd86d10d860534066825d094a06422b9c0030c8a190434680fb028e1b5c3c586b100ca0e6c1d384c9149106f60018a371472193c32286410c963f3404f8a2904063b9c0eb88ff117604e4463856b0ae606f452446bf856e3c542fd85ef051e193c0a082f3052515b604a80cc8283108c15b814101b21c442b690290006290c356ca370b9e15c452541418ada088481482b70006290c51b85cf149605043408a490cc215c47f5468182720afa0a0c003205228dc2b883a9042a28c4092814100ca1ab43d686eb0e761a0481881d3037e002c1c146818d621e2c38c86ad0f5a19f410a80031462049412e864505ba0b043308a4902723e1407c8ff11482024c04f8a33060228ac0aa802d001919760018a3a8adb108c15b8f150bf617bc14780d90e22000c51a8a431462086409285cf14960ea42b88a371fa241047c881d3146628a403c802905650ade15b84268acb056411787fa88bf019c03584c8856f108c15b902908bd13363d686ad00ca17640a042b7884e0adc211446784561722230c06d09910dfe0018a4a856f1af449f806d0c9e133417986bf0c861f9409e82b7039a210c0f6837f15762afc0d48ab886ff074c2fd85ef051e06447ed812b08c20b7c042890d06fe1bea230c5fb0bde0a3c5738b1b1fde1a040c8846108ce190432e890c856f17ec2f7828f0c9e0bcc82382b703221184233864105be243435990670ae215b42b28ae504be244430b8e668fcb133435f886116361f9458c493f899a1afc32f893f10c119762b685650cba244249fc6450c82132432586ca90c3193c26682f30d7e000c3228641149628c47388a4905be19844b948438c9e192c3218f3b03991f96322864108ca3e72365c3b50bb51afe266845f0c8608ac0e8815b0cbe000c7d98a348d7b000c521465f800628e22b7c6b100c913360018a2f000628f40018a430b9e2b4422f90411f22000c5258a31146628a41d4802900f23e0a22fc003053e28da213c003145d108e0018a3c870b023c16ac3b300e50afe04790c68567414c02541bd8cbe109a0a0c0031462021c52240df946e000e32080030282037c159822d05ae0b6c16e825d04fa0b5415f8f93037a0eec26642bf857e0b560a082b30006190411682db04d60b5c32782f70846050415980030c8208b416d827d04ba0b5c16e9029099a0e140de83c305a9108e0a082b30006190411682db04fa40a406f8f570fca108a159c1410006191432086430566117c07c8017073201c41dd82d705b60b7412e81bc8567050400186450c86117c07c80151ed2117c78a814105660e1416a44638f161af21c2c0df20463d142b88fc08567050400186450c8208c416b82db05ba097445581bd8c8a000c07c80930d1a03ec78a80df037a407c0988acc837b2a140938a9a81bf050406f8861037a0acc84686c08567050406f8861037a000c320822d05b609f412e82d705ba40a432282b30d1a03e435f84cd01f6024c1de8a53042e0b52159c00301be050443086cb037b037c00186450c860e1422f80f9002e0e64038839b077a1a8423140df8282408c00186450c820acc814822d05ae0b6c16e825d04fa037c50990990ade1a3407c907f01f6024c2e88a530ae20b5206fc1410566000c320822d05b609f481488430c8a037c00180f901261a3407d81410c820b6c12e82d705ba408c0de8a5281bf037c81181bd1549210e0a082b30006190411682db04d60b5c327884305ee1afe322800301f2024c00a868d01f60504320822d05b609f4266806b07363cbc03286bf1509210e0a082b300061b2e320822d05b609ac06f8aa8856705042fd85ef056615bc78a907f0d8b40dc83982eb051515be03f80df153d0ace0a080030c8a) (ReplayFast.packedGroup 6 0x31a7b0c7630df93d7e3ea80b510653d662e58eb09eaf16e47a9c6270ce13d3627985109db7177c76d4f4b893a13a27a4c629058e19d27a3c65505e53c2632a86531e112bfe27f8a3315fe16027a2c4ff0386160a7a0c03500b53cee5cf8d8106a6360a798cd751b0a15c46c646eb8c4e1baa619c1db18653cbe2ae8452957f184455f4f2d8f3e18ca795c4c10ced3c966398c5f01fe2fd2788c7070f5218d2787c5131e071d943814f018e763f8a77fcc6f01fe2fb277ac6ff04ad3b861f083fc9db70ff466ec25918eb1c1c3ab45318a62180a60fcedb19e9303e6078ee118ea040460f4c0f981e3372348c6910f513bc6253846a982b041407e8c148ea71d4c3874ee98cae0bda772c5b30bb5303e6308105181d3b8607e80ff17ed309e0808c269db730e407f8d189daf089c0b081a09d2308843494e818bba17842174e7d8b1e16847744e718b1e06ec3d78f9f0541399e0b381690c05397e1058fe29c972c9c15580549c8f04340f7805a9c8b0e9c3b74e438116079c02b4e0b826e03c26ebc6150cc93756737847f081a138c22d4c919bea0d747064b4d99460d7464f4b4987820d225a3c21f03c62d160ad81c88f731ee43ce4b439cbe18ca506ca0d08d52d061c88588967f0a4c31f4b3d841a08446484b3b803e012259cc46507012cde0eb8aa0966b00dc0614b3384460b42430c02f10c12cc62b885aa965f08a40394b2d845a067a35cc35f07f21ae40214b2b812a026c5f446b98d7202da594c59b00ad2c8601d8b1d8a42061a58dc03b00352c663158602962f082c0aa81d5037d2c5609a80a501ad2bf61dc8afc962704dc11482d0962307dc587c08b00ad1c867548720961b06546bf4b0b89e2144a584c3df086a0ff2583c49b0cb12c1624d8412818f027c07840c1818e003c0604b0389620e4a580c3e708252bfe1158e9495fb0c3c1a24afb8c8a196257cc5990cb12bde30283378556166c32c432d865a004c19b4af380760cda578c03506120cba577c49707ce1052576c3e708312b9e0b6825695cb0c9c20d4ae38e2a3aa412c4ae18f4218ca56dc4391dad2b5627f858095a71da426c47538ea60ff2568c60d0c692b3e11482d6959b140c280801a95970f9c23e4ac98be611f2531c24314c52b1e2de85bb00e62b161ec84e8958716f40394ac1a01a0b8a55fc43915692af63d78f9f05492aee12485da95730abc55bc5b30ce52ad6785863495670ed4558c3d900e52abe1148fd2955b003c0c04aab860e0da41a14a3b828e28ec0234aa9806a0152553c037030d15b60138079154a15b4539869e954b04140234aa38a0a1602550c07b00560aca54fc49d023925b60128353068225b40214a9d953a37641af8dd4953b0d4c1ac8dd6953704d405280f0953311dc72a4a978a420cc419a8377092e105254ac0f101ea02b423e4a93806a015a548c13b01a115ce2858572951f11742604545876a131a2a1c0170142028c1a585430a8a180a546c50d0c052a2e24f8658951318a4338431386260c443014a8787660d12542c5bb0ce12a0e00f8a3c899b13340f04a8187460e7c7058dfb0a720dac1a24a7d87421dba53cc015017929de176865894e3097406a4a6d803e0d745294a6b86c2010c533c69d0e860f3a532c557053929862e086709467164c5194a598276088c175826d05a129562c985b30b09294e3c9804294a3175c32c4a4b842e3de2524c07107b5291e09f82d0948b022c8004a43844604fc15f4a37827e28da520c4d7079128fe2da8072947b012451dcf8f0da528e61df834a946f08c473e4a35877e0d22519c4ff0b0d28c635d86a2945f04ec3ca4a2d860e28ae1df8342945339141d78e428f473eac35d87a30085285e12b8a139d6a0a82370c0390dc1283e1b78342940f0ecc1a1498584ae1bfc38f82e092e7135c0a4496f86d60d0a4a5c3b307b524fe2e9865883f7044432c41f983f607e432c4937811a044c02a49118aae060a486c019066123fe3028658912f1dbc798486187f202da100c20105a11a1605b846388c61a123f2c66f05a51eee183834a8f6f14941a5475b806601520c4ce830311130e1e084c2840308c433841fd840219540fe45e38eb6178a3dac13b01a91ece01987b1811a01523d6c03100b51eae2cb82028f4710dc05b479b8c921c8c171430d861a0c2c3014799825a1dba3cac09d01a11e4e34b8f8f00911e46387828d9d52095a142c2850bea0a32072c3a501c91e3e04190c08f1b0e84840478b806e3a423c2ce4b1c8d15b6091856c8f030e7c8444003800639c23bfc03703011df60348f46856f190415b47798f461df2386c7a30e191c463d987108d771e6c35d476f8f563c0233cc7ab0cf11ce63d587848e4b1eac39c47238e4a1c8a38bc7250e2d1c1e39287068edb1dbc3b6475b8ede1d6a3aac76f0ea91cde3b787368eef1e443bf47658f221dda344c7bb0d111d8e3dd87808e9f1eec3bc471b8e361e3a3a1c71b0e9d1cae38d872a8e771d943c647278f161d8a36bc78b0dad19f63d6867c8e331eb439346498f6e1922388c7b10c911c3e3da86488bc71e642f146898f26178a006c68900191a16342800c8cfb19f400646798cf2003237bc09b14d51bc682f8f2a8ddb0ecc49b46eb8c821c3a2c1c6430b0519de32086768ce7190433946718c8219c233ac6410ce91056304841488ff)) (q (ReplayFast.packedGroup 6 0x450e3078ab4a283168430a8662a27f43541ca513d8916123c4e34a0b8916123c5054939888624e289dc58f117d44e65fd91378852300a294c33f087e18d43d287770a5144d630e8688a1a713dc2d090d2a26733745844e53a0aa394a898c6210ce1144e289870304ad144e27987650a25449689191249cc313cc730512f8066016a896c17b04ad3dc618a8f70a24b44941c9512b8b1a44aa891c0190026448a892c07100d644922bac4f70b4215d24eec9dd0b22237a895c58f11b544a60588edaa24f17cc23f5125849e4352891c3170612417a890c5230ab20cba88fc443223b02d476d511ba232220424889baa233123c24988848f3705143cd51178762139276dcedb1e2144560d482e0a22716344ef51118c1e18ca887c66105c143561d890d4a21b0ec41c9510b8c5219d2884c0b504b1441e18783b9072544161f08f2ca20713cc2c687750a25440611885daa1ff173433850fd828a211a87dcfd90c6943e67288413082a0c2405c801a9c8316847204ed19da218da857c01b017a42ba40cc847088e206287bc1450fb13b3e38a860d1d9d43d615388fea1e7027c05e50f181c20a92871c06d00de438a877c22921db04dc16b4ad38ebe2b4a875c0170026030a874ca630bb53cb627b860f14be3cb2756c2b51fe63ab415050e79e3e1452872c6270a91438e0e8801907311e863d087bea1c33adc3324ae1a0aa18da3c1c60d15c21e0a720c4ad067e39025a6cb4d16c5437e37e8256a1bb02d43ee4fd99fb21e7a86dc6211509403605a87c885cb0b94806863295b70f7c56d50d98026061a86bc5e50cb143561de85da9d6b0a9475a82568f731ee431a50d3867e14a256dc0b50c222b6a868c17f0a451e863d08ff2a00f1c4480350cd8882110c4d94e618c1a3982865cc7504b5266e21d899aa067065481950c98c4219d2863c60d156943163088ab4847b082c11e4a9780762a5a520c0831481430603f81488a870f042a140e58106039281bc097206d2bfe32a8afe9653023459450bd80fa0122552c027154929b603e8a6c8f1b021c3c64adf874a2b7a7ddc2171f7540ee00f903aa133058c84c50898076422283cc39d20f141de09c9076a17304e48335071811641c2820c02720813d162cb8f449f3b02947ce50b785723af2584c48f1611392e0468e4a8efb022c3be50b58c8a03dc00b864301ea01bc1cc813700c92b562ca8ad49ef704e47bd50738a6a41ca859c2291d292a6609c8a98926f00c449b4e63844e398a858c39507260f9c857c309083142b61e190ab845601ca854c3bf1555429e20c80b104b54296225863ea1470b1c7bf417582ea1644585509d8442069284dc015001e061a84cc2670345425e0ac81a2a12718041455091878604fc33784c48de7055c3794ce5806e0312613c48b0926220a60bcc17184e3392847c49b0829423630d86110c2e28927bdc0ad1ef529061b08a40a113078c842c52102b60612840c49520ff0f9c23f507d8272031a83dc07d07460aca5a5c60d169541e617e8380a08b14e47c54d7b9af606b48224a8985ae2a241685077877611e4262486382e605e44314337893a0cda83ac28304f63b643018317003541ce2f885e90bee17f476c8221034141c60f3803500a541be04d81291e650fee24583e107f5416e24583e120b52d2e5a58662a0d70524816d02d0db5419e23c80f2a0c709bc1328602a0c3138c32c505f8302148a51dc10500f228ea81cc5ad05d640e282dc75107f541661f88602982f041407e8c16a0a717cc300828ea097197432c504981f60fcc05b5047856a403a822c1ab1a8d41060829040a087055c33e504180f2012281cc65b05b140de0138101016d28c6013807914611cde2fe841886cb18c439b8364a063127422d502d8e860f32347c68f0c6d40a639b8362a04f409c5de835f1bdd409e1ac83511775408e25184e6a03f0d5c706501d86c237f2809c5d909d940462c8817b04b6145e7818516a01f1ee47f950019f2a0962182c76f06093ffe83b80de8283050435e4ff59d0214a27f8c48b1dc13fbe2be81d09e233c4412c4feb9a3e0d5c68e4fe98a960cca5afc52116bd3f8631886890f393f76279858d0a251cde39b87a68dbb2b6436e4fdb9fb606ac0d78da10bb235f27edcd3d1ada06b42ec8d489fb31bfc12d4ce186a637ca518c1051461304e6098ce10202308a609c10501fa304a57cc60715f13b5630686629da70ad476a4b7d880611425aec17904ad2d4e769863696a32d445ae8b4f01fe2d6a5a8cb5116a604045be4b51820a03f45a84a31809228c405b4fd59f9e2ef27e9c2a704920bda7e7c35706ba37ba7e6c59d1d193f162ce86589f870bac2e78eb09f832f8c1ab8e3c996b108465a496d85f625b26bdcd3b035e35ea5dbc1a903562eda7dfc719063d3ef615c8ebd05c23ede39187c29f67196424f832e9f5b078c1274fa9893219626a1c1ad0356350a7d3c1ad1b81178e30d85e31d913e8e2fe860102d53e7609a80d09f23127c2094f8d8026006472884169f170f041a24f858a821a4a0e5c16103d2164c0e54f8380d601a433785c89f030c241c84f7f8c5219ca7bec21100f63de27bdc47701f13dce76c819e9ee30c5c3014f6d88f239d2379c213032d08f6293857102ae08f40df86f30e3616a211ec23d1e033c042d44f6b865600dc2914f638216) (q (ReplayFast.packedGroup 6 0x3b7c32c4e4788ce47542cc8e470bb5475601a8b2691e72344479844111cd230682388c0a287475448048f591ea450c460904711fa168447c48c19182230a8a1cb4b11c123d647a890111f639348f891429c8f119c723803500ae4896034806b0b91391e28c84670b32181c3218ad50b0e167c2e685b50b6e391a901d1d313ed23ae47984a711d540863d090209c8f072400c81b5006a2a4c1978067093e1964723849f240613a427684c90806120a901c4c70902489447192030f42234421d88f2a44b23b425488f31d5a22f2476c8f5094a23b2901c8e31696408681088c49f673ecc90144678a42119a8f3d1e70b05488e129801aa4430ed41ed423d824e08f287cc22f03413b7e76f806488cf0aac2cc860721f2119c5788309093e2bec1cb521da3c60a7432e446788ce127c15585990c0e0a7482551ef893e0f9c241810915dd371e6c58bc5035a371a487c2bd121d119e87c803508ce0aac2cc8607065e006490e922103fe47bc0e891e304520192910c2430342050432c51ef855607fc76b91eea43f12a44d4521d806a0cbc00c804f0556127490d8243241f068422d920ea43707fc2ed8a4903a1486609d82d6a42f0f6c2ed521592c63fcc909c79f0e260a928f8c48f138943e601a846705561664303864309fe2b542c191e315e2071424f845921f13ece0d781a9173d119e1558599143247c42cc86070456119c0e8806f077a006456780651f6528662ac8557143148461ed806701f22cd408a520b87c612b47644a198c86165c30382ab15162862904c49f1ca2006c05c8414943316c48f381c5038606d415586070b2e190c2e781a10cb2127450c9211040e05b49048999241647cc4b1520ba0aa2b42904c953230f482c9049186a42312740f6920f9332483614e90319b12354c0d58bc29433190c3038597055640c432c4a118cd2375c50884a71431254e57089ec927b24f4499495192a225544b4844112f525464a884450886254a905c9b7140a110450f5209888a110c4d55207856a3962902cde91b8a0b7c690483d895212b441e51a7886a469a901cd791a862eba900c255061947fe01c80c2920f0af44835021856a0a8481086688e1b1c343df51fd8c4a47e28fdc0a10146180a8fcc253050d47de07c8114a3eb126423e51f384ae0ad450951e78b2e0aac8f391f18b9e07fa8f3c54b02fa479c2cb82ab0c0e190c2db81a10aae15642e78659093e47be2288999053a46128f6c62d0c0547ae25389cea3d3110c5705181853a46028acc6331fe645624c2c2b11309479e30391e58b2e0aac32191e3893a19623d0c7a11da947862cb8643093a3a2a8efc83b086e207a8a2d1451389477621c8802a3b70fb41c951d9887e255a8ebc439106d47468e88838a3ab10fc46949b5887e26d28e9c439087e232a4cec439087e26724cbc439087e265a3bac31d0ee9474621b881c8a2f145c12b51cf87a61322581cb03090535ce14e82849ad335046b485711ae5473624589c0941b0f4c276475d8eba1eba331c617095a0f8c5068662a397273c24589c2a3930c744c951c7896e19da8e2c49d158e19c28e1c49f0829470624789bc9fcf1c1c3d48fe6a37f110c4e051bd9d4e0bda289c58d0a251b6e3a186da8f7318343dc51bb8b22163447e51b9a0320f228dbc7250d3d3f863098fe094171d643ce49f9941627e285bc48f091227ca422c4a510893ade85b8eb704ad23062d088c0a36b13cc2bb51b382f2144a8d8c22b1d6146be75883c3219146b61dd84c09e1f3c3c12b512da25a2352895c621167d277689589dca3570c4c1a551a98232046c01880c2a34f10ec40951a5886e205a8d1c06f07b54686038822b1e55467e05480d2a33b189c339475d8eba11aa8cdc01500320fc28ccc06b098d465e1dd8392a32b462c86351938ebe3bc28a4c4a30ce944f689e9148a323184c7fd518f924e163c459518d9382163c46a505b802200641974b19a0b6462a27ec60709fa2c628c5c9cd0b1e235a778c3e11de146264eb858f11b122ee25388baa30f27e422389a0927b24f4220891a92cf184c130495192a2259a170c23b05c125462238950925b24b4222891693ef213440e8441107126a64d48a1f143a286419f85a11c7d26664cc8435087a20e24ccc9990872461a4ccc9f7087e26628c3c437135146166c48bc3035a37128c1c60d0c26183c4a3518181a20a1282fc0190026140482f517f87760ef48984e2788b2104a694c43f102d34966928e2709ae34a2692c4d1099e3492712cd271c4a134c714517d80e213028bdc0b71e4205228bcc309072539364f5858f11c52b4e2528ad31c9945de4f4858f11c145d62568ed4a2e705b47cb51719d0606028b7c17304ad45b618483969fb33f6431b516b9e062c2a8b4c9cf091227628b3c55908b145962838602a2c7093c2ed51618116176a172c14505c9457e24b83e708262bbc184878380720cc22bac7830ae944962cc9124a2bb05cc47a515b8c1a456630789e68a5313dc2945157887e233289dc58d22754556787825aa2a7223424889d8a2a3274c2488886a29f125c1f3914d807600dc20c51238b32448a8a4d14913712aee2cc8395072e0ec41de8abb2245452e2cd8aba9d9b3b343194f4d846a43525a1c58d16863d328a4c4891375272624589c88eeb1dd47a65147833e15228a2c48b13a1) (ReplayFast.packedGroup 6 0xa6422d82c3058a3d444a9918713b6265c8a5922112fd265e8c3845b212225fe4228f8692e317f42cc8583146616d44b4c3150721254e22d82490a96254c4fb80730916452c910894b243e3e1a245c3c309163e1a4a9c83d201d24b682880330302015c59380190116176c914858724491c0620c85f30c020fac728815908cf0a2c5488286837f1c040df849f08ce16643038953083224b42fe852292a7044490e492d8066181c38081bf093e119c20c85f907ce07e459384e908be015a48ac49f1c4d23067288e268e03181c23381bf0b321c0422c849f082617e432c4701837e127c233811108b2106a245c4ad095228221f0c92d088e245211ec70104ad06fe11e859908ce06fc24e83e1086613b459380330a4613fc2a585751182122c72689ed228a1c443cf91588917166423381bf047a12741f0843309da2c9c019852309fe474423381bf047a0f8421985751182152c7f9879d1cae128c4cb899d23a645042c79007091620d2460c49d0b32181c32284b123c604342768b27002600cc1c985230bfa120a2bac49d09cd0f8611e81bf08ce152c2cc86070aea148c2fb850109fe478c086895307c227b4726914521890f864a984ef157a23048bb908d160625c44aa897f12d20f842f14b03a3960ad47714abd893a128c50fc45709cd2306460897782e62b824a9c5fd093a2c0c23f4575847a06fc0198b27093a115c2764567845a068211ec9991b72159c82f81bf0a9608f42ba48f58462172211ec03303020564828816d0932015c033806b011648d49128393068a11444a984c7090203644bb88f5047a25e66f08da7035a2f9247ad10f11e925de6998e2b047b19841d78d271ba238746da8d8f047a388a2bac4670a9606fc6dc856720be166430385230a06287c2fe8499157a3b848fa847f009a0df41c980eb00e2093c16b8dbb08a24814254918912f225ec2ba8976a40b0a749024abd893219148cb8abc9b7723d406c8dbb221d47ae1df8344a21f485491681bb130536ee0b9900a943f17f424c8e4d1b760e4c1dd847f01b2287c31b879f12a61c448f8915c9b7712643228abda44e120a50fce4d143e1fb48f88abc9b7306fc233854b0b3213fc29189990066015c0348693246a022c0b6845112a636e415a905515a2258a6dccdd1179e06b46c749a99b7619846dc40e981d204623f6c7ed1201245e158894c8acf159c0199247037e152c2cc8b2700ae22f604592308acf491c0df854b2496159c45dc951247622ec0b988f4917705cc45d88bc8acf152c0df905f248e492c2b3913d0b32119c2a581bf248e148c28189172495159e11a808b0b9e093c111899900e20d1403684c508a2443c4d491eb0acd443e7f990470f521c8c8878e2b856a38aa48bc9170bb602341ed807103420a746a149178b3e26649039177122e1eba925d247037e27e68c389f92493393486289eca48f417c0df84670b3213fc29180332452486a922c2b505c548f691e82e0a453015c0358390a43713fc2cc8ad50b0e056c723505f837e119c2cc905e9fd70e3c56a4f8797c6377c0d68da49dbf26742c790069a6734cc71482df1bbd159e15a8e2883eb3fac5c541bf88ce152c2cc860703a60aac2b3921b093a478c32185f70c8a148c1cb81ed03ea3b7c35e806501be176c32f837f05a61b041058a870ae2097435786b302ae3eec7c381bea4372664914851b245213fc28182ab0b32486c0ff9073241b1144906521b809e0aac0f381d10456486a921c499248548a64cc859908ce148c0f691e702fa159c028854b248a0d1c91452458932006c921c3ef01da3b84919d197090548a60b692289dc3126423f80ed00352bee1f183df13e1159e15585990c0e48744cc85990a02119c29181ed23ce07d40b682ab0a9648cc57d830f06223b842b34afb8c0e1664233854b0a02148c0b681ed03ea479c91982ab15f648a2920c0eb08fd48ce0278499246648a6228895324762b8412b86fd1cae48a42cf89a9247f0ad47eb52339692252c2ed4ee1946a47d22b3d13d12a648ec919900b01b204640588ae104ae47cc74287050ace1d545008ee1142948f677a871ea477415c4b1523395c248a612b86fd122f395c15a8a10922b245448b84431235119e2a5846699df18ac5d5d2230c05243e15a890e961f0084021446788ce074c01a8b0f0a42119c0e991d50b32181c91485db24660c2486a8a9322f2296c91a857d23c6043414e923b175633bc0ea829f19cd33be14f8cee975734fc6d481af175548a623381d30b32181c9198af106122a4c0358a5b1f020f9c0e98a9300d6019c914523b9b5e352c0ea8dbc9f6716640e78e4715a9350e7d98b931a8634da919c46703a62a4c8ea8599247648cc0da896313da05cc8f94d29887a34a291dc46724564562866c17312a542de0b981b09cfb11048668e7d135d27e685b89f8a4730a2c91bc0a90c0548d6034806705ad48ce5199231a44a176a917cdc51aa607546d9522d9fe648ae3cf86ff22dd1fb60dd8a2688cf00d42338b0f0fd93b3615a8ecc9c8f161c2db81c89197233422188ca8fdb119c2cc86071c8e2bf45788309152601ac52d8f81152601a403382d700d6127c8ea922b09d2176c251859f053a1fb43d088c511a223e419f82b51bc948ae1f39229893e131c23f9227821a1962460c8c11695488e12892229dbf)))) (q (q (ReplayFast.packedGroup 6 0x22ec15a86a0847f1af411f877c8dbf024403944c580da3c9a211c99703710dfe2e78ad4837313fc2cc85230b9e2b542c18309043e0e440c5c06b049d043e00185990c0e0aa4087849d23c6046c08e877f1eb629fa087c2a905ba000c2cc8607021e127c32c86430c8a062c0e98249037e3cfc101817d00ca0744812837d21c64354104837f0cbe108c36f84c5075a3ed40dc86fa8317166424f877e81bf3c6c0c581d701bd23b601590bc8eff181c15486590bee23b43bf8522821f0aa42cc8607021e254a4f8c15b039d1dfe154811b023a25c43bf49a9a43608fc35ec5990b6a435456a410f8932193408782a90006166430386bd049205f47e9820305e608a40e884ff053209bc13282c50c0626a42da85cd01222cba4d4d14b15aa0ec44b446bd93321af24cec06900e2485a4cbcb4712ff166427f85cf0b0524b609b80f88d7b043c4798b35021e23cc24c848702da0aa4001811501b203e409b813905e62d1c185892d0d7a20ba496c85b0fd606ec75a46bd88b62d1c185854b0b9e1af435048f3802a2ab2087c2a90006166430381bf021e1964321845b0d8619ec356920303b6076432f80df048a0732476c11b023a25c404f8f5b00720194378c309003519fe18485e7a1aa0e42245c3970a020c24291410f8932121c2cc8003055206fc2a5848b05e20abc2f3877d0de2461c476867f11e6043c73e89f08de34924350c6a1125a1bc4470477d8efa2b52245c999091523b68c4900713b119fe221918d200d122e2cc8003055206fc24c85e7090e122c33f877d249119fe2cc82a9037e12642f3848715aa4922245c59900060aa40df84990bce152c33f845b11da1df42e782f3055e23d4135848a91db166400182a9037e12642f3848715aa1a8422d88ed129b45dc47081730f2123b649682af05e612fc476492da01e129c8ca48ed848a0bac2ec81cd1c4a1af635e89a88cff166400182a9037e12642f3854b0cfe1df42e782f311ea08c47cd477d8b3213fc723870b80220064890467f8b32000c15481bf0932179c243854b15aa1a8424384990cfe1c2c86380d9231a44a408a46a18d422762385c67f1fe6431c3cf918d2326462a33fc8e10cfe1bc60878e71142919fe15e89288bcf166455d912309fe0c2c8908391002201c40e4430b89fe16642c185870b6a08fe8918390837f0924103418185323f4a001c1bf055216643038003093e196432185f70c8a060429180351576019411f830b0d5a190c24f82a905d6197c37c81ff0ebe08a44b88fc902323e4c207867f0b471734276423f837e181c2cc82a90006127c32c86450c86060455d81bf0c0e1664154849f0cb201942fb8523006a08fc185cfd30efa015a11fc1bf0c0e1664154849f0cb201942fb8523064a1ab42a5864305ba0bac32f8f990df2074c02781ff0ebe24b476b89711f921abc7c98347041a1bc437d4181837e181c2cc82a90006127c32c830b030208fc3be85e6847f06fc30385990552127c32c86ab0996414406f86430bf20b7407d82eb1ea2197c3578fa51f32055c11f81091e320a647c9825d058619fc0a586d50da23ee43b781970736168a2f3c0331fa6015a185c1bf0c0e16641548003093e1964322865d03020bac32f86ab0616109c08c845902423c64361867f0d1a424420f86c4861717e424f8109047f148420c41818c0e1664154849f0cb219143218abb00c9043e8bb88e1094e3b8c30a8e711445000e0df82a90b32181c0c0854b0006193424c849d021e08fc01a8af1065e3a6400c85010616179c027824903fe1d7c17981b515aa0abc2cf85b5165e0b144cc82550c06182c4a688ed0e15253633287bd11db1c4c15045e78b3247547d98a930b0e22f211fc4870b32152c291850309fe1d7c11f82f720e611442f390308ebf0924343c1ff1ed20bca11fc487039e08fc4cc82eb0ebe176c04683db244201c40d084511f0e1a1c41e817311d91d7e17582af21f223d4228848b132e276a245c59f1cb2122a343cd49173606b469e423f85e641cc11f85e7a30e480c76f89f6847f116c11f85e70d0e1d7c72690c50fd91d7e35e86d982e6238235ec6a11fe61e7c3af860d156a46348c5829f1de11a868c490c68d0f2f3c0d58d8e8bcf2eb40d58d76847f3504675829f1ab1000e2cc854b05520b7407d86070cb217dc32e86ad0a462bc403282eb0cbe1aac7cc85e70232109c78c81210d1a026c35e84cb02961b4c36c8f430d0e039c00186f903a6013c0ff823f146e3b5c35046f98c863c4c7ff46bda10625322f3caf100ca3a647914181837e0aa416e85990c0e00cc82886f9093a478c29086ab0c86197406f854b0d7a0424213812105322cd400a818103a6092432f82f304163e6433f82c30bcd1be629081bf0552166430386f90226254e32c845b129b266436146f98a9606fc154860712a61af432684990df209247e982f30a36418c14c470b8e161e7c3188a251d662532496c07104620f6c8a546f9806616640c0850312591af6828803305520b742cc86070cb2190c32286b10cba037c345802f12fe06040e982491576197c03286bd04163d4417e86af02323e64791823f0126410c37c497f855204644b8c019002a191407c8f2300de296c03249538a9606fc15485990c0e17e42fe8659093224b40278fd320a225c42cc854b0bfa24b412482f3055e) (q (ReplayFast.packedGroup 6 0xb9c62e8c0f041e04942b790871baa0b02083c49b09da10cc083510181e242f600790bc820f162c08390c4a1c73194634835716b543862c58ab4a037041480d4b6183922d82866c13d01a9389604a8e24a17b005c19850918032005c9004e25824604140138c339866053256ec12315ba03324b9c08712e534966928e24a1070584113819ea0ff3d6c0d280a900da035a831c1a500da035282fc3b9061e0d2a828d0731d22148a825c309232d411e1d783a309b139f62ca8e7ca0870ebc2d741178b36045a817c495096611fa814c22f03494096258911708f93c3e08280ff194a41f467e45dd9f2e17747875021816a124c76d500f873a0f2a7ffc5fd08fe120c18b91969f930eec1c84fb59ca2104a7d2d0d50b6a16027ccc5b50b053e5632b84149f270b1417a47c18eee1f027c3d0290c6129fe1538a7e9ec304240794f5b9db2068a793c5410f751996010809701fa01fc073866500853c6684c834b2356006413981a29de30d9c5164ee3812e04840734a5386be294a0b4c1cd039205a42c04ee189a2049c86046b980421ae276fc4e124413b3604683b100aa004c1c84e7d89fe160a738c5b30b05396624b907e9c57065429747358ea21cd263ac2c705312c2663a8b089c4f166c7464e23855e45226eac25d053137467db92449b7715f41c94db980fe051c7d780429b6b127c7504daf8bfe17c41454dad973e149c5de4da9856209826d3c5b315a9363e3cf87511d3535de2ce87378e6e148a6acc54721f123ae2c988ea9a8316348da4d3f8c822be2552c07915492c0624b8b009a670dcc6ea4a81873a2a02693c35d004a010a120c247048201ca4dac495136902fe01c8e99017d345e3108671046243222e3c6270b8e19ca58cc1b503f92b0e75391bd0caa176a560c039065d2a7e25c84e895232b043194a1b8b762b0a50cc2232201284625b8a8493ef0b2c1648072936b12cc2744987828a124426d4951840e081412081d0927b38442148dfe922f119457a490184de180a460c5f30bea02ba35ec9b7086e2812332cf430d2d179e1548a9e899b1e7c58c918c87c304fc16b438b9312123c4c641b987620f6a0abc3e11279000e2a58002821f0f9c1f580f8800706e4155810f0b32181c14e80030cba478a001c1b900060aac1c584cd02fa055c0bf849f118114ae1cb8064871706e415581570006127c19285990c0e148410282070cb23b5c3328645072e05020abc54b021e0a740dc82ab0b32181c0ab904a847f047408d809f1669055e087829d03720aac0e980030b3203ec24c849d0d7a05f411f85e703c63a441c5823508b6173c0ab8951230e27dc3068ecc87170e5c1ca8017166a240211fc499093a1af42cc84ff23ce14ac11f8a1907162d1c00b92110bb51af61558599099a3a648ff89011f021af2480c06f23ed1a9e21c882082af36cc7038d8918862f0c709821302ae15c435348c5922e261a3f6cd7f03562ee23dec39500c91af611f82e10cd3140c38545e78406074403480710456485a295c4990b32479c11f8b470bcd13362cc8205040e148c121850309fe0742170c205040e090c0e8423f94322b520dcc54b0371071e15a90e104ad06e630385990006043c11f86bd08660b84334921d038e06e48bb852b099919a60e391d10d79071e08782e10d7a10cc11f80030b32181c3de921d037244940e383e715de042c24141c7821e1af433487bd23b2000c11f843305c2181c2cc921d037226d48a184ed09ce0f4c14e81bb099201b4262813f039a36a46d782df1a2d06e62cc84ff03722bbc580803902160c9484084ed096a071a3dec66923be1af23bcc5b70efe176a0e3d2091566071c2db85828cd3043c11f86bd08660b8433488c483c306ec0f04669a046411a170c6bd05c227b421e8a1b15220c2e3078f9485c3043c3bc87bd05c2043c27f823f0b320c2c33489628f7b266435e42e1821e1af417087ed0b3213fc3de852285c3043c35e82e10ef314ac185cd290d790b8618587bd036a1de456a859f1a520b823f6cd290a551af635e8a10899b261c48087ed047605cc266916e8aef06ec8b78f610aed30ce79080b68d7b043c0018d3315a21e7c38987bf0d7a22e2295cd270a55037e32f80df0cf51af680d8c33157906e62cc84ff0f7a148c0dc87790d7a2b542e684e909da103c2648139022934ce3f58d2792c60ad4675c17324792b4e2448ad29423433447148f9864a0fa420c48eb8b62160a462d22d11710b864b188c5056a28447db82e0918b23ac810466987ce23840b982b523e6402c12b81b501b21bf42c1847f1cae167c25186688f7f48ac56847bd86162d1c4d447798b3206e433f46658c862be2295c8c511f223f415a861509ee168433287bd0f7e1f0c37f87790e46095c88a852a986f270c24789d88e1716643854c358316176a619c0d901620452616cda9186634fa581d1f113b507560ea8dad186e07646a441d5960607540ed8c34960730b40eb8d40957b0ad415146f98cbe019437c86ac955b166486a88ba9523457412b4a2381d61b7a504c037023927e62478958932f087c0e649538cb240bc08d48bba2460e4a0c5c07103151dfe10f82250b051a860088423843e072211fc49f093a266424e823f021e127c24c84870a961a8211fc49f0932043c21189a9047d0a6e14d8de88efb019c8d146a193f2) (ReplayFast.packedGroup 6 0x415a42ec85d216d31560278206951718241558a8a98a70c5423a839898a31824627c287051604ec91c80d0989705ec2ee4b9997320d646b1490d80222432624c0e11f41311e0bc85dc8d230af43098eb30d223fca619c3c307762a8a610c64f0c9607fc37c4c1d8ca6195408d4c118c12191424b8658981f44c45218eb0981b0254091917a9817125424e80f296e3194c32b820296df127c7da4b6580662c9a475c03908251a2e28288ea88572d94215868a96d7027c051847e96d3127c20c4b678b622a8a5b2c1050d15260608280fd1815242e4c082bd12152d8609280870d692d7e11581d08c3b18740ca8da896b70ecc1a44b5993ee19d2541c4930e2128f651e810101fa308251ecc11020a337a47cc8f917f521e643c8bee92a7300463580ff18f9245e63180ff18ed23e663c80ff18c921e662c80ff18e11a2e60e80fd181910ae0808cda820f008c0214029820e00a43e64045834a06841398ed88053126c014840f09ce01140a7860909da0aa409c85d312a50b068fd80bc83973a0c55341b7a0da139a0a7c2a90235011e73381c8805301e408380450bce00a401383f309960b7471281b70396053c3ed86d50da61aec7c79037008e0b04224814b0f950b0624d84ed09ce23e46248b7083970b7424d84cb07e6112c76184e711f243345b88121012e30ca0dbc3f309960b7403c80291c4a009c02285e7020e126c0a786d50da63eac35d8f8f203640dc023834d02961f6c22584ed1d86139c47c9017219a32c20a5c43f12ed00a603c810705ba126c26581cb09d213b422490a9085600a400f868b0242048c8718f9d0582314a014c49b00f2041c0e584ed089210ac27490a905ba132c5b58b67073e00a443c8b5880532dac8548b67073e01e416e8f9d20d2438c00a800f002e04840a586d30da23e3c3b781b7008e00a45af8330836f08240e981b716c121e6091902d029510ae02285e70f950ce61dd8f80839701142f3810703960ce400f842b10f204840938c4b1f3a31b243cc079020e01142f381cb0672007c16e84cb0d1728f40a5442b85ba10ac2708c4911f2311c0908db88857048c6dc4339867213846248c5b16ce0d9c3e543398936139c5b784490896100c80b8b6708522d647ce8b5b210234cc62a8878839701142f381070936132c30481cb1f3a23e4219844b080613842158c4b0672303c5ac43398856007c03c82dd02961b4c3688f8f008e074c7ce868b00f20cf45b2876f122e10a419c8caa922f0ce4627442b9f3a0d3480b83c70636314465687db08563e1a0e5c34d202e01e408382dd099618240e5812102961b4c7c7891716762d9a48bc2dd00f2041c2658609039604840a586d315b22a0c48b84e11892316a48bd08116de39bc1d5891716d12a0e16e8079020e132c3048a830395316e5b6842116b131562328b689893126c270813d082a0fac0684a8382422a0c0a54b819f1e2cea19cc20f0432085419c9129190e398c64941cb869a405c345807905ba132c5ad8c65003e0d6463584e118da049c1d5814b0da61b447c7876f008e074c6408c5518c2086410a8c591cc6316a083c0fb01fe04140839115069a2e0480b8c67039623e4635835918c9072e6338107222a0d345c09017039603ec07f9117020a126c304840309c231246328c6d18aa32062148c4698ab04ec3da80d104da09f413c8281001e005c91c85190661312e093812318a9312607d80ff222e04145b2cf9d069a405c624813701ea11f41848b65152e312c2148c97035e3202625cc9b035e3212624c13701ea11f41848b65152e312c0d78c4898cf041c88a834d1702405c07d80ff020a2d9c5ad8f9d16b223e42708c0f88522dba47cc49b11f12e0624d8107222a03ec07f81cb081e139c83e8b8105ce3bc46078b7e98bb399c74f4c0f81fe3c3c1ac8cf89703126c07d8609020e03fc88b893e96cb0ba452848f989ce2a6420a41cb820e072c19cc5d905e9072e07d80ff222e041c24d86092252126c19c84e70c12132c08391150896100c20781cb01f603fc88b810505ba3e741a69017081e100c22584cb0c1223e45c08b65195632a42148c4e97030a642af826704e614d43014b659702303c5b283ab16de06b46474b65841e049459ec0791e5123e67ce834d202e126c265860911f20cac28c85cd0532488c301827316ca04945c0833d167a303e625842919352cf603c8b3d1e512d9664a8b65035a322a5c0cb67192e06b464641cb81f603fc88b810500f201146368d33181e319c09382dd029a1b44722820f0432085462e8c5918b6072c53b4339a22a0d34083810501fe03ec24d84e10672105480b8a9918ca2d6c1ac8c6a867303ec83e84cb05ba03ec07f9115020e1384304849b222e44a46788339020e44541a680ff0a420c945038b80867300e419c8521017a02746594cf180720d34674c331002e02f2659c0791962048c0a686d71702108419e8cff19e6083c2b74b81970233a40d78cf099632dc46598359196144a61768a50a22f42d42135115820e0dd4408510f86ce405a787c0fb1e1d421e18083a50681406e00f80429bab0ec48bc4107893613b4225810710590b061ab8c50820f041424d84ed081e1a2c22584e92152182480d81070cb20b0407d813901ea26d44174c5f867e279a160c10501fe01e402282dd18ca31a462f839f05da))) (q (ReplayFast.packedGroup 6 0xf168d98a4f149a349c5fc830d00860d341ab83c517f51b1e09791b3000a000401180cd17da1b1c7b28e910e6614943c08bfb0a8e301483ac3a3043a3de27efcbf7025e2f9c0958fdea0e7047c06849098776173c6028bfb17f2047c5278a4d169e45ec292852717de3a4411090c320e62fb401e8ed7213a06845f8801500322424397907517cd45ee1cf91b312d945168d98bfd073a0f227e3c2251f8d445e03f804299e333c4816c12717d533c610b83ad205a46cc7f186e3023e10a45f3914517de33c406a502d823e293c2148be701a2035412980a9203213f484d8bec9eef0d3c7bb45079a4e2fe208fd17b17fe047c8ca902c823f2d3c08f8c050a0e2fbc0d69116823f45ec5ff91b3232a2fec2838bef023e01bc10d8f791f56349c5fc896f860e25ba80bd01717e546ce0418b4ea3473d546935195a2f62ffc2838bef023e46545f3813b027a2fdc6018beb0432021c5a78357200546568bd8bff073e141c5f7811f17d6021c2148c03027e04e45fb8b2b043229ea8c3c3ab230e2fea8bdd17b169d464e0d68bf2a30f0ebc1d38c05230e2ff28c5c42917cd461e1879044a2f7141c5f781ad1f0902060408f84a2f3399c0e8516586da2d6a8aec081169d45667da8bf6a14315040d04f858bb22fca283c06d169e3e1434981a517da40645f38bf504d6141a7c2cb4f023e149429d8541180a2fec1d68f8517ce04ec09e8bf718062fac10e866100fe42827c2c541192e300c09f85078a0e2faa64bc42917f5314e24d841896830db43644507969e01fc5fb811f00da141c12e8ef9210606945f68bf10a8214ec0d78bfb180a2fcc1d690771f56041c1ab867d8bb22ffa283cb4f00fe2fdc0378a4f149a141c5f681af17e62fd42e78c050cfa2fec2a08f188cfb047c10e83ad0852300c09c8b2b1eb9141e5a7807f00da05647c2869317f6149429d8c05075a25b45908bf8833b06bc5f640cb82b22fb45f39159045a10a4601813f02a21494526915d0cfa06745fe80cb17fe023c0d78bf2833b01ac0ce816102c608b409f850700321cbc64b82da8e5f11d45a08c528cfb2fb45f384291806054403983b507762ffc5fe8b4f01970c04011908b01ca1cbc065867ca2bb14ec0b08bf102b22fb400c8cdb17f610a42108c03180228dc09f8909206e02428acc16117e205645f68019042e30148ac8a37180610a45fd854719b5456610b8c0504162fcc29d8908a293083c10e8bf3180a023c1db90c2a28b088474881a520322fb28a1c39d22530bf41c151178b9e2fca88ac2df0ede1b4412e8271053e2f9c5f48f5d1e1e024c85b5111824604945f3827d17ed438e05392369213023c5ff90e3169e06ac5f7806912122fec88881a092132fac5a78123011e2ffc03a806b00ce0d5c214810718061a5434e8fab0ede1d0c83b821717ee30143378909098d444600c806b0695438e1ce839f21bb2ff482f8bfa8fcb0bac3f250038742400a868c35706b22ffc2708c00a16f03ec0785081824a083c3b75077842a3de27b7c20d04262fcc7b78bf0a06f0edc33784e1098d40b61ce83a317f62ff4602853920bd40660d58bf504e22fba58dc30d1635405e2e78c049fbf3e745f44e5f85d62fd23c3c0d717cd0f2e3a483ca8e730d5c5a744ab9e522fbc0ac80890e721d143c38f750e760eb41ab83cf0956149476b869317e208b472f8bf7025e2f9c0d18ecb84e22fd2255c35721163b2c5fe84ab1e4a300a7c3c21f049e078c7c38bef17da06ac5a74fbb8776314a7dac26b17e93e1e76b8551053a2fd2794c1ad169d3c961cf8f290f0e3dd41a082f905f63c945fc4f29823e0844044839f0b5216b42b0865b1e520d047ba8749079e132c8cb9077002e2fa4095812917ee2f9c13e80d69e530be48cb4f25867211e423a8be9152e04ac0948bed17ee2f9c79281a917dd3c9613e8e329d970844044839f1d953c7e76b8bf09c67047c06a4ae395c60a8a298c5370a612f861b59044928f0aac027811c8d9701cc50d86cb1509242e4858bd706ae38ca485c34f06a62f82471c59111c510ae2158f24918f242c1588946916f0ad448548af916e22bc15e88c6916f0ad415888b69967243c158880e921f32cc3fe48c5921e2312787c07f028d3c2e86e883a8fc71f8c05a87c49dff1264920470b8032059438583349c4b0e7c1e54d59878235642a38019069536a617e8cfe9a6700c40624cffa01e15c4679c74715b20e0a678c25d1f75337e01c80c494d7020c5354cdb87820d2a66bd01907952cc610b8b3088e304e423880f499670ad43f74c6f811a48824b5c0ab01e124d649a82b112d5198e070866298af11bc19c4c1b802200641994c17892626fa4a9cc1712a530662248fde8f37127464946f589221e6a235ceff18ad0a3660c8cd7020231ba0f0c58f03c20a3437a40dd87c611aa06dc0db01ba3cca609c101183523e660988f8996303fc0a44cad8032005c12a4cab8b3623fa654c49f055234fa64dc58d2365325e320862722c932563238c469927190432c4c8f8b3a0cac8684c8b840a321e0458054816702cc12c4c819dae41cc2c14c7189221c423fac7f518db02d43e34c6b8c263e5a477c17902e623ba633cf0b2221312e2c88c4a8a233c7c2884c658106349a630c13f09cd2a463098a90908b110c424483d907a21144274c5b8b2e14142c14c5982f2) (q (ReplayFast.packedGroup 6 0x29ea005c789015a2fbc3938c0301022fa402f8bfb00ba149c7bc8f751f723ca40cb8bf300161a041a0873917fd1e263c48bf3015a12ba3c4c0ad17de017c5fd805d044a087c6028bf10a4e3c5c37940ad8e4e300c056822717e208bc602805d04422fcc8ae812b17ce08b45fb812f0d6a064439f876f0da201c408f8beb05be04bc26084cb02991cfe0408be900be2fec22e847915be2ff2056c08117d202b400b800f002a293c526819f034214d467747338776151e23c839082a7047c03a91b300e60ed45ff40cd84563fba040c547019a30140408bef02562f9c094805f17f60174049811f044a054c3998073011e2ffc1cf8bf508523d74601825d04be1f945fb4733819a30140958be700be2fec1e191368e4f017c5fd812b2315151e5f98081095f3ca45f740cd81022fbc0958be70e4e12bc5f9915d019a2d3c12f854717ed12be25787278e4e02045f7862b02562f9c0408bef019a2fd412f8bf700be2fec1d6812900ba3f8c39d87330a4e047c81c40cd80be2fec1d6812b17ce04a4066473380be2fec1d6812b17ce04a402e809304ba3d74393c05f17f604ac5f3811f00ea46cc0398bff076a44da040c081044e08b45f8829f17ed020604087fa8dc70ed427084c081030054040822d1f6a067a2d7c66f08bd0206040852517ee14d429d805f17f630141d6812b01b223045f3812900ba005c0078015023e293c52686b50e6610a42108c0318021b8c2d78bf3057e3ff45ff825319de0a245a78e510c7a422c22b8bfd06ee24222d7c12b17ce14945fb853b180a017c5fd83ad025201747f186e30e76005414f8bf1039240240e985610b5e017c5fd83ad02562f9c094805d056a1bea371c227192d050e1d98bfe80bf04ac5f3805f02862fbc5fa825f17ee2d3c12e811f0a8e3ca45f982eb05a1151e1119192828715040a1450782562f9c08f85068287005c0a1834a8a0f290c0478bf72186097c5f7414387662ffc8d9812b17ce0e6c1df8c03026201743b78695002e107c1a38c0106d22fe46938b4e80bf017c1df8c0302562f9c1cd813107662ffc8d980cd812601747ae405f802e0d0c0668e890d362d3c02f8bef02862fcc1b78bff22ba349c7938bf88287005408f81430442151a02fcb4f019a3a2434d81ad0a0e2fcc02f81428a0f0dbc1b5850717fd0336371812b17ce024c066414382562f9c02e80170e4e0884111821f17de2fdc5f8812f02863de48d98a0f17fd1c9e0958be700ba024c08f807300ea2fac0918f5c8dc704ac5f3866d82462faa2a3cd59180a151c0d041439f721edc379412b814a2fa4095814317e612be1118bf7043e325a0a1cf2917de2fd41388adc825719b45f7812b17ee2d3c0d68bf514b22fca040d1b317fe02045a7412b814a2fa402e80150256050c0a986e307360f041e183bd0d6a2fec6018bfd03221194180829f095e0e1a371c1430152029c5278a4d0a62050c0528be9002a1b8c5fe873f1c651b8e00b81430e4e336c5fd8153014a2fa402e812b014e02a408f80730dc61ad40c88015060238cc08f8a4f149a15841c3845d0f12180c2bd8c968f1319ac26447278286054c0528be900ba04ac00b811f00e61b8c35a8191002a300c3c48bfd08ca0a7c5f881d10ac20e1c18087268f132fa41c9873f8afa325a371c6e318060eac393ccdb17f51b8e08f8cdb17f60e7c5ff86e3074a2ff2371c3d9232e16cc263462b9e522fca0a9c11f00ea46cc03983b717fd050e0528be9025619b45f7805d0126005408f8c0502a601d48d9807317fe0ecc1da83b117f6300c5fe85270cc211940a187890e7e410c56f84af8ac207445f84143a3662ffc1da8c0307622ff4232805f0d9e1c9c07384af02862faa0a9cc050c5602945f4805d025619b45f78ecb0d6a06447f1873b0dc6005c0a98c0314e2149c5fd905f068e3c7c5fe836b17fe119483c8bf894e319843368bef00ba005408f90430ac207445f88a710de5054e765801714722fec866866d17de149c0528be900ba04ac7f186e304ba1bcc0cb8bf102a63ca45f68b4717e53b2e1d683a921b918ae08f8ecb0c560352765c0a517d202a40538015149e293430185051c67074464bc29f17e119b6765866c95bb047c06a47fb802a0682336c015033d017602e8209002a067c02e866d180a08748ac466d80ba082400a87fa80bb2fbc1068bf3023e082402e821917ee01cc1098bf10436301400b8015149e29340e88e9f048e0b4456782530cde19b42df8c030152336c64b8be680bb2fbc7198bff04262fc41068bf304322fdc10d8c0500ba08240498015023e293c52683c318063dbc16d82d703a209741298beb05ba0bac2bd84d324720a0456e8be69edf086c602821317e2082400a85c103a138ce10d8c05023e0edc7b7466d8cda15ec301426d826638cc1368bf6a28b0e848d991a299e70e8c5fe91450ae20bf4679416180320d2c82f8cdb068e0e6c1df8bfd180a300c8ca8bef02c22fc42b8837106d630045a78bf9099e0bf4679878ea32b0efc601839b232946d60939002a32b0dc41b58c01169e2fe426782fd0f1e1d1c0d58ad917da0e0c0ad857117e13c7e1b78a0685b30b6432d85ac9ab30e8c1d68bff070a2fea539cbf3045e14ec363c6930339002609791b30d8e0f1434a8fab0e5a29cc066800920ea30146ac8bfb073e1e0483b85251e3d) (ReplayFast.packedGroup 6 0x4ac5f3800900ea01ac5a78bf7025e05445f9808f17fe002c5f7825f000d002e0a88bf300162fdc0b0cb4f1fee2fb401180090a0e04ac5f3808f17fe04bc03a8ffd2106058c5f8853f20ee3eac1e2415180162d3c0d781ad02a22fb40ac8bee82a300240348b4f035a067c5f7400b97ee05445f7825d02562f9c097800900ea1dbc7bc86d11eca05840958be7025e00245a7800b023e2ffc0478beb17e61bdc16f854682c300241e3809105b22d3a0a8c25d02562f9c5fb812f001201d40358b4f035a2fcc0478bff000f1dbc7bc8f5d0d2a3ee400080071a4e010c0cb8bf906ae14943dd8bfa82870d34364413397f60dbc36440e58a722d22004c009095e00248ae8b4f01ca08241178227045a30145f88bf702662ffc1d1814317f60d5c0d78bed02b212ac0a885250b5a16a4330857118062ff45908f251eee2fe20a8c161169d050e0a1813317fe03941138bf1045e3014038800922ba2d3c793854117f22bf42d58bfc82870024072820902662ffc0a88bfb0336050a0a8cb4f0a8205441a58c0282872fe45a7800901ca089c5f8822d17ee06bc5f6813317fe0bec0ce8143212d06765a7800b023e14943c080d11eea19b45f3413382661bb45fd419b969e06bc5f68159164104ce5a7813302c300240b09097033905865a780e5044e2fc41168bf702870e145f5413381ca08bc6028227045a2fdc10480090336050c5fe816117f20bec09941618d1637520a1cc05060204ce29283ad22ba2d3c005811f035e2fb45908bf906a60d047ba80d11ef204bc5f340e5801245745a7811f149e29340728bff11d22ff40998bfb074a0c040d785cd17da2fd460286931ea23be4138826704e60844292853517ee2f9c301812f1ef23dd41a08429069a0d641a98c0318022fe4868863d16f904ce0728bff023e0b52072c009169e047c0a18bfb073e04cc292853b180a08440d78bed17ea12ac7a88ef904e216b45fb8be70cc204bc60180e517fa0eec039413380121b1c5a7400997e600247c28bff02662fbc11081438a820582099cf8517fe2fcc08f824f02660e8c602822500e504ce5f9813302862fc41098f8517fe46cc1368f791f721bcc12e824f0016047c0398223043e2fda136c24f17e6047c7ef822300e5093e0a18bf104262fd47c28bff23662fcc004813307360efc1dc83c118062ff4602824f04da04c45f3424f8ae23c020a1cb4f17ea06ac5f68f8517fe46cc5f98009023e29bc0a19089077e0f041758bf9180630145f58bf706ba086c0929002801317645fd8133169e2ffc8d98357073e00245fe908b1eea0f2a10fc25f0f0d0026004811f21862fbc5fd8ea7169e173c6028bff03562fb42ea8a4f149a050c5f88cf11806087c32c81f303063bac73e9196843f2d3c0d58bed02862fc46788c030266315c8bd8bf88287087c7d6400997f604cc5a780090b9e17646028bff02862ff41dd8c0319e23e1c5f84143969e0d5c8d9908b1eea1d248074009849204cc2e78c05169e17645ff83572366062c1cd824f17de050c5f68bf505d62fac5fb8009024a420c5f881071f5641da127cb4f06ae0e6c10d8bf505d62fac5fb812501ca2ff41dd8c030f1a198484f874c828729a474841338cfa04cc0a18bef169e158410f824f03c606ac5f64561a366173c602814317de149c5fd85250ac22bf45fe8b4f17e216ac7768bf88b570ea41ae8da88ac30d340a18bef0b9e301410d836f06e20dac5ff8bf90ac2047c5378bf11802149482f85ab17fd04ce0a18bef0a4a047c2e785d9048a09246028bff0436149c5fd81330ac201ca2d5ccf309ae2faa2b0c3bf02a2300a099d1b3023e35640398afd077e2ff46018e5f17ee198409986b50e3616ac5988561132e2fc20a8c36b17f22d3c8169144828719f42928ed717e2047c2e78c05042e0884039814317f62d3c1cd91b319e2300c1dd8bfd06022d3c7488bed004608840d08151213a293c526901917ce2fd483780451ef62fa20a1c22102c2050a340ced9034118ae1088f7882c30584850434b877e18ac1a5466da36608b41178bf7180a04bc83a462b8c5630041b091b300320be41878bfd073a3b5c87c8bf119fe3012315c37114690e165fa862b17e60884888807f04ba047c138800917ce2ffc3368f6716561a041c291388cdb023c08f839b218518ae10a911100fe002c08f81af17ea2fb488a8159073618ac39380430cda2fe401d86dc8e4f0e6c005801d004a2fe436ec6f11e4e2ff41d28bfa8c570b7c315466d869a0d4c8c38bfb1806150451a462b8016047c34d86d7053e151e78790b717d1141e84e808f17fe0b665fa800984ba09c4135827304ce2f9c0048bf6857f13fc2914153860e2f82095c00b20e502b62cb82068103049c722405f811e3f1a02ec11f00ba089415f405d969e2fcc0d68a7317dd002e00b805f17f602045f4800b07360eac1d28c030a8e2ff2005c0ad17de1c9c601805f17f604ac5f3811f0842300400591b322ba054c5ff8bf300e213842838225043e13046028bf10a4e1bcc36e873e801704ac5f3866d015a2fbc39c8bf70016088c315400b815a2fbc0058bf504ba1ce45fb87271806017408f86b50e3606547948bf30fca0bac16c8c0480171ce45fb805f17f604ac5f3842118021c9c601811f0016301481b8a370b9e024239cc12b17ce02b45f7805d0126)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x161c1158046984b08a42f64c098bfa104a451c49f083511ae30491fb08162f52146c28d08d50406451810101fe31ea451c00101fa309244ac895095a228a146c28d020a03f460446c18d8201926dbc67105b536ae6db8ddd042e36aa6dbc20b042236da765c6031d8311d41dd89689c8b134c7224ebf8936106a714ce510831376e210841f1bb5387e70f8429083e387270fce1f084238a275dc3ef07da006a74bc67309912afe440888d184e2afa71bc39f07460e7471b4e9187460f3a744c033030d3a061ec85da9ce32a2433b4e5f84e6180a723c5970a1607142c14dbb877a36ea722c39d010e020477b451589e205e428a4e39a0aa18c2719d069051d1116222844311991626284838f0b1138b61e185da9203488c4804e2b822a047424c892c9baf082c7bc4dd59a522072611c07f00ee308a6d4cf7b20fa11c420a4ccf883a107c6674a5b82720eec773801714b535664ef859111c128868dd88f70b1e2882693d16b16b9349613690b08e6b0aac4464363886e3a7439a83628bc710ec1f184a50bc5343e2d986709a0b04e407a4d038b7e2a8a67fca331cfa28661de839085af286416b490b83423b5c11081fc818b005c00980c48467425c11948758486176a438c227045a242a433c87110ea0af44334cdd99ba3fc241cc839016a1f6a679c079009521c615a82b110e133c60a2924499df395c6eb4ce58bfe1e22659c96b1d5603c2658c58d13d532be4ed888f17ce271264bc6570caa148c15f8ffe98df2564810887284333b3c55e4215843208546ba4651855619443278c8f0581202e405884a980f03f492247b9856a1ee22fdc2b51a4917b62fa85ed0bf618048bc40cf814e033a505c6f3090510be30883e3094a18c4505842e97a704845e9466582421992336c0250cd92cc61d48b30980b12548124c038b263e925f6c01517d92fae0368bea95eb0e9457a4a5989362962595c5e9165516a632185a8980307b475f4bff89be31ba06fcf3f01bd2ff603b901a822f092408b4bfb81fa3b8a5fcc5931ce12fde32d908c837f166c0df4acb892e2b2a5b3c59316cd2fd609a8f0c97e70234554470189361c023afc59b0ebd2b1e24e8ac68f4702543d14951854e25425f8c5931c8d2fbe2cc912095030e6c5404bed801e490a5f5c2c923411de62c98778837f0a9c0df4be98ff647425f3c493223d269e18383110831268e4d384a913452f862c08587078242aa5edc183030e056c5b8436786ce252a127c479049d2f5601b8ec097a701e46584b89817a030401c8b008507005c069827b05060c4a34cc1d70d312e1e155842296fb00d4184833096b304dc5974b4f85d21962485c5f32125066e0cd890b06b20d541a88bd48337066c5a7835f06b62f6a5a7ce2d06c22f4a0cdc19b1c5d2ce67ea8dfc965717c42ff85f70a692c1e11681a495bf0c1c79a480ba1ee202a3a9c753040d2b762cd8a8a954f16e48514a7d89762a1253dc59b04921d4c0df41b3832a06ca539c33f0e4d29c6001855e94d3187c19f8e2a8ccf185c15a902b1f6e199a52cc44b0829293e22580d1013a02a4847475d891a03843ae4a4d893a13b251fc6071f89283e33b85d105e5255e31e8fd2921f166c74549098c122c1a0cdc19b1c7106268a78188833b0a9c0ce48c382be146c55348c18b1a16444614845952a120241ac83500e612f45ac4835897629823fdc43f0872204a3f2d1a7234a20c23ddc40f1d2d1ede4798ce48f6332b418940c38072103c74c80c28f130a24145822d0d011e1e6ba829f1afd0afe2ca82be8f0305e43c84775821e04523a9c183030e166c832474f824605223a6c58d0ee91cfe29d90288b8b189c25b85c50ce11ce63078f968e4f186c3ac874f1fe91bde30d8e810a591bce07880f7027211f2376c31306851b761168a468d8f1f5c05a88348d7316cc8514201840219d233ec2b1057a255a336c35f1dc23ebc88b466192e63c84430462b812e1ae22efc3a7167116ae08d8031023116a62cb90f482c30a9c0b04561813e03ca2a3c0310f6114d618983468a5f154422c450782f24552257c58709570ef47c043cb896a3bfa138c17904e2096a1e2c3c507962e240d58d0e879706bc0d48b86878b34145c281ad1a050e162cd8f08869700540078184868305e47cb42d98c863aea16ac5b7147d0a1e2ef84930ea509c6781851484db005c00980bc84bb211441a424f827246b2117c821104a110c41642278be61804144421fa1f2160a109c33f0a5d067612482ee8337242c1ae8bdc832f167429141618b3630420a8c13f098d04ce2ff85f1050d04ae04f8f60823f021431540cb995e03fc6034063921e0af4659405d85520bca005cb2700264432004c08714f9001e01a86f0800b26646524001800200145f7820d0436405a002c00100c62d3c08f800517ee083c8a48bf317fe0b640b04001800201740048091000e2ff40058132800f0ea41d3800680bb00040058bfb001201ac034811f011e35645ff8c05073a2ff41878a5680170e7c1d683ab17fe001e602805d18050006003800117de00167da812b001201a45a7819f034a15040658bfa800304ac5f3800900ea01ac5a781ad17e6023c5ff8beb02461dbc7bc86951eea349c0058bf9000a00047ae81950f0225bc5fd400b801201d40358b4f1a4e010c5fc836106ae30045558bfa800f) (ReplayFast.packedGroup 6 0x5c452f809905fe118c430461d8c3a20aa3b9c6ff16b918763f9877323b61ffc30986310f3a1c242a5861d10511ffe30986310f3a1e943bb854b0ffd200e80688028fff1ffc74888090bc2065419f852ca3e3427481485daa3cf02ec05c8acca3bf42740d290291339476e2ac8772a26b127c89a5147855644d62ac91a6a1fb06b46de47738ee6209a840c49121891dce30986310f3e1dcc0bc8fdc9e37124c3e64e91901213dc89a4cd98c822b72074c0d301d20352441ccd9110531763ea90fd100d294e03b8a5281130224748442f887a10ba34cc0770d311c2e0ac870a862b0eec18a4bed8816451a13cc01717d9033e13c80ce895f12bc2c14a23821a288a529c02b14a51d7e153875e8f4700843d1472f810a4202004c12700111c2e008870a862b0c5439748cb9e363172222c8cb088a111c47250e98b362422871c6c900c9031e871839300de031c87451d9a27a43128e9c31d1041439603790e4a397180c186840b1581247621f891ca39318bc2198d29211e2fa28e3c49d0bce027c0a751c1887a211a602c0d31ff20fac847432388922c041f38c05234a0c8c1c9475d87c612b43ae4abf984e2afc890c48d137133662448884982f305c4444c139116124c4e049418c26183c4a048c7854e166c8908116916f22dc4634981897a2b2a43cc8791302304c66c49c9939226f2443c8871379274e8e089d2926324ec22189309d4316643038ea0a37b2484247891e85df0a6417751bb90d61244490513b911e124c4e2487392b2124c43948878926221a460c8c1227625f28d9c91f092621aa8d6d12103fd469e69f8002a34b438c5774eb581c23ad2464c8c90b1e26428d1c45f09d10806046820281d740e407584b30401468652691d50bcd466624a8a0a9ca705cc729517d80da45f28cac58f1115464e1558a3ea317336c51c8670a30f39f451985c10721456676b9158a2f718a47198f488483090415382f2941300cc504516b859a16f47bf5161893a3a8275cceb913a9451e05191fe8f1317c42ff85f70bfa181c3c4809d01a201b409d9146a2bb01a45545159834208840ff51578c1e23ea8aac2e70cb1452624a84b509d1087e76b821ea28f140c0d08132a28b068487c8f44a2734624221918ca26f1f5c0a28848a2431d6c101511f8952261a88ac221008940de31482cf206d3ae624789be9c47261c7118eb89067211c2218832a223125432c51018032004c0c250f79dae1a4c0ff50f5801e015a113c2270d0143a672c83bb21c505a60b48584a1cb2bb48808e589e0f3c1c0a750e387ce125c86fca0b013e120a86ec067233129ee1538a7aa1a30b3c16683d0a1971824301864d08290f5e304864507ce180a06fc14101bd0f461e883d700e5430e09e8d72a16f0b340394ac5860e4112475c07318162b12028c00f00a238aa3b5c8eb0829129e3068489094e1daa41dc439107506261f38188a15704fc03950a1895a3b4a849cf490786428a7bac4951ee942362498ada8e43095c390902a871312c423e8f4b07120e3488641898c1219140c4508b858a01ca844c3df016a432c1fe506fa0de21da83ec2af14fd2a8e15382d8923b10e44d04903895a268a33ec91d0cfa240a48ec2b1056a24722a4c54915453d6614882c72146173c17a4d259a4a465a2e5c6090936112c73c85cb05ce168e2d18eb08b9739e432088ff127e172c7578f5894c316cc2c98a61156d41de25e90c9026e39627dbc6210b662adc898813f0b3616cc55b8f7704523eda6dac3e31f8d35063048db494c329847bb47638ee21d8c6a050759ca21052839c49b1ee92e265b58b88a0df12344c5498d90ee12444c65043827e45f4168502d92aa0ac448d4b11823a00d45884f7b9ef640b433a5039925a03e481bc4b90ce931d602e8c7505ed40b6565892ca04b03e40a75021887a455a80dccad0dd9405e1269016a033174433b50179d4e286c8e350038c223fea7fbc08b00b13c0e78185149feb1c3c75491089fe312cc81791db09013f561148ab69e8f29d48b080588a931b242a445d7855212642598f4b1faa324c2eb83d907a627dc7a34fef8b660adc33885f30be218a423f8b1317f12b265648f849fbf18a433a82cf23893f5625985eb0bca0f2c8e245798b6612cc7c28579056e17cc3148bf9162640ba7e3c17909e244d486f417596ba3c0c0ba4fc583a22d7c11486729f733aa45ae4fb794222acc8744a61845219040b48a6118b93dde52a8f7717f130ce2c9850516ce30cc73a83910032451a530c5f312d23b045304fb5854e0bda7d6c32b1ed610627d2c05b1e8200cc15f49ad933e47244d64579892a12cc2fe85f108fa15e47c24f8789fe2fe27c2c4b30ce13dde2848fc89313262405a88769eeb12cc2734f6f8b2e19627a9c5bf1ea53d9e87180d09ecb0d4c6ca4f618936115a7aec2a905ed3cd61538a3e9e53128c1e3876a9b4b35c45f181ab1b493c9e2ea8a769e4b165c2c14f218936324a78bc33700ad3c3e24a82d895db125c5764cbd835632f2786c45d07213b8e22e80e6951716745454e1f855607fa669ce1f19a51a3e21c868f09263b8a780c40f23fd37867808d4e9bbb188c31f4b0d85722c32662ccc51bba10846f04f099a9e34dc780c5271aad3bfe2df90e49dc710e474d4ecf835e2ea2668ce1f19a1306624d8c1898f70f9c72a422b8b02)) (q (ReplayFast.packedGroup 6 0x97486251998b2a13fc8cc4c678b9a066a12ecc6704b916fe2e785be9c6718a4719910aa4ff1e5414750b7859e42da924c7b316e146562d9924914a941768ca885e9fbb17f4291840320b9384e0ca8d9897670edc1da8676974b35ec5d281a9176516fe2e680911435153e6c48d211886384c6ff8cfd01fe149c3eb454989fe165431385bf0a9e15223b1c7631fb92a367418a8c8b83170c2e08072891f123c46a527da13a017262ac59b18a924c649890c49dcb164c772527b8c82399c7e245c78592171a498c9311ff549e62cd8069048608a48d6448d911a12344e7489187be0f8c44852778bfe17d492b81c317f1251653f85b307a30b2416583d12295187e30f861b128927d621c89f4886b287421a8a0082cb068c841816517f13f562d9859314aa16042f88fd4a4eb023c1ed52658b6613fc73e8ad524ca0e3403487790ab20f6a932cb450cd20722631cc630f8d467616580f0a22746342c783fb13993b2e08e91130231316e2df8c5b1ea646740e192649a07189c32085970a0a3d4c7658d02a4e70cfc40e5271867e26da8ccd0590a453f569318fd524ad27f611883e0933f27f419f899ea1cb439485e9198a4df126c27649ad926a26b27cccf99248949b603780f4a4d719545668522a4af16cc92b8ab6a08744c48218eb08a1317f42848331083128f6314828920d219d248bd187061228ca000ca3d122e0002934c66b1595499e2a384eca4cb12e416850ffa1fe13a2931ce651e2619ca930caed15de0ddc22c525f925a03e409c8676a4bb004c00885c30b8207241c88586a4b7433433a525981ea04dc09c8674a4af291c3385121956a309e6139120a4ab0ce42c05059861a4162929d0371435494616a8582a49f04f454d8e5891c7238c4f043e1a1da0f8423f524988de19c2923cfc9072219dc0378a888dbb16fc3138f530dba19ca498c60f0c2624c2889c035248d29862d98a610ce1216e0dd885a9c33444c4f44e1589fe05ac6ca4bcf879601ca347c867120e1a3c462484da276492443944c395fa130c2c041a780e2069a3edc84d0fb50d1657e83450032493a5e5cacb10792f265e48bcb179d1bce85c86f2979338545e483591c3145b62708e5897970d7c1a88bcaa1cb45b482590e52161491e928811c9a372e2c9238d1aa4a3015c03380f8940b28044fe85a114093ea63228fa8a49f1424922524d8afa073a645cc8b03fd24d6926924f13f5241e49a82b5120d493e18e89dea49b0c744e1524b8b22209a426c84d028a2032924c2b9236544463229110a48f0d4c68e49c7891a124624889c6868b0d147c58afd00e205a2922c59317e21602921c43b0fed490600b8497071e282a70ed13710112f3e5e783531c3948f62cc8522a47706ac5aa4f158a42157a6d0c7f3032a20a25d3cba71b41109e0908123084e3c543464e1b94a213b270bc40f017d366e467819511612eb615e87dc90f321e45a84b8397062f3c14f8bac979b366c5e6835306ba386a6cdce1717920d5c70a4c799b36244a63bc35f16a1318e0ca87d68fa723e45a88353147a000463b80ff18c5129e3e987db0fa2129c3ee4c7798ee0d4c63c5239802e0cca91bc3c10ce148d624f832ca45316642818522941f27dc5074879851a06ac43c4bcd97960d3c5e64d7da03a35f290fc6c916922b527cccf990721485e841873f1cf9198e33189a49a9335245cf4dd59baa34a490f502789363a2a80fd027242d2e8e5d283511745365615f86f114652e9e80f8ba706be365280fc36106b62e8a767c68b1cfa157a6becdff203e2f0a6a4cd8306ae361a69ec6c90a722b522b9c5730b052ede69e8bb7173606b46a44d3d9afa3b3c69e4fdb973635b41ab8d6490373f6c0d5835d1abd1fc640d881d0fe21a4440f4da19b422ea27e7cd4f06ae35427b2cb5b1eca3c7a6d0cd9706ba36826dfc2c90d9536666cc8ba706aa2e926ccc35906c236626cdc195131d33867e78ba8975f2ea46cd83571b41268e6e08dbf06a62eba376cce1134514f629e86eca44f2a740d68fcf9b2e0d4c6cd4f658a7a0c4a4d1cf65174d240e48189a3094a26aa7b2cba3069e2e92670cce106ba0d5c6c94ce19eca36620a6c07f02991afe219835f06b22a740d78d5c8d631afc358834f0d652ce659c8fcf19c22f0290fc43b1099407680e8bc106aa2ef280ec3592039487651a8b492261485e90b8df49fe312547f84fcf9f9e0d3c5dd4f9b80e23e6a90bcbc306a637fa90acd51178206ac6c352118c8a126451f5209865602ec5764f7b87d63dea902c94f21a6257a890d1211101480e42f848d11ad480681b8629092a12cc7c28845077a0e4c7f891ff802e03c28fbc6291f0947d61f3872b0612120a603c48d110914a63088528850f0a1c55a4abd957a301c12c4d77a3ea35da49cc939125d248e2c689228bc3270424789d687ff17841ff51f582fe38a28edc58f2189403670685d91b8931565318c5500e52afe3238abe9d2317d45af8c250ce51cde32b86550e6d2a0e3bb852c8a2313cc288472b87ce48cc72c400d905600343f9461d8c260bfe9158632801b187404c800c82e3163c3f040998ab21ffa016c7cd091a208a006c61d104e184c319879f0dfe0964635802d0b1a13cc5a1817101322a0c52f80b305fe0034395843f063d1ffe21f881088c716344134099805a18cc3cf84f31686) (q (ReplayFast.packedGroup 6 0x4542078d29250d04be00e862f0cd204bc15581970366003408b921103bb44845f581d083670aac2a586690346166415f84ff0166448414a8d4324221dfc0ab412f8a9619a42cc801d0c0e18bc0d981d9001a0aa47d4913d025e44e48c8412f83ba394c09788dd220a235a0eec9c113ae237c2218e5283b30afc059912124ca47b20d9c599003a18bc0cb82a9001a0afc27f9245084644842bc867e832f1664303879b224102ce2ca86431a820aa415f85950c0e44842ac8fa90b663e648a581de803b02cc00e8820825f394c46a401d887202cc00e91b318da3b6a00ec6130c661e7c37f9001016a152c059866903460074317916f10be092409741778c5e05be2ac899881671564059801d0c5e045c1249083025f0a646a140b3816610f40ee854b213a16640598197054a18cc3cf86ff03b2462427f82bf09861764490916f119a384c47840b392ee22cc30986310f3e25dc185897703ba065c00e854b213a0bfc3ef854b0c2618c43cf86ff04ae05bc0bb86470f3a1c243d3876d0f4a1b9c11a88dd10be06540d980b312ce098c0208549043a04bc8238f3307ca13e47f042ff8a96162c30388cd11e246240ca864309fe0afc26185d9175e35242068a7683bb065c2a581dd088e076629b82ff0c1e184c8dd81d8888f07744bb86370f3e0c2e1858c7110bd0c2e0cb88d8854b183c309893a83bb152c0cb82a5204205cc1858447119231e490b8fa51a6a0774614430b93aa0c2c8b745498f4a1ddc53442a58c6e1e7c37f916f0f3a1c24323854b032e0a9446688c91162366c467861312ce0abc34888d31dca16cc7948676854b18dc3cf86ff22de1e743ac87a50eee152c2cc819711ba22cc307819514d20cfc2cf852d0dee176c2b184a3054a237a29bc8d9088e26348c888b0854b1df427f82bf18063e642e683db1cb239f403480f1002a07220cbc5590936007430382a5054e167451f91110bf2190c2fb848b1f5a065c0328c8b1dfa420c1148aa90282210a152c54b054a3fdc00e862f0b32181c24d909d053219745a785d909d213b429b8a3508663f748c186310f3e1bfc2a4849b08321fc40fa8d49005248ec12b454981623c4229bd017153e12e480c42a58a960a9431782992452068c6a142a58c5e0a6400e85991e820a9429b87f1087e14fe6a98bc3035e371229bc49b088a0f4c1ec89f705e90a9600e862f053219742cc86071fba0a946a144458bb62a7c2df42a59eb618b40d290290592176c2708676853709b406341d9a32224ec22389188207271c388401d83b2003415f82d3063618bc00e8295242e1a3c3f6401d801a485c317829503b2007415f832725020b4c3f6401d8c5e003415281d9057e0b4c18d8611003a18c43cf87510536213474d8906803b076400e862f001a0a9415f859509fe0a542a584c30c5a0f5c222840f02064982222c2d31bd237fc14bc67d067e22da081c00d0c861654484862f242e0a5415f832509fe040c647801d052e391c73e801b03ca02ac8b685da852f173c6a1401d83b2003415f81030c5e0a9416981d3063613fc3218607052e416c74c825501ee4664889853f0a6e0a5456a868f061239bc7e48af10de237ac61c8d7f1bce33d46f6801d025a086c83d4297801a0afc1928cff03b21114169862f052e018c6f44445801a18bc1528459001a040c31785950c860a5c4849217045707946a141d98ab207620f7c657040d076611581d9001a18bc93481ee84570034317822b054b0afc1bb8295242e40c2115c00d09fe08ac69e86dd1dfd08ae00681d90b2a07bc3178579052a36520f7c00d02060afc48b800d0386055e2d9815706122b520ecc103001a0afc19381d9086607bc8398d2883df0c94115800c83b300340ec86dd0a910766006810309fe11140ec8497057e0c9c2ca86070c5e130c14a921717f216cc2bc82d91fde07bc12782a48c3b263486241d9892e0f9c27f898103b2120c4b583d6888b040c00682bf064a08ae8c381c302af16cc9238ad48207152c00685590c5e181c081822b17e222bc222861d02ad49a62bc899897e308ac00682bf0b8619a42ca84ff251219fc5f8422b820608ac92ec5591a5147b62d99288845700342ca8643055a2422081c62f001a0a5408185590b2a08ac6cac451250d08ae115800d0c0e22be1568f0e8b87173c944422b801a13fc0818669057e4a242da8f812489040e00685950a9e003415f83250b2a13fc30381030c8618042fa822b072201c4035806f008e4942081c62f001a170c8c186310f3e1c4c37f82bf052a13fc321860723da040a2e1c00d057e16542d992890a9f0ab460842a588b2153a0efc595057e13fc82d8e992506170c92e81c91b2907669348ad482070b4c00682bf1e82354c6218de9115e219c0ec81df218a096408182a4a3db100c8f652919916169c03481d092a325448aed15d03a144862ac8002a22718b482c4f4780b248947a343fba242444c8c683fb11ad4a3e72690c4a51b165427f905b043e108c945c457176d1fa60b887e8a5132b542ca8f990bb6062c7c052879786354c0d581af1b1237142e78c809f3317347378ad492ff03dc07a801500da07247cc429b88ae2fa414d45918b2222ca211c42312fd1fb63f68d4aa50b005c00a92450b0639ac3bc81c8a50739f456a81c900e23e02940c43f0cf94666321919884bb) (ReplayFast.packedGroup 6 0xa42914133803a00f405f849b015e04cc809915b1fee0ba470b81cf04c6052c07a85d9027213a2131cad124560bfa0a5c42b071a052c43f41cf8266126c12291f515360a140d085d9002a452407841579da2055a099c2eb05da073a077cdff1786110c1ab900c817f00f4124803d1fee007405f826303aa18bc077845b0182166429190511b5e2a6c4a9915b05e103be00e80af007a02fc13181d501823fdc303862f0b3219a41228523034217642fb81331b5e2d3c54d848701dd0bc6318879f0dfe45bc42f42e985e2195429190510265098e31780bf003a48f42f8803d05d617dc30385fd222a17fc1478a9b04c6116c05789970bb22e0c221881b174d098e31780bf003a48f42f8803d05d617dc30385fd222a17fc1478a9b01820bb47fb80af15f2173c2ec84871efe03be22b84eb12a6417451a90c7033621fa05fc0bf007a007405781d5223603bc8ad86310f3e1bfc0ab90c72102213a0abd16f0fd103be88d825d10be1efc72640bf84c63a6482d80bf007a007412281a101de195c17482850bb241a427440ef8b320c6c7fb80af003a181c1789111058e03dc0ab80ee84c73a6482d80bf063600f41768ff7015e007430385992222091407b81a102ae03bc0eac5cf214506ce82d9228807b152c01e412d8936468a03dc29b15d900f6317803d036602bc00e807b054e111c2ce82a7040e1d7c008922900aa2fcc918407b803a075403d82c705e901ee13181d5015e0b7400e862f0b322ab47a384451f260bdc32b8459025a2a5403d42ffa4061fa48634263803a00f40ea8599015e2ab47a3826322b618c491583fa84e748f43c4873684c72b2c2588272825b131c2a28e2c80f748bc6e28c431b66381c67e8e1100f6082c1d3812d0df5075600e803d015e181c3178599155a0bfc222830b0c8245ac3148f4907ca496422c8e8f00b207545db8263008a06842059228888f0b1c179430b815e166417f8445155a00f43178f4707ca0c2a222c1cd1cca2672221c8c90c390fee1c6860d22ad0f9622c91a4861711648ad81d507190bfe2cc801d007a181c317849b05fe19048b582c70c52428c81b85cd09da3f74022830b247a10642ff927e86173d0422242ff8b3200f424d8607015e2ab437c915505fe456c318879f0dfe0c2c8b7838da4061fa47fd430ba2b618c43ce8e570f3e1bfc2cc8aad1596128c27085db0b3e3b548b788fb14e6234a17fc0af0b323d1c01e81cf0c9e181c24d84e709da36a41e988bb234a132403681cd03aa098c17f8c0924790bfe5db840b0089098e4a987c4839f16644848c110916019201ec03d003a18bc00182c700b900f60578263007905de8fc9069050900f62cc862f007a007422d80af0cd2073c18580af1e8e07543f18b52807b18bc17f803c816712748e39024807b16640bb80af0a46140c01e82a70d0d00f605781770a46140c0e780c1007a003c02d80b2861745ac0d08bb6807b05dc00e80af0a4617fc281803d22d60b1c0d08e32807b030429185010a063d1c01e801a82ef18bc0bb82ff8552065a0bbc59920b602bc0bb82a712a207fa0bbcf41017e416c05781cf016718bc22b80b282af1834568879f0ea20fea059c1d50fc632645b681af190502be0ab82bf015e0c9c694854b015e007431782bf02ae0c9c35c84ff064a0cac0bb8595098602cc17f82490b9e25fc9428c87097e116405e8953107a20447e084a685ff0afc27f859502ee19fc2c38ed702ae0afc19380af0c5e11645db4177857e055c192801d0656488c32183e709fa125c27f85950c0e18bc0598af902ee0ba453b85cf0b0232041c68285249e3a9a0bbc62f057e055c192801d0656488c32183e709fa0c9c05984ff015e165422c9261017a005410f8bb682af055c0bb80af857e02bc17f83270ffd0bfe057862f04eb15645f440af82ae0afc00e80af0b2a190c3039161204e3e9424d84ff05fe3e6413a85cf24aa13a217fc49b04ea173c2ec84e90b0245241dd8ac284eb300c139cf9305ea0b0c03981dd87b20242057c01d0d720afc0ab83270b2a181c321849b14ee13fc1929161204e3e940578f9912fe19fc27684e90bb6161c70b84a30b3e398c3d080ef90f21f72057c01d09fe055c32182bf06560c94911854b064e1654303849b14ee458481383e707ae09cc13a82ff002a49145db8e17015e11e407784e907b249440da81dd015d0bfe00e84ff02ae0afc195832524460f5c13983e70c86152c2ca8607093629dc8b080bd14163854577857d036a176c2708e5903bb03648ad92130c61055e00e815709fe0afc3218607037e00d47e98a7f17de0994137830c83b30b1c17841578c5e0afc2ac854b251904be2ca860709fe4444211867f24890076097862f003a055c00681b3855244d2097c1b302ae0afc193801d025e18bc059913522420aac8f68e490c5e2d4c058926082af06cc00e8157001a0aa4303862f0b3219a47d481d903ba045a0ecc157025e152c0d991bd231e24c20abc2bf05fe18bc00e81d90b2a13fc0ab42ff803a18bc24c914703b318bc00e81b303b10a964828ead1255098e334875e82af12bc0e182bf0166055c89041df8c5e44820d9c01d0c5e065c15482ab001a0afc890857923d904be00e862f0b32152c097849f0ab2000c6548cd9001a0a5415f92171f0e3f5419591ed0af23fbc1278d431c86)))) (q (q (ReplayFast.packedGroup 6 0x4cc04c85990c5e26640c681970a4613bc09741978c5e266418d8212831b18bc05f8599003a18a401e80290c0e3ea40cb8523031a325a097c637025e18bc4cc91d9231223242c788dd0bc6235a109c637099a47620cbc099026600a401e862f017e00743148a7d1176266431b831b0f3a114430385991f5245ac0e68213059e097433781970bc23ae46b4860f09ee05cc2478b530d120fd447241978636065a12ec499151212042e685cf1445084e05f801d1efe167c04c8133032e178475c85290715065e04c862f133218dc3cf87510266431474d918c8267007405f803d057e13fc2ca86290c82181c8b58f870b6616043388c571d82464c02340bf817e00f204cc559007a026400e862f0052084c0cb8273064a0cac314916b0c8240dc30381332446100c1724213803a026481b8629007a18bc8b584570267127409991c4825f1e7c37f916f11bd040e83484e68133077c01ec099007a497204cc09904ba04bc3178559007a040c22c80ee807b0074014812f007a09742cc86070c5e48047908273055a0a74192832b0c52284481b849b22d616640398a6324460bc41ec8e8107d6100c27285af1479026604c86370b16097400e803d0c52190409780290c0e18bc2ac916b05fe1164109829d01de122c703856b1b6617b40e88ed70a06313a17fc03d025e156431b879d0eb2162c00e86290052181c3178f2104e60cac19282ad05fe100c17842ff8936139c25185190ca2423c1ee88111d9220a2178c6290c82181c91182e58a32180a12ec01d007a18a4320812f0c0e0afc27f832b064a488c30183d71ca2245c0e28a60843300c494841038c6e4314081879e84271ea439187a70eda275c4b08e23111500f604c812f0ab200f4014862f0426086412e831b13b6279c4ca833f085e08ac4e8425da2b618c43d2877713d6276c4f38965111e265427b833f05ca14b40d683648433084c09785590b3200f4014801d0c5e086429182730bee242210cd15b0c621e943bb879f0dfe0c6c4f589e7132a095c27b833f0a5a06ac1b24213a2b618c43d487230f3a395c3d287770f3e1c4c37f8559007a00a410c825d0bee04bc2cc8029003a18bc109890904e70a74139425d805200f48ad86310f3a395c3cf87a90e461e943bb87130dfe15642cc85230426086610c9205247e2af4442421992c2222c67889d6842700f48ad812f064a18c43ce87591cae1e943bb855900520864400821304ba168486991751315097685089ca8427084c4c8421989361cac06c8219100108ae22c8b00831b3e740c6421393c6482c4e641038206220a0c6c29d02ad00f609782bf22b60c9c014862f031a084c01e87850c661e7c3d486ff0e261c8c21e843f157a21ea109c18d025e0afc19382ff087e207a0c6c12f057e0c9c2ca80290c5e063414e825c831b04bc321915b0c621e943bb82f10b2a00a43178909053a0bfc15f8327045639f42cf85cf1a86063442c8213103d0bfe09782f109360bfc3178029053a1654321822b12110bfe73e859f0b9a3bcc3d0422b9dae08aa178c029025e0afc81e82f10b8605bc7318d4282df13fc2ca816e85e316542a7425d88b24a1a0b7c587095639f2097c12f05fe00740b782f104ba10f41f189b9240226ea178c2ff02de04bc00e8629005231bc31b87a70f521db439182f12402220471189ba85e30bfc09789b907c609764e08f2d137d04be0b7801d0c5e0bfc097911924022afa097c439025e167431b879f0f3a1d4430882f082df18bc12e816f22b600a412e86330f4e1db41858c6f138a26ec88f88808617456c12e86330f3a1e7c3a8911b025e1674178c3df1d360c6c29184ef0d1109768ad802905fe0c2c319879f0f3a1c4c72b83e508160bc44dc825d2142477212ec9b904ba280c2b4838c881710cc24a883b23ba408c76943e588720c2e097915b0b3a00a418583e51372110c070888087cb18bc55f86310f3e1d4474d831b0a4613bc318879d223a2244344430b825e0c2c8ad859d00520f942918c9709de0364205844398de08644e2440b8c621e741fdc3df0d110f9601482ff07ca0c2c32b915b0c621ea4391802918de271409787b92056128c11a84e917e62c6475643e5a2b60f944398c13182e44ec2d0920687cb0c6c6c78630861704bc334859d22b20c2a1c6c3e30d110c2e31780290ab20a7422b903085ff04bc2ce80290c5e156414e845717d24a1a12ec9f321e2224a097c12f0c5e0c2c88d822f05fe0972185c62f04ea166401486070c5e0c2c55f82ad22210c2e09790c505ff191c8c6911d0f990bc6178860d0c1e44ec4538ff513fd0bc66138ffa825f00a4317812f0b2a156414e89991b290ba67608580825f1564097426380e23b72097c029057e416c156812e83ab35ec5d28b96839f17f48f38b6882af17f42fb8ce4829718bc11740298ab200a2099cab309d903be8d28aef16020c2406340298ffe00a201ec43d087e26aa014c01d0052075401e4029805202fe3178002816743d405940af893a0aa478340298a9600f4124803d003a075401e8599017e02bc303813301de121c32e8b4f005103be0ab90c4805302bc01e801d017e00a409982350c5e0ba422c8eed01dd04ce2cc860705d60bb46088abb00ca196424381330c1a4a3a099c157156900a605f849b007a16647fb860702662d3c2fb867b0d56) (q (ReplayFast.packedGroup 6 0x23940c981ad031e06546e58dcf1b9a21a4012839f0106036c7d048e5853235fa471c8d7179a1664291854b212e156463c8ba091bb23741c948df9dd622ec46ed197077a19da46cc9af136e16844d948d78a96156457e48d5874a3de2442c7431109234e0bc8173117d233e01d803505c1233624f8aef2386228c1f58eca8af715ec94146f3977e2f142328b7e8b63060c2ac815b1d3e27c448886f30b6616c453846f3919e27c4488815b0de612640c18003234e19dc5c38ee5119a4882379c91113e2060c0018ad50de619da467c49d1222056c0c18003234e146c85982a91dd63ecc4f8857b0cee15e47e448cd80d22d12463cb45068122de7818b5c916706ac5de48b197e6140a457d01b0685224e4868b20912301a403382d08d7b247435e488f8c521322445c39d0f1d22161a78e24910700940218c6500fe3452440d19b1d0521ee6ef8ddb1986107466047c18f8221ec44081a9174a10845ba4881972e10845b9487b9af606bc0d68cb486270c4c8c547c18f82108465b8cbd16ed21ce6678cd290d7034c8cf800f002e17b242fc6bf0f820d445d8485b8ba2303a426cf712219210e74792209077356c5e881ab1b21206e841909d03f9203600792388fe33dc41c847e980d229223f0c19b0c7614d23efcc451aca076c6ec47c584463ac23e1c35517691f065d28d468f7f2c1c8148eb08f732d44080835711f11e9661e8b5506a630ea3c4cc5f103d1e1651a8b490ce11dde6ea84590eee09b41a38dfe8eef375422c8d21101a49cc89b4197832e35323b8c2531d5517be2f985ee8757360c1d58d8a84072b3c81a82028ebf2d6c1a48b49186904060808ce30202305463447518ace43e475847398002254c1a888f88e57167476b81a120a201a48d645038b3a140c0be85228e4717f46478e508e2709b47c646878c52190430385190d0d1c4625486168e1713140c584c88def1664828870b03411bce8918fc88dbb189485244758c0e18a42d98ab71f0e19c456a82cf11960eec23a84c08c2f185c8a087c121a515ee732857b249a3eca36dc3e70c8a18248a79170888311044cd469182b2087a266c3e7092e165427f83d7099a3eb4911468f92e246a2345c1a123361a02343c32b08060c945d5468590b61faa33dc7c31fad02d645480b51401043e72e810e83b30a9c0ec428988ce3bbc349828900da0342113c6250c0a089c142465184da269a30ec01504a228f2309cf671d460342306c65505ed17be2fe8601189d17b61988416891f123c46c44a7a4e22892248c883094e12422eec6431edd172618e89588b8701b403785c88b2346fc4fa456b8686281c1df8f4a8ad314dc5ea45638bde435a29bc01921b102ce0fc823e815f02bc05980f887a30f442af42e58c5e14dc12482e5054914de28785298306073a152c50f05490ac65858cef0ee10a9629482a5068205b4635834102da312c006892110d624144598be7123e182439c89250d1606d429b8ead056114a6294854f8c2615268b983408a530a941a0816d124246ec4359103124e14a43458b670b62060c600914b17ce29ec48f8013229e39aa294c16d0a510a962a4834102da31ac006834102da17742c8854f124a1a2c62d81b50549153e1a0816d0e7115261a0862f0302060a1a0c01d0682209a10cc21905c10d0630883408a6f003493b8d030a531ce449242b192562594447861305622a447f680fd20010a1e05a828689fb3c6c41044f9a3a62042277c4150ed633a420944e59d02176c1e989f6899b0f9c92044c795321bca261c1671d2112be24b91f4895719046a044a78912301a18ac5fd0629124e85a8cb2888f0eec69244458b6230ca221cfd1008d10be24a84ec8817021c8da43f58492231a1f2c2c722f501461558050871b124c844412982523d3a1c5c49717122bba1c4d1ff22190d9685182c70b9e0172139d1270ce109764778e38839f09740e7827306470b1c53f42738c5e060412ec1cf04e609740bc8aa70d72144c39c885684e709741398c4685ff0a6417a427396ba3f9c2c8425d803a209a0e7c1cf05fe00744f08cb1188d073e17f825d054e0c8c1398365071218240e7438993b627140bc91e886cb09cc17f832304ba045c0da8caf02c2223c4e881791d6909ce12e862f04e647842f482a70492045c53f82e51806070c1628c5484e70bfc12e82732276223c56d89c486470bfc00e89e0861712741c48bce85ff097408b81b51fe61e7c389907d054101ee24d83e706460a6c872807a85e32abc60e42738c1209ca177c43d10950b9614c8f5c84e7190c2cb902684bb007412e827311c6311a139cc5904bb007412e89e0825b3d0453a87ad00b22bb4096425d803a48b446d42138c5e157a0e7c49f05b107362ea8d40832f2e4c1a98d4e831b0aa417741558db61e32099cc9513a504be7af817b0fc502fe6568f708133492c3f0403d85523ea2014c2ab242100762a58559017e026401e80290c5e00743208add1332190456e8669055616648ac920c803b166401e812f003a073c291401d8b3204cc00e803d017e18a4097862f226a0634245809922d60734694862f00520a741958325017e3bb41f98099007a0074314864101f6181c91184591aa62f0c7038db31bfe146401181550602180c8e58f7b194a33f404b8684831b09e49048acd24d60f5c1929222825f) (ReplayFast.packedGroup 6 0x36241ad83551b0240546c1472199121b8e0528d848bc3178403586e315563602371c08f1b0e0d745cf45e1811e3522298c57d184a3eec2988f82875f0d3407242f986be0d646c081531b05029607d80ff19da027c833408f811e17346c6408f973e0234617801f00ea178417c8f3b00860be46c183ad075e362c0478d790422344403a8695014a1dbc0908cec85f31c846c483af1b1613840478d79042201ac033836d146a0d0c37186c921ba149417c845d1b0a196c1d48381213e1d021d7cd11024e023461783af011e35e410885e11b023df47d588dd1e76350c78f8aa103a63baa46ecbfd173d1c862f08d81011e35e41088b9f011a30bc00f8d1100ea0d7c88b86950e42362c1d781270edd1c860468c2f1a2217846c08b9f003e0d7c88b80a519da03fc529463786de3a1a052c6971f1e1a540478d7904222e7c0468c2f003e344403a86370e5e1dbc6bf8123197e029402480fb1c1518de1d683a91b063db46c245e1811e35e41088b9f011a30bc00f8d1100ea443c6c183ad0c6e36241ac91170d2a17843b74637a21e360c1d6808f1af208440468c2f1a2201d41b98637209a3e3c6a1803b0a420cc488081d3154a322420788688c6f34442f0c121024633b47ce8cbe8a2718848988a470ce5123e3a28a4082f705ec69341338266123c0b9848f0a26237431b81e10bc118de247851311ba08ec31b91bd0c4a1c846758ab9160518de247851311ba08ec4c245138a2644f4322848f2236121c7508c4b13a5144e243911b227a191475089d3090e446c154913d0c8a144c47f8c36837706ec50b45138b26123c0bd85130bc1123e24781338c6e04cc3cf4637986e052c31b41338dfe30dc12b816d003a04ca46ec9f912b5151609e8544891f123c88d848715ee191489e48d7802e42f45768390918f2cbc8568e9681bf019406f8f510cb9231615582d88f7b0b643de8658917701bc25b8e7087ff1d541ff48a58416102a44bc49d055206fc5048a7a90e701fc44b486f89460e9c514468f9d42157a059d09b141202cc3478186816702cc0c148698a420cb2433c87319a121960108a6a8bbf0bf42ef91b7009121761da90aa8fdb166c70f47a5802229e2386c70d0f4a2e3c1aa8b908f4b0d5c1ac8d308e1b34ac5c683611a591ac66cc8bae8c97117425f400588b6001230cc17902e623da0a0c0190c86190440886190c9601940a082d31dfa3da461085371dd6193c3268557234e0fd2325c6450c86004c00b80191d261bc485d86b08c3319143258643165a3ff489f806484b3284c12c42618c3209843868ebc8ddb45bc11d885c8cfb374491f458f8dfe4422158c5a10b1a0ac22bbc58f0aed078611d81e08cdb1e7c0b68ef483c305cc0f0460f9fb62e641b08355172d122e2ab8559091615ee00e8992891705b406585570ab2152c12b87070f52264c1cbc6331fe60e5a070c955134a26dc43e80e120150e5e30789b0862f0a7459c429f8b32448c1cb839109fe01c4035806f24a22d1418b419d8196155c2ac854b0b32122c0b685210af606747758e6b07220a6457e8b391e9a244c4c79033132906762ab82990af6122c29080cb053e155c2ac80030a962bf40ce800d0dda1d6c3e0866d0cfa219c79d89a30f4a06b45c580ff16fd1f062e781e31cf91bb62bd819d001a190c2ab80cb0a96181c0358391195a18b47b8457b8196155c2bd806b0722448c1258299033a2314336cd7f21fa2ee22bdc48b0a361484065829f0aae1564001854b15fa16643ad857b1dd639ac1cb839100de4944827803713261ee4376886f032a22922bdc48b0ab21484065829f0a962bf42ab8a7f052a15ec59c891b136e255458689ae8af7156432e80cb0aae000c3ad85210b32181c2e683b107b642ec73e8f451d2a23148308e731bc62ee46f58d19183e19b46f4448b8196155c2ac80030b32007424582bf1f0201ac5548317037e0a5446287ec862f166424582bf0196155c2ac80031f0201ac554816f003a0a7c2bd8011002a02f443c888c853f155c2ac8003053e005c07b429fa4da0e4212fcde91b660a7c67e40db975a1f1a065c0cb1f0e16cc2cc80db04be2d1c2ed425f862e032c7c380db0a42156455b86210dd618a472782b7077617cc30385d90f820a5412f84e109be104c5f491848f830adc3e087e914fe231a18bc0cb1f0e036c2908559156e188415b83bb0c521bac82f8607168e3b9418b82950f821fa453f8b448f83190426f84b3121e3bac7e443179dca2adc3108f870dd618a472782b704be138480f881c84bf1df4260822b08a226648c240db819613fc2ac8ab70c423e1c3758629056e0eec82f85990a4600747c08479097a12cc06d8ea70bb20a5422c8d7d1039036e55b86210dd618a47278ee50fd20f6c0468d43052a393c0c68a7f0392005482d80d701b6103c0c7c7c1176d036e43c886f10ca21f44528173067e065469d40cb8dd619042cc8607220e237400b8309062e156429180db0aae0eec79b88bb08f211bc25e8d3f03f23a34065916b0d264602065c6eb212e035c006829512521cd460f902d1e76346c12f80ca81b7166429188df11ba442c33b86750b9a0ef42e7860b072a00a42ab8a7f052a00342ac88d701b62ce481640db8b32148c2a5909702da155c2ac82f911ae2f3447188e501b606b44d78dcd1ba6107471c40db82da))) (q (ReplayFast.packedGroup 6 0x3eac36b8bfd020e053461782391a6e3e246bc411398ca1a743a1878e8223361c5cf83cf091e36040aa802315d603ec5368c2f02220424089838508a9123e1bb837088172ff45c08696879f05540604385870a23fa1b8c37102aa1f946c4437182aa114a0ebc55f0bb20f3a0aac1551b0e075c6c48371085e102c40b4477883e123a205c40b1b0611dc18381551b0e075c6c48371099e123e5158d8a88ef2e7c0aa8d8703ae36241b8840b1b063604140844398ca1a743a1888b041510be1b08b9e8817075c187c30f1b110dc60eb8d8902aa361c1b88d8116020d9c5cf8c650d3a1d0c140888b1cea36121b8c1d71b120dac1b3c30f1b050c861d084cf14d50c3e20e84211b1641b465f428189ae3442105c6c91b09075e2078d8102aa361c1f981d7069a0dc46c182fb173e00940ae8c6483af103c6c081551b0e0fcc0eb8d830d922e7c6c281ed86ba00940edcc6505fa05720ebc40f1b0205546c38167869e20420aecfbf0d2d0556011815502ba059c4a583db24420edc6c58acb03ae3cec481913108b1075e6c58d83083a36220b3c15506f22c046c481671cf2209421e882c82bb008c1d883db02ba0de46c44167897e20f46c5415d876205542198b01072239d400b8d830842107465f90691b1505561ba802306ce360c2078d89244210746c541538ba235e2095d10f1b05033e0e981d703b635d42d88d36819b030405e80a3082502ae04e8f00811f01f466b804880eb02747808d81003e0d3479d835d0d92361c5038f9d1b0a09b467680fb0bbd008e03a8c2f011635e40528d8b1a22023c6c385e1114a35d401181ed1a85008e0118069019901d60528d8b1a22023c6c384d30742178403a83c90e8e3e3c0558049003e2e7a055c0cf19123444055806701f603fc20540cf811e361c0528d8b1a22134c1d085e100ea009c08291b9009103360b381c8815702ac0668ced019e30bc07f8d10819f029401180cd1cb233b405580fb1a2203f464480a11a65033605580fb0046019c4b540ab9a2202946c58127011e361c2698075029202946c5808f1b0e17840aa40a5804617840478d8700ea34440ae812b1b022e7c44180250d2a1a5c34d81bd1f1e1b5c0558ced014a23b46dc8149185e132c0458e8f1af2117416f80e71afe026c0a940a5814a30bc68880ab19da03f464480310046028406780bc815704ac6c085e1011e2e7c44186950e4a033c0118d8700ce02ac07990b9019902960958d810bc2023c5cf88830d2a1c940678d110046361c03380ff014a33b46c280ab01e6117483c40cf841633b407d812b1b02008c688815d0bc2023c6c38075173e220c0128a6d0d2a1a6c6dc8c2f037a1b5c04581491af2132c16f8e8f1afe117406780e7013632fa105c0fb025636040118d1102ba17d430085e1011e361c03a806915d22e7c4418a6d1f5630bc0458321009e35e42218f6d1aea36141ce8dd682bb04940918d7f02a7033c65f412b80d604ac65f81531b1210844b78d82814b041405241539a2242a46c18153011600d40118d4302ba2c72095c023014e41a2066c45d20f23612044c4d7217e445a011c30f1b02082c6c48b9f0a6230bc688808f1b0e135c0458d79019a178403a806715d22bac29e8d83073e10bc6c68211011210845358745197e0084011872f0ede03546448d371afe048404e828119da0c345ea8477025510be0478d870a7a360c1cf8531185e082c6c48b9f1a22022c6bc80cd00d6123c6bf866f0b5e10bc0a8448f8e5e123a29ec30f1b0201ac4b7430f841636245cf8531185e34440478d8709ae022c6bc80cd0bc20c84441869d0e8602244458d8d1b0a0c3c29c8a388a6334445cf801f0416362406685e1011e361c26b91170d2e1a747c787430bc2023c6c3807500ce410402483c919120e7437140a5814a3222205c56119d9082e205820b1b0603346888153985e2e7c00f808f1b0e0e7c2f0807502a61a8c39e87490792132c747845d00ea019c820804915ea1c82205c0cd04160c846c085e106ee20421e7c5211a850c865cf8d830bc201d401280430d2a1a747d58743011e361c688808b1af20e7c2f0807515d22bac80783cf1b0a132c1278ced02421cbc08f8dd71afe36342988d74841703340358ae915d60dc429e8a34819b03346c5808f1b0e134c68840cd9b1603343a08c2e82a717847d58bfc826311747c040cd8262360c6c585e1011e361c0458d791a2203340a98d8d0422102a0a9cd85060234440458d79173e023c6c38d8b0bc2167c10581531b01082e012888b0e921d1c72281af0e522b6410583210ec6450a0a9cd11011635e40478d870bc2054c4528d7482a700d40458d4303da4212066c08f1b0e0e842f08075079e34440478d870012022c6bc806b0422082c6c68d750afa0e4c00c80cc8263362c09881531b0a0c3c46e8c2f01161e6246ecd8b0e831d045cf47999af208441058d8d1b7635d23a0c08f1b0e0e842f0807514ce17845fe4153811e361c1d085e10e821d243a38fab0e522b640a98d790116237461741538422082c5cf8d8d0bc2023c6c381531b02009417e9143064206bc3b147418bc2023c6c380750791002600487448263023c6c38d8b0742178403a8741197e04c473b4741811e361c6c583a100ea1d043cc8f9d19d91d062f0808f1b0e01d477b45e1811e361c035834d0bc2) (q (ReplayFast.packedGroup 6 0x3f4073867908d20f8c27d8796823f027c6c380a11b02319434d86d7073e00246888087003e3224011807500e6082408f8ced08f21ccc2648395002e170492f411f824203f443940099a22027c6c38087014236046c5812709a6044c0a480fb173e0d7400441138142360436a8fab18ca2e7a067c0a11b020d341a786c91b05027e688809f1682033a051c45d0731028600f8c89014230bc051807d020a3442051c09f023e044a050c09f06ee00d4011805515260c24575832f15162df204fc143003e32240c88d81077605546768d89013e004c1c88b9f08ba0d7c3328d10813f06446c080a1185e008c02a80fb1a22007c6448d8902aa33b404b88610d7604843308d87014604f404f4191814230bc0118ae91526315c82588c5155105560aa81438286362a0aac47902721cc439940a19b12007c64480271a2201e4082814300fa362c0508ced08f239bc6c083f902aa32fc60684cb049d055623c8bf4814334440a18d8b003e3224082807d1b12025c090809f027a028c35d8861014236043698e6f1e863b8a051c6d50145053623c90b9002e3f220a1c37d1b12361400f8c89173e00840a183211b0d050e01183b102860f6c1ba8d89003e32246c083f9083a360c73a8aef1a22134441841439b1210741b88d8282230f6c047c49b065901f603e8d891b0e007c6448027022236141ce842f011d044608881431b0e34440aa8b9e822301f46c48d87003e32240138d8306aa0e7c047407d803e32240138b9f00fa044208fc3690d9101f66c38b9f14da360403e834d1a92050c1838a8116761aa43a183cd099614bc77641139a22033e5cf80cf1b06007c644807f02261a6c36b811f01f604146178ecd08f2362c2148a9b197d047e1d88023023e0de41ed411f899613840a481271b15044e03f801f191200840218f3b061239bc23d8a970501033e00f8c8919da025c07e8121173e008403f80cf0daa1b4c7d58f430086039c0418f3a819f2e7c03f801f191233b409080fd08660ec41e3837d0046052426583db069a2b4c33240a1803e322407e8d8901422e7a051c02311d20ec40518d7914de088c3c340a3803e322404b81210d9a039c22e802311d2028c6c680cf1cea360a067c121075a047a051c225046235e403b8d7e8143007c644812112e6361c03f8ee10c56362c6c08ef11cde360c22e83590cc9027e090801f1912025c65f8b9f00fe1e8c31586cd1b02039c041c45d1cdd01de0428a5c8057361c015830706d61b246c28eed173e020c2658e7b0e8e3e3c03b8c2f006a3fa203bc01f191241046884075803e322409e8139197e344467680fd0e9d01266328f1d111500ae6c08d8709962e7c63284430d3a1d0c4458d850aa6417a00fc0cf0056007c03a8cbf013a01dc6c3926f173e01240a64077813e360c1d980a10686027c6c18077003e00ac0678311160a0312050c3d5019d01d604f8d8315d22bac08980170142028c03a8d87076618da03acb9f0226027c6c180771b022ba457580750746150c6c6411380ee360400f8d8902260d7c5cf4113822633b45cf8d1100ee360401580cf0996030c34d86d717a60c0c617414d9a6630ba089c1131b16007c20f8d88822701dc00f802b019e2a6458280c08187009488b409f803e0c3a03bc01f1b120d9c5cf8077221e361a03bc14d185e027c024c01f1b120d845fe869d0e861a6c36b80770056033c26583c907420e746c58d8521720124676409f860e0dac04e8cbf003e11dc6c4401f8226030c00f86e11b01007e0678b9f029a30bc00f807703f6361c2708d111b16049c1058d85074e0bf415d8ced013e064435482370d69027e04f8d8500560e041c2c45d01ed08de679823706e717646bc42bb81fe177a105c11301861b220fdc0c302262e7c03a839d04150536011802b0b4d044e5cf8d830226361c6a4839f00ea3604041802b019e132c0118aa9185e299c5fe4113818600ac0898e171b01044e0678d1109c2362c0938b9f00fe0eac0618d8309960d4c01280430d363eac21486d7197e053404e8ff901a228bc81b8d7f1ef20aec40f40c3819e00ac22480c080eb033c265811280572bac57480cf005630bc01180311e2d00ae06780fb005636045cf8d1100ea361c0fd815480eb030c676810b1a222e7c0158d81019e127457583851b12103c1b98074870b01dc07d84cb0046443c6c1835917fa1a5c34d8f8f0dae052477081251b1635fc1da8b59148635d434c8d78818734445cf802b1b0200e406784cb17a61b547d58bfd069a07ec0618d8906b2360c736854b15bd07ee24e84ed1e9642a46a4407595f20cb2030cd8d042235e2015c02b00ee2e7a015c0cf005607ec65f402b8056362406780fb099602748348d8b173e344409381490daa3eac03a8bfc805700ac5cf8ced019e132c1af8bfd0d361b5c024cbd31a2100ae07d80491b060d440158111173d0126688802b01f6033c265802300921a7c35287250dae05240308127024a362c6bf83bf1eda2d6451b8d851e6244a20fdc02b01f6132c02481fb0d490dc61ea86c883f71b5c3a78d1082232ff403b8792819f0f3c07d811106e20d340fd8c2f0bb22e7c6bc80cf207507ee1e781fb02210a062ec8d4283f700c4594893715d22bac0fd41119b0e04446c4828110490556043840a820f2e7c004c78d024e021c3a4874b0012) (ReplayFast.packedGroup 6 0x3b5c0aac33f03a9054e2cc8b592166148c33f83091cb20cba0a4c0070a96052427685cd1cfa3b5c56a83d909ce156427f8c03069216640a9838f096a01cc7a281550a420cbc5778795031d055627f904f0a45054e2e68ad51cfa181c16c84ff0b323e641c8852303d6448a0a4c0070b3212540a4815315aa19fc27f8557000e15642a58c0306920a7480f4153893612542ab80070ab2152c27f8c030692319c290816f1dae2fa45db4149892a195c2ab800709fe300c77482f30292054c2d985cd099213aa0a9c4ff1806166473e8e81165d05261628298800f156400382490b9e05243508e7c82930dfc124912309fe190c2cc86070a9617642e78c8102a62fbc24d8b4f09d20a7c1dd84b51d4d001e1bf86c909fe166432180070aae152c2ec85cf190239f47218153003a148c4f28309065e126c48481e50316404c2748149081e0a7423c81150856002405088b31bc1054e2e78e7d0f82413a003c01106fe13fc2cc877f0c0e054c2e784231cfa07940038f0f117605220a9c4ff0b32148c3e08422800f152c2ab800f00220dfc27f85990efe181c003832b0dee173c2118e7d03ca3c3c0a4806f040646040ce414989fe16641c88f8122461f0429141438316300a09ac1ab1bc103fe5c58b7f16aa2ef407f80a0809305e4024412b90c623bc0a288d2823f0a546a1411b84fe1a02089c7b524b503a67fc80e8820f0ed434140fd823616ac59440af9b6e02bc2f9830a81cf065400440cf944e199c4c140c38cce2552054d27303a9028619f887c813f152c80e87eb03ae17642e68ed71cfa1a1461640818baa23fa03ec591086901e65e381ad1b9101de6d68bc680eb1e5406880a9082d01861b58eec809305cc3f3404389663e141188674805706943138f72804f336c65691aa804704e439982d515a900260048d10803f0f0c33788f48013009c0158d8709a6021c0048d85074e049c182802b00fa30bc0218d810046009c6c384d3010e00246c283a7024e012400f8ac51b1a084410b8d791aea41c407d906a803f00ac6a48fab0056361c043801f19122c3c5cf40498056009c6c384d3010e00246c287491cf5008e013802b1b0e134c0048d85004601246c04023869a00ac03e8c2f004e361c2698127003e32240118b9f022601d2021c0091b0a009c0158d8709a60122015c027024e00246c2801f191200ac6c0802f00c201dc03c834d06da2e7c6c1807f00863eac46a407980c2009c0048d85003e322404f8c2f00f24104040869e813f00ac04f8d831e76018400f8c89005636040178027024e00246c280cf11aa3eac0218b9e813f008c5748aeb140e004c594894b00aa392c8f140779b1200246c2802b1b02009c1d38127018601862ec85cd00c100ae013809f00ee2e7c0508ced00fe00ac0048d85004e0e9c093910f1b060cfc07388731fc612a439d85cd0b5a3632073c1350046082403983b71b1a08441b940a1973e01fc00f8c89005600246c28027074e049c2328bfb0d9e06f42b786d1028e08e41b94077805601dc67680a1026a2e7c0048d85004e0e9c093801f1912008c010807f00861a5434d872d0e4a020436b8209029201cc1db83b31b1a360c1809087094a16941c340a1804e027e65f8429025501de01380091b0a007c6448465023d01d601091171f5e4302015c01f191203ec0828bf3185d009e0048d851b16009c1d2839d1b06361c0158ef11b0100ae01580091b0a009c1d28d83075236341d78d89003e32245cf8021222e1a5c38c83f905fa0c7a013c0271b1a00ac6c4807505f22e7a03ac0271b1a039c6bf8125005636246c5801f1912008c5cf802100fe445c0aa869b041e085436b8d79215a01dc03a8139185e135c67681e71b0e03f431591d51b0101de092801f1912041403e807702a5009e0738d7f024a007c644821d014230bc0138079013e05545cf409f820e36040158d891b160d345cf8359013d02860838d810056362c0118ae915d605741a680a11b0e0ed48ea814317e505760738d7f043a049400f8c89173e008403f81559eaa445a0a1c2ab0b3639cc1ed411381f62aa2083c0e71afe0874092802b1b12030e5cf835f00fe3d5406140e7805636240048d85003e32240738d81005e0fe417e8b9f06be057406140e7973e039c0158d89020e0d640954107803e32240108d8b01ce445c34a86e91f5601fc09f8023076a2cbc6ba82af001228dc5218d8d1e6235e45258b1702423e82073c02b1b12007c6448d8709ae21945cf40a19b120d341ad83551b02027e5168d828057362c01580a11a92362c04f80231dbd02860508d8a80fb007c644810500f9033e03f8b9e8143027c408404980922e7a04fc37706f236040158d831b0e021c5cf8c65110a1a72015c0091b0a008c8548d81013e361c043802b069a2e7c632869d0e86403a015c023003e027c85483bf06860c440508c530055028651a8551077e0d0c18880130046007c04f90a908a22bb45b484c100aa04e4617842b00f9027e1df84e11f95002668880a11b02027c6c3808700120ee41dd8d831b16044c1a7812709a6052407d81068013002404f8d871a22007c64480cf01ce360c73a8f6d08ba33b408fc665173d039e5cf809f1b0e0e7c0508d8105f600242518d11010e007c644802f06fa31944b68695037a186c08f84cb09aa093c67680970242))))) (q (q (q (ReplayFast.packedGroup 6 0x38c107801e83af152c02c8487000e033c251800d0f42075c8ad8e4d1ff5075e00e8059093a44bc26f84b7097245ac03980910b7e080a02cc0071e6e18bc0ee912108be016400e80df15f2075c15641dd800e075c006854b003a18bc2cc84b7097208248b580730d2607747c182030bb50776479918083af152c00e80070b32181c4f880e30c8212dc25c820f22c244bc0ee8a1b13ee01cc851823281c715642a5801d0c5e001c22f912100b2079c0fd82310b8622aa00fc0070b32195c26f82f3003e176a067c29f0b3e075c10185570b32097c2a589e50ab2001c79b8a35019e196c25b84b914c6087427680e30a4e002482891f104421a1c37b40e38b3e001c6fe8d1d1bf638dc04389971b62085c2b88b31142a23f438d817316c21ad40718fa0843b152c2ac8a3513ca126c26e827f0012149c8e88dfe819f167c2a58559146a0a7c0eb8203043a08dc2ab89e5000e3cdc25188d9067e1c2c067849b09ba281421b8dfe819f08d457c81e51b6237ec2b880ce853f08dc532427f84421bda12fc5d903ad08de2ab80070b3e075c101820f0b32152c4f28607043a4584124820a843b167c2ac80071e6e16643208065148604fc2ab82d70a962794001914b0415080e2ac80071e6e00741018a4501bd080e003801d0c5e181c10181f304920cdc0be800d0a961484395821d027e430a10ec01d02da298c25b8215a2b63e5a101c01d148a001c11a86070406062c00684c5111e152c2ec852111e63bac8f584c90ce60abc496821509ba2be4156811517aa10141f8421589da066c24388c91cd2253a101c54b03f7007477591eb041e001c2ec85210406121c26e819b119207ea101c01d0a421764303859922c2001c53b8202841f12dc25c8ea683af167c0038f370b32176c740854b07a6137c0eb821d1e6a083c00e89f1042a08c62cc8559003a148400385db09be3cdc74083d3043a3cd42a585570d1e016468284e10d060bd4118806d027a1a4c14c905308261edc5f489530f9908c62cc91cf0bb50876320868300c9085625c820913ee08cc559420f8b3215642cf85db0a96075c26f8f350aae1a3c003848d1299082e8bb89ed0b4228543ae88a883af167c2cc85db09be13841e9854b0aae3a042ac80071e6e181c1058295001a27940eb8c9309722d6c559809f0012149c6e08d1d1bf6258c16f8de5165e36c42b88195124d027e2a58b5b0aae08b472781a3212e004400a92291c9603e440d825f013e20720ebc59f0b32155c2a580070416003414a85db07a6156446c84c909c201b40d28b5b03ae407a105c59f0b32155c2ed84df09c20f4c2a58559000e181c104800304161324036813f027a1ef41078d730d26068445881fc841f2d6c80481eb031d082e2cf85990bb608241e984610b3e166474085570ab2176c104800309be0f4c303885d055a1ef2104c4b922d62aca101cb39119241bc0fdd0071329079e3228abb01bd06764d988d1032313dc2bb415d8db237820a4c077018b04d400440c3846a128c0038045019e185c4f64045818626da011c5010a45001e27f8007180601140a48033018a008c3bc91490dbd054e82b88a6804701140a48607018a3c3c27f803b0b9a39f48598ad509160f648a7849502a6001c2a58557224200dc01980130ab2300c1a4845709ce008c3e987cc818b052400380c5135105562758f6109d1054e0a48045002613fc0038c030c0e3e1c2d98ad50722032c8598f0e829301142ab8011000e15642a584ff0b32148c10f832b17d24a2a062c0c5000e01140bf84ff0b32148c01a801d0aae081c39a86070c860cdc647854b13ca004c2ac8ac1002245140078c03069205242e68ad510f2382c0aa848a8293011427f8c8f0aae15640ce40c5800e01140bf84ff0b32148c01a81fd038600742ab82070e6a195c0098559191e2b043038643066e003c2a58c030692131c06284b51f321ee40a440c580e62acc0484045818a01142ab855909fe16640a9848b0b0e413c2bd4153818a155c00381531dca44847d285990bb615640ae8191033b115c275415d8aae001c77291211f4a16642ed815d0323024451b415d893613a20a9c0c5008a13fc0038c030ab2190c2cc83d90b9a39f456a904f0916448c114885d17de054c48440c5808a155c00384ff1806156432185990c0e0cdc0ae83d90b9a39f456a8f45091621740a98f0f121225a41c880c5103a262440a8813239233720aec6070c860cdc00385590aae16642ed8ee50b3e05240b6815d032229fc81382af033a396c43f908d1341067643e8c49134906460ae814902da001c77286070c860cdc2ac85570a9605be0709055072d05760a4817d000e3b9427f87790c86181c24a8f0f1d76243c57f83e1091505262ac85570af501162ab855902923d840a48557000e15642a584ff18060d2430382d902ba13840228191054e05ba0c8c0070a9613fc2cc86910aae3b9489085db1f4a024451b82d5096a0a7c90d4045808a155c003854b003a279427f855918060d249398dc11a9e06bc5de40458aae001c2a5801d13ca13fc2cc8523029205742708ee522421de42ac8c030692190c30384571c2e0c94201804514ca3cd47d2809100461ee405081d482bb05742e684e882df148418b415d8c0e0b6473e815d03d6413a0aec4ff000e156460185570a960d2400e89e51cfa) (ReplayFast.packedGroup 6 0x9b48864043896619d402180ae813f26d42598495013e17cc310862908fa40bc1e583b10216158c071839301e2001c07540f1896617cc1e58ac681d701ec25986771512088c116859b2202047a071c07b0af1027e4da8f85076e010c2598675092a2dac04f80af826e23aa04fc9b51f0a0edc03d85791fe101ee4da83d9000e12cc05789f70bae027c15b807a813f02bc4fb84b3092a175c4da82b7013d02be07184b31e921254038806b00de26d41d88bb3076e02bc42240e38966125407185d701d611f407883b1136903c624a84b301c6175c075847d054e03c42ee85e500863e1441a857d048e26d404687aa81e3125425980e301d611f41538393002e03c40338a0f229103ae2f983ef233a19d2071c4b3092a40bc24082730bd60fb41de8aa3072503861df923681bf42443c140cf85522332064c7b505e5027e1e983d509663fc404f81372192115c7ba409f87122a52003c557000e20b2022cd4f1166002200fc5572241001e3038599003e444400380450552003404f89b523ee0f64929409f83be01162ac854b008a00740b6862f003e027c259915b1c72415c35e409f803e125402285590c5e287a022c01f07ce001c022829b18a50116290801c803f011400f801d02da2b8202cc877067e222200fc01f0a96155c2ac80e2808b155c0228274803f007c02c809f0bb215642ab8154813f027c2ac854b0b322d6c2ed409f8ab2039202dc54b0aca19a487c4059808a155c2ac801f000e132c02c84eb09ce42ec2e685d9093a20b400e85210f66016c3fd8bdc80b7204454e8be9184638bc6228e3d1a5a38fc012812710de0844159823b167901662ac855708ae01162a585570ab2007c00385990c0e126c27484e716b617342ec8433008a1acc4848059013e0a6402d80df18a6033c1ee85f301923e7414e90ff0d1e409c09688f901c2279443e88a91132390445640e1a2b618c43ce87590861037e29081d4819f0384629409f80123e9c5de405b80b2152c00f849b09d215645ad80450bb2155c14c817703a901662a5801f093613a42ac8b5b008a1acc27385d90b9a001c85d85570c0e3b5c04f8dab22420164202840f0a8e037c02d8177013b0074416405b987a37ec68e8e011b6237046f783a7024e2cda02cc5570a960164416801d0a42425c0758c5280b3155c00f854b0936027c890859909d215645ad80450d662424273860700b2016c39b85190806033a02dc5210d261ecc629806d1caa23e44464059803e126c273854b013e10cc00e915b0cda18c2022c01f0936139c21984e90bb2173400390bb0a9615645ad85570b3204a402c86c11212027c890805b0e6e314c0b6869302b21ecc1f5806d1aee03e4022405b8aae007c24d855900b60a642a58059013e448400384e90bb23b5c0bb8547003a07f404e89e480b7007c2a5849b00b2027c09484e70866016c8ad801d02da425c318879f0dfe429c075c5f30c020fac14440df8c5a3d6a04fc4e90b9a43fc33b8629160d016602c805b8aae20b202cc0df0aae152c00f849b09d2176427380590532350c0b684330b9a001c2cc800d1eba3f4c17a84e500b623cc4968009017a10ac0a987dd0a4e027a06fc5590aae152c00f849b09d2176427380590532350c28d816d086616647d685f321fe1e245fb8e39105901662a585590aae0164075409d84160cfc0ce4059813a003c094801f0936139c219800709d242ec2a5855916b6155c2cc816d0a3605fc01b80331f5a037c2f990ff00b203da070c17120a5027604e851b02da04a400f849b09ce10cc27485d90b9a001c85d854b0ab22d6c2ab85990c0e064c32e8701001217bc0588319244631443058629224202f4479902721f6279407081d780ee06b44d1419382da04a400f849b09ce10cc2a584e90ab22d6c2ab800702ee314c71485f307d605f487f8b27224203de07b8045808a02868ad8e38808b279405087d3008905de00f849b000e13a485d85570b32181c14e8f4922421bbc2a388f301be409a04ec129003e126c27485d90aae16649148523159a38a42fb85ff0be2350c04e8909051e05c6173829c8253152c2ac85570a4203ae00e80e3a4e62792067c2992132397a061c26901a502964c4833f0d8d027e5a58fe502e200b43c840878f96447440940598ab2007c2cc86070006458408a8fdf01d5011646c819c803f001c2518599019e007c2ab85590a9628d402c813f0972170c53f808709c2176c11a820313ca038c02240878aae016425c9121000e3cdc09f8065003e29fc2a585c3027a01b42ac8a35019e128c2cc8607010e176c26f8e73013e007400687a10a421a4c4bc90530826247204fc48d13ca1cd44b18cc5013e129c19f8662813f34bc16f8e20810f155c02c84b90a96001c2e1813d027201b42ac8a35019e3cdc2ec820313ca13b424d86f713260cfc6978e3b1b3e340466a8e37010e064c0ca812880b3027c455801f212a452c2a5859900b2080c2ab89e50ab2030a04fc54b0aae007c0038599096e298c04f85db143619ac3378241014a0a7430e90f902ed02960068295205202944f281951251027e00f85570c82152c2ac80070b32181c27084df04122acc739890f001a24a414a809f01ce2792071c33f053a380a02cc8ab212a176a00fc557003e152c4f280cf000e27a427b857711c1007e02c854b03ae)) (q (ReplayFast.packedGroup 6 0x2d7412487e681b71f543e887d71b6a1f1a067cb151ff221e406780db1075033e44a84a9048103262a88ec3014e02e4013802b07163bb40598ec3063e20f4408830b0876212419f81951b3902e684e8ffd0a9a155448640a7804e09fc015838b0172029c31d85511d8609fc18c80c9016618147ad81a5160e2fb4034806d10ce03d4554883d10f6036c5a881af0519032630285410699029e05c802700560e2c0598bb7014e063c887836b107a20445ce83611add02e6761919f1ff23e5406440a784fe18ec5db802b01663b0c1e280b902f21574053818f1dda153442340a7a33e3fe4053886b0a32432a05cc43b09a2135c40881790aaa156c1ba88510ff206546d14027805609fc76186050c424324898811305d61cfc0c7864101c214e4013402b81663b0c30280b90c9a125c25f917d01fa033c3df85410056155440884071086066a07ec0b30172125c13f8e8f22fa12fc7e1875b02da195c17982af10ba27dc1df82570dfa3e7c15081b516e2060c2ad852106cd033e05c80b3092e3a3c25f8e7f0cae3b0c8668321016602e424b827f1f8612fa05cc27f0c0a02e42fc8f27016602e41f3917d097e0fa476180fd1df2067c06787a5083503f605c83e907d617e409482bb01f904a60838ec3219a063a083c3111455033e76190cd019e063c3df854d0aaa171c486819e81fb060c37785210835033e1b58a2a817309fc05c8ec3219a104c3b5841504da02f43d280cf095e120c2d483bb11e603f408384ef202a485c0c741078aaa0c440d1818e81fb181417682d8819f105420980b30c0a39fc25f86410aba077a05cca990ed643cc20a40b38166126c27380b3093613b406780b90166126c2ae80070b9613bc1f39094819f02e413f80b3093615747618c050c0a01b4037813f04e204a453f8551000e079c0c181a5031d02e6059849b0c0a0aa42ba8a4d019e02ec05c814f01fa023402b803d0f36041c53f40b985521814059849b0aea04e406780b91dce24fc52640cf855202cc24d855d1d7e296408c91a10bf2464c11b40b38aba3b0c30282bd055212742ba8a4d068a283406785e70232023409c80730aa2001c12282ef146a02cc0c740cf8aba204415e849d1d860d14875856b065e033a15ec27f1d860af47d890cd068a13ac32b85d905e50af62a8855d1d860af40d38eed16b620446d08ba6857b20a4060855d1d860d3c1e3832f06d2204427e82bd067e0c6c82d87f306c6068c0ca87cf191a30c40828d12857b09fc2ae8ec30c0a204431d87f3032a0acc58387bf1eb62f241ee82bd1f8e001c42a43699d8602345f980550022068c40882b3032a1fca1a7c55d1d860d3c1b3905b1552068c0458869031d0d3e13f80c10aba3b0c30283691d32416c19781a310220cfc358886903aa318c0f38879069e13aa1b4c55d06cf066c408434f8272302a1a6c1a500e23c621a2d0cd09cd0cbe361868d08421aca190c2f3031e03844fb431f907a369218cc6c50d86107c34643178c0a190431083128623155451c430f8aa2068a185d24310210c261b78d6e860b3c4c4cb805c8607149c717430182f2209a17ecbdb040d082e28f820a85f7000463b895285f30d1c7768f8c85e32bbc0798e55001e005c2ab85ec85df2c1c93e42e7840e0bc40fe42dfa08a2a1c8a542d78aae0cb216ac19b0aae176429b8bb6819f0aa43028ea115ee0b541968783019d0b5649f819a858b426c59a42bb854e32aa159cce117460d7c1ac8d92853f0a7c71f8e3506a62f9214fc29f1c620d645ec429f86a20d7c5ef41a7868e0d2400c81a68537157419642899aaa06ac5e2427f84fe3774414427f84fe3774761819500122c1c84e82f484ff3b0c3f94275a12e0d1c124922716f62f8c2148bdc84e319441a140ef84e203bc92e91c081df03bc0038463005a400a138cc9b105503be17791d7087e3064408402d8d4e10cc0168aef01621844800402d84e203bc219802d0c8e20ac279861116860c6c45180b10a0d09c63ff80ef0866121c413801d15ca05b4058825b04bf1c1c3d482478c2218ca077c0ef048e001c4e440ef81de473421c89ee81df20841fb8611168500b6016843301de091c12f8007110d097e12380430c8e0d04609913b02da3982123c43d10490906252889a846f126c8478ebf09ce0fa41988139006a1dd2119ca1b00e619cc11185da846314e45159130844b08943e2402f97522f5c5b68b7b16ae00bc091856d1476065489b422183522e5210ec5cf1d62088c28942179d6e0ae47de81a904c1083e31e8d428417166c0c14209a2fe0e4a066c0cd0835080e0bc825b04e20ffc38241fba3a63d7a0f3c2ed1c35077e01c826d017a1e0c28c91fa83bb45ac59f41d98306353a0c9c0490f2105de84b881a828317c40a04171808640e2061c0431f6d029e05380c282af184430f415589fe14220a9c58d0a2105062f48156826f164c1a2412d8b9a210c33841298c8619140a0852a823f148455481be82172c1c00440f7881a0cb2078c29103b103ae1678a6281c73f3c5c940af803a032c1648b44813f181c7e6407b82da0d02021c0430b9a26d2021c49509663e142f9847d226226d404f80431eea01ec1bc84570af242c204fc4b3092a0ec41db8ac880871254259807b1fde027c24a84b316d626d40578f85076e010c7f840af936a12cc24a85f308fa) (q (ReplayFast.packedGroup 6 0x155c3c28451133202a41ed8233097a19d4167813b052a24f466640a98aae02740b681e7105902262cf8c6701110276034802d0ab2001c2ab854b0cd2483a011c325004500b62ac81130aae027402980af0b32001c2a5875f0152050c0b686db025a176c016845918cd00b607f9169005a2b820a1c5990a96014c0548557000e007429184590bfa245420b829d0eed02a60578053224a16642a5875f0aae044c04e800706563c5400e89e50286055c7a08b27152647bc05485db22d23a3c81480ff014e19d20abc54b0b321d7c78a801d000e264c4f288e102ae25ec0b9823a82af0cfc21d87de8153007405441438aae001c22c41138aae027402980af0b32001c2ac85cf224a062c26286730ce21304111849707ce304424182ad1ec60b4448a8687238503fe46490031325027605780530c4e18a431085990ab21d7c14a800d013a038684b80e0813b27944c9833f1a9e2ef40d581af001242746e040538aae014c193854b1e2a0272029c599095602bc029849707ce2bb486f9123018d031601b815c80a7014c2dd80ff05963a9c1638557018a0a6477440c581fe0b1c2a580af0b32155c0ab8641018a181c25592591a7e45540a1873702da44bc05e8112828703fc2cc8053059612ac3d685be81ff014c00382bd0b76031433a84c1027a152c05980ff0aae146c2e782f30cae050c8b3841a8287166425580c50c82181c7b582c081ff166429185ff0aae173c14782fe818b02bc029859f0a9617c430586210ab248f45a4816d017a0224003916718cd02f60778e3880a7001c2cc8053247a155c0ad85590a963bac1a380c50be612ac47980bd0285031615e86730ce20b2c74782c30d95014e0ad8557000e0af42a580b30b3212ac32086070bfa17fc2f8815d062619cc33892590ab20b2c74780530d96007417589e5018a03fa0aec64122e1056e0ad85f10ce219cc16580130aae001c15e854b016616648c58e8f0d960bac28d801d13ca0574004415ba146004c2ab8599000e0af42a585591ed60d1c0e482cb0586176c421815b1b6d0b0e2ec82eb0191072600385991ed6155c339815b8be6050e8b38416815f050c2ab8da71f0e02bc416414382b6001c0a1847523da3e1c6d380cb162608a45238e588287056c6d391231f0e13fc91e8143209e453c1c8415b9b4e3e1c27f81c9247a056c74f80ca8393001c2ab85591f0e152c78a81c91dca19a421141c98fd2416c0e442bd80da01c416485bd1e550aee00e816d03cd0a6e0c1834082a30f0c3378150800b26640028bc3107226241a0886919210a3625b88c684ff140c15f8f6882bf057c150423b84760cfc6a342759d62173c012863d05e909c60fa863d0e1909ae31e8b3884bf40dc149425ba2f2466c0e842458b9a44c2120c3db2442436a11bc63d0049081e0128b3e80bf017c60741f1889600920f4c0252255073e0e783230305079e12f825683bf18442a441db8f3e1bfc03d8256839b165456a846f0cb1071625d84bd1d4d06a6584825a834b18a449440bb853a03043ed80ba833f030430482c0833b0ec4046855d07b5057e38b867a829f255c012413585860bd2094c2c32115047616582490b3636fa089c42b111903f66be881081eb183c35881a903562edc3e181d481d3419410340e1852a03764f280e71251033e00c85970a16071406740db8ca6322c329915d05c103568a68186819f160c50c858681932ce440840bb907231ca05cc13500ed02ce0d086932451029e1358d7c811306744f2402fa07e0bda013c1591d1100962a88557004a0a6c01280b31d86009c044855d0fca1fa45ad86c3034a029c05c8183057609240c181d3004a426c59a8ec301661fa40d28b5b0efa1f944088275244e0ed42608bff1722126401740b99d8602cc01380890aba2d6c3f481a50bb2063a053c0b3004a1f9416a8810811303542ae877c804f157413f863b016600943f286c31d861814408819b0f620d1a012c551004a0aa424f860505b2009c01280891f22228c05d82a916de3b0c1778fa30bf235041f485f3093e03a418281e903e2063c179918b05cd02260128ec30552127c07480890a9a1474030832f1a8102267618089004a029c2aa82ee814f3b0c044890d061d02262a88027004a3b0c154849f01d2018419781cd031d009e012849f004e022429084128113009c01285f90a3e3502013c0250306009c7c885f915b9009e13f85370306009476182a9093e03a4302803b030e0cc40af863b06d60cbc23581f9023900960128027005700ec29085370aba0cc2013c55d0e2600ac408802722624114633402784fe2044015838b016620f436280250c0a155c3c584170c02009c2a887e0804f00943c5881100560e2c0598ec30f661df4503855105e21ce406d402580560e2c0598ec305ba009c053883d01723fe401285570601009665d8d711ac234345ce842100fe048c012835f1ace2044044830881730e2c41e83f30836105c32985fd233e148c1808c85173a32ec6b88d61004210841af8d67102239d41b78d6b03b635ba053c027016609fc015838b1d86181405382eb017203241948c87019e0c6406e80b1082229dc2c584911d09037676180a7017203241948c8700560e2c01385510ab602cc06d887901b220f418d849101ea1d8407087030eca037441f8515108103d675480e1a2de) (ReplayFast.packedGroup 6 0x14e300896b195a48ca00ec5270011001615d829b003a251400281cf05ca250403d80bc807b23bc12b4005954e001200ec213003a001637585b91eae171c3138005068211142948f39054e166c124914b0402047200ecaa704250016002803d003a0584029866b03120d02029c03d003a0714002804321460b94029843301de206458083751dc9014e00e80050c220584021825d000a428c17280530086454401e86110c621e9c3b681c5094613641e390e10bb500760028043068205b400e832305ca18444198e3880a70aa43178c75038a00f601e8d0f007a17c400283410c5e3d4c2d982b717f20b241e88b44807b3d2417280050086014c06c8e59007a04cc1a0816d18d6250c4368939125e248c1434053803a00147a482e50086014c2f2860b01de02241a0915102da021c55a40898932389a029c01d1e920b9400280430cea19c415780530b76126415789f7128e02c4571405386824544029816d010f31ac491894280a7192438b82a2807b126423f827309020fb41de8392803b0a6c002c607003a001428f803c800b014c04e800501120072002c053013a010c0028086813b010c0a54087815e021a044c16d1fb1021e09987e323b64012029c497013e014a014c61b07f5000e01482470f3e1bfc57380028053021c2ab85590a962794044802913d2001c4ec84f71326178c4e740898006007c2a5855701c2001c2ab801f12c627640038557003e1f6c2ab800302da095c382876d0112001c8a98559047a0abc88584a309b610ec4c940898006001c2ab808702da15642a5809d0112279204ec0ef014102264ec89e913261c444f64087810e190c0018559003e001c2ce860701123e1c6d385b30196078c0e190d51dca1df41ed8a89039a3a3a044c557003e000c0b685590a9602244f2896313da18540e391f30b3e06d476740898a96000c0b68214810f152c001817d0aae007c290851b02fe1564003865715fe07ac90f8f871e4a1734043822b1d7627f4228819b0915021e001851b03d63c942e68f870a96156490f81f318062bfc155865702fa155c00f852102fe05b4003839112d205bc00b90af08a2066a02dc4bd2215008e7bf80eb0bb5000e2ac85570a96001c00e805b00460aac89a8003005219a44cc84510c8218a48b58785025a06845db85cf1efe264c303819b1afa146474c826520b1008e2ab801d000e27642ab801d0ab2264c2ab801d00b6008c043910b09463dfc2cf800722a6152c4f2801f067e10ec39387670fb6136a043c557003a27b40038557003a27642ab801d003e001c3ed867d12c5008e003801f0aae00744b187db000e155c00e82af00460b8c4ec871d1cae3f5c4f64023810e155c00e855900b6022404e8023132502763148da70b66133419c86708047022428c805b0c5219042ac854b0b3a021c0118347000e181c04e80a7018e103c8e5812d04ca35f2053c6570112021c02d80a706561a1c83a40a78a96022428c805b0c5215642ce808700460d1c00382510d0e0f5c09680bb014e05aa05dced703ca03d204ec32b0c8216743038d3f01b6322c2038e66811315642ce8087000e155c28182bf247a17f422c8413082e195c10c4087800e155c00e801f0175016e2ab801f052a1674003854b0ab2477c00e85570a96037200fc0070b3a181c153824900b6001404485570a96156400f80870bb6027406781290f7a128408f84590e260b7c07440cf8b3a092404385db0ab2155c00380e5019e03a622c813a819f152c02d859d0492021c2ed922509fe001c00f80050c0e0a9c16c84a1191e033c391864301120c94911860314fe09bc7e9409d8b3a092404385db00b6007c153806b0b6a01568d68b5f0022015407440878ab2016c00f8249054e001c2ce85cd010e140c3f4809d00d643548d68ad503a102767e985cd0ab202240028249054e001c2ce860707b629fc0468f3f04de099479e87f115a9021e02d801f0a422fcc0df40058ab200a42ce8607054e191432c8a7f24f2016c1248005022e2dc47e983f5013a05fc0be851b0a96019c45e8ebb14660b6c1c78900800b021c07f85cd005205842ab800708b6030400240ff81fe044e14880a983be20b2043c00722961df47e98087229600a42ce8607054e191432c8a7f24f2016c27f8feb15aa0b6c054847302fe2402043c2a702c200a453f9279010d03fe2ab82988167083437d40a9837e2fcc13f409d8492492408b405b80b602262ab8180810f3da479c81b280b70c8c016c55701fe45ac314802d0b321904303854b010e0224062805b0a361a4c4798eeb0c060f941f8806b0151016e003916b005a15644cc854b0112021c31486410c0e044c04e82c7214602cc28c8f6700b60a3a04ec0870b32027406240b381662eda089c599018a01ac753809c8113001c31480870b32031403580890b9e3a9c33880a9098102262ac8629000e152c3c281130a42181c300816d005a2664320916b0d0202bc8c282651efe079c044413b98ce2042089c599010e001c01685591332180432086070a9618a48b58681018a02741268bb6818b45ac31480730d96424c0c540878c52001c2ac854b0f0a00b44cc916b026602bc3208607059e3dfc88585cf0b9a12f409c813d0d16414c5db852102ba03140cd80890066045404340ff800e00b422a40a98a9600b42cc80070ab2)))) (q (q (ReplayFast.packedGroup 6 0xba027c44f004900be0178897046e023a017c49d0552225c047804f03a60b7414c824900ba00bc094839b031a1aac213865f0d5e0214059408f893a3d7432e81f701d1022e154813a80971cd42cd8160808318f40f3403f8ee61b940bc803f011e17346ab403f82f220445c9910f1a9e0d646a98041007e022c287833d0676012c65c80ab18fe024c04d904d1f1e3c148208c2b17e64124196409b824e04940908d551a96339c04d8b14812720445c9910f1a9e0d646a980ab18fe0104356809719ce2c540498127024a35546a5809b84fa290c6a14093a09a3e3c8208c2b17e6043491a80d88097443c0bc8d4f0636048c214842d084a41346aa8ad91f1e13840538093012a026c0a9901118fe339c1c1804b081e337c084824f187d029e79984f521cd023e108821b0361022e887881103be05e44168b851a0e342431e83591a15017e31c863d00da17642a881a51a85010e0538b94805737dc6f8846519ed0036021844f1022023c061826b008603942278a2b0026006451a800d005618f42a68541030a350a006c22501ca12e425b80730116030c021808f089e2044225826b1456005c875805f022a010c22580e5089e030c047881104d628ac8758a35005618f42a68b4d03060032072c043089e112c16b80432262023c22788110c7a039459c400d825e0032061c043089e112c16b408f8316010e0f480c300860184183836b0461010e06190370c4219040218a4f01a2056c00780170a320cd2021c02b011e3ac42e790c9018640dc0218171020e137c7a0809101e6063a0b8c49d020d03ce75891af0a7603ca083c5a3011f15740839131059a030c81b85571566023a083c66f0b9a13aa079c751033201ca061c55d1cf200943108293206e45ac2a88a11243a2ac40cd40a79aba0d646af409f972e0d445cd405f8c4205c2021c9110057190402f809f004a39e4015804303de036a021c10722623ac409f805f013e155c29b80430056137c3108641038a157484d85371022072401b8ebf07e2030c07980a68393061c0e48157019907161ba90ce820f173401540a7960a0772015c02b00be071429b8107014e44c20e2c54d0ab64872015c05f013e00ac0cdc19b06f6204204fc09f0317138412240c3855608fa04fc44f018648742a6805f089e030c90e85c5013d030e225844f1022155c034c32d04d5017e034824b00d2188402f80251cf2097c5088a6280bf01a40218621089e112c02f849d09ba138c33a8a110ca6195c11286210c8242dc0e280c303a20812061c811155209aa02fc0c300de12dc02f84e881870894039885b153d01a60c581e30c4207f403480c309ce112c68b80430c82074668781d08187010c25c828c80d30f64034818b03b501a622580690316030c0fe41dd81820bec3e6418b831639e401281dd0ca6195c0ff81ef04be07e40f984b709d507e60ee86530cae126c0ff80690187010c3108641018607420f9c073165e46c20f7c621011a137c33a9131076e42dc149418b83ba126c26e8d170aa2010c31086410316083a0eec1dd089e204422586210aae0cb42a8878504d6138487f40b58022003c00980b504aa0fc405d41e785662edc0ea885f0d7e0d4411041dd89ce12dc25c84ed011a01cc012862103b9078e32981ee83b707a40218621206e13ac25b81fd0122231a047c08f09d9027604e91e4817f027405f41d1813a096a0e7c09d1ec9073604e87b081bf027406f411b813a046a0e5c09d1d49072604e8880838b027445741c3813a17ba0dfc09d109906ce04e87708353027430941a5813a1a020c6c09d121d062e04e868a831302742b44181813a49ea0bfc09d151905f604e8a6082e702747b8416f813a14d20b5c09d0a65058604e8fa882bb02748aa415b813a3d9a0abc09d066d052e04e8492828b02741414143813a2d3a09dc09d05b104b604e8b1a823f027488a4117813a072a07fc09d212103d604e88ca808f027402340ef813a41fa075c09d23f503a604e8e8a81c3027476c40dd813a294206dc09d03f1036604e893e819f027418640cb813a3a32063c09d1d0502f604e86588177027430140b58022004c28640af86b62042053c3c114ad02860ef8618813f14dc1a1409d8c0a02a2044c63d0cb9021e31e8d4c80fb10a46aa407b8d922f842828b2a801b03046a681fb18fd00160ef8005143a20dc0ef80b50019001641b8005004a10cc802807b2266228203dc13322121c143aa83df07f900360bc81a8800b20dc0ef8005001a28744c188a9028a163c38f876905c60abc33a84a300fa261a006d00502661574408831d04050016006800508720274006c07b000e021a002c07b000e01ec02186210c52189c00289e515f624cc7e389fa800b022403d8629000a0034152849d0bca231430586330f3e1bfc89640898c52153c497407b80f6022404ec60b03b618d2044c08701120274310862713ca18a449981950c16000c50088e709ee45bc2ac8703133e2a0a044c0870c42189c4f2807b0c52182c04e80030ab202241ef8195013e234447e833f09ee297c3bd852c813f0f7c0ca817322de1bb41c687030dfa1b9c384868903623acc27b8235055e22a40c68982813b000c05740899292000c27b88b500521bf48b74087810e18844ef4087810e188431389e51f8e0f7c4e140878c42069203dc621045d) (q (ReplayFast.packedGroup 6 0x8c0e5801d0559008e011801d005a18a40d681990c8219c44ee809100b61e04429405b803a00b485180b50c8206640d68629003a00b401186711efe428c04889dd055e016c8814091826612440c6809280b723bc46986f510c5014e011855d003a00b40b880a1035a054c0538d26800b008c00e802d090e00142ae80b300a605c2002c653003a00b48b58629035a19044088785000a060c2af863d00b63dfc33882cf015a0244236832d034a0a04135409183320242056c6530332125c048ce8f0189016e00e8629000a06b4016855f0f0a20440cc85cd08a6103413540058c5206b43c2801d005a00142e688110306016a002c4870ca6008c00e802d22d618a40cc8f7f214619c41578005092e210c7479162800b20443f280ad01220012056c0c118ba3d7c63e40918b1a1d344ac89bb0dea1f3a02dc0490c1d008e00e916b0c52164c2d986b91a1e05a4156813b08de05f200ec1ad0c82166c05f80c7156e011c00e80bd004643445ad859b017e16cc0638d0f008e190400e80bd0046036c0cc8ab721a2210c02d809121be02b42bf82770175036e2fe82e8815b02fc02380c71a1e02442cd8641003a02f402d81eb0046066455b90d11086176486f857f017609946a140918b36190400e80bd00b607ac05f80c7156e011c0118d0f0bb216cc04885811d8202ec13282771a8502462cd8641003a02f402d81eb017e011c0118199018e343c55b90d1108645ac00181ad0bfa17fc2bf8a0b0906003c54d8155034a42f440885d903320a2c0488999024e11440928d9703562f5a048c5d90081016e05f80470b36190400e80bd004606640638d0f156e4344421881122d6217404685d90b66000c0d68bf903fa29542c485fd0d2607140a688c308321f4c06d855e8047031c68785b30b363b9401181e50776295200ec0bf008e031c68784710cae45ac55b85b30006166c0d681990c82007453e8c1100b60244236802321a202345ad8811065a02b4349855f213606243e980db91120cb440880db0c7a0acc14f87e50faa13e418140db83ae002200ec0bf008e1ae48b580c71a1e2adc09f85b30b3606b40cc8e8f09821b2c1df8c8101b6054c0b0829d1a46007468e40db817e031c6878f77008e45ac2cd8ab7027e066474786cb168e13041df86b910ba000c2ae8811028609c407b8c5d02f2183a05fc0bf018f18a402340bf808e02fc0638003030902fe0638199064615744088003035a1e1464d80db108e02fc42840db99363172063c323035a0664059855d10221e1440580b31096215c05fc33f0876347431e8d2c816b1f9c0f088068127125c1f38447141502463148a7d22d6024a039c1331d3626f202dc24b0c5229f485b805b14c5014e0509102808f02a4310819900e6011c8218641035a155c04880bf016a1574408921d0b9a03d43208052812302fc04880a90c42037c0d687bf001239e402385570c82350c0c180c719b21014200925918c6036c21540c78a6e426c0bf80c704a9037e039821d015102fe0398047015218840cc81b081230a4c039c1ad015218842ae921d008e066404882750596130433885cd004a18f4408855712ae01ca034c18300d22042048c0250c7a18840d6855d243a20442ab806b150a46bc1da811d00e7060c034c04901c5014e07f8332808f02a42ae80a90c42081c054862114fa01a40398eb1008e3a9c599404782a206b4054863d00a601cc75880690c42011c05f921d102229f42ab81990c820f9c24b8483029609e47ae8891048208cc59c865501be2a4c715407380d202a402380bf0c4229f42ab81ad0c8216f40a883e7092e120c039814b0b9a173c0e5810d012101a60d680a9243a20442ab819920ee1df403440bf8c42190405f820882a3066422940cb818e0352029c0a90c4206b4320815100aa014c0e68a8680ab1574054405382a20664029859b00aa02a43108a7d0aae2044120832d24ea1fa40468b710196144c2298c6682a3014c0548621035a19040ae855d02ca0542029c047015218842ab81ad19b20f9c24b907702963ffc23f805307ad05960e68f8a82bb166c054914b0bb6090c28941518152155c1968811028709ac0cd4055808e02a43108557035a06042618fc507da0f9c18b801100aa3ac419a85cd0aba204407ac26b18cd015602380a90c4206040cc92631f8a07040a7851302a22c4c448859b07da082424086570932173c02a40478152188453e86410b2616cc6878ab7097a03d45fc858103e608a42378ec11122032c02340f58152188468784bd156e29f42fe814303e603d4448824b004a18f47da41438152188468784bd156e164c2ae81990c8246540a18ee502ba090406588908287050c599415d8152155c0c18621232a157455b81650b2606643208ee5048222440ae8d428363495c8be8d0e82cb06b40b24107833219040998add020d06b62a880a8824b204419681251a8a34e40d68b9483330034054418d87d606ca0c5c59b0ea504a6094829881db03b44114185993605c60ef89de8097077c025416183be1f6a0a9c1df13c9049e0ef89ac824b077c49a412183be3562084c1df1071041e0ef915281e7077c4e140e983be2382072c1df12c5030e0ef8e188167077c4f440a783be00b4510409b87ce208a049d0b700b601ca047caed104502162fc81c2805f3964411401f803e) (ReplayFast.packedGroup 6 0x2a200dc6f30166022a000c0a90aba02a42ab8001090e02640c94001803602a401a8409000200dc05486570ca600d424d85510336015c3f485d900ea43dc0c74001815200d42f9863f08120fa42fe8025093e126c023865302da0a4c0188011006600e40cd80570fd202fc2e68c7b00ea000c2a881a10b02414c15780430002254c04988f880871f543eb87dd05621f6201cc0a9081200da018c0a9006a102401880378aa20be2018c0a9093e00d42f9863f1ca205640128293008e126c0cd80e300ae1fa42e6905301762a2200dc407121a00c40c380a9006e18fc3128623217a101c018890d00360c1c24f86570ca6322c7278d430bb203f201bc0a9217a101c018890d00360c1c24f805d0cae194c31d80430aa245640c78c870bb200e201ac413082e3e44018803501be151c32b86530bb20bf201ac0a900aa105c7c880350c46066c1368346806b0154209864d033600d40b5816e806b105c20980311f2219342ff819e806302a42ae80a90ed6004c01a8417006215441a340358ed600d401d81e30bb202a42a880a900761dac01a81e3001e0cac01b863f0c9a047c01cc411093e00e47ce80650f9900e605480250c7e0a4c24f849b008e000c3258411063600e4132838500ca03343ee85fb0f9100e6054863f0822009424f849b0526000c3298657040a06d418d828f055e43bc03280cd02be1f7201bc0a90c4618ec77680fc806300e401b8031033617640f140e380ba066c3be807480bb02a43268331217a034c312805d04d218fa06fc5570151033644e88b7113d015e203877d0335003606f864f019a02a424d800d089615442ab84ef121a42f42f98601013639440968207006a040c485805720a5033605486550936112c20d80cd160a1c4c0cd87a5036e499c01b85f30bfa026c05f8551040e17342ec890b0b0207f47b4905281bf02a42ab80a90896126c87485f909dd03768718b1e81b7192c70740c7978637d40598dfe818b01b4762405798c2015a027c04f01631bcc056808b9c0233e42328dfa810f021c5dd80ad1bdd021e0b380a11779002e0058c9e80fb1e0c209407381222ef2032c95316a20244080405d819e1c4a02bc4e7141a01f2027c0c51c0901365bc8ccd014e3322025cbc71bf202cc701403d89f2209a005cb6301663282003c00b018e012c01e800b018e001c0848025025e060c7af8109065a13e4043404b809e0422005c0b1093a0aa408c801f0016019404580d9093a0aa405885e70232002c03282f700ba04e406d8057009a28dc7578073009604a202bc2a90162179c00f800b00ca0bdc02e80570006044c77d40db801602c424e82a90232179c00f81390006003c076805700d601f2045c139000e3b9c7e88a5b06963082032c49d0552046409c8ea70096093400f85e700ae003c039400b893a022c05882a90232007c2f384e9164e002c00780db01ba3c8c03240db893a13a405885e7003e2d94045800b05521be406c40c783e202a2062ce0f08ca33ea061c09b008e105205fc3b11e1902ee1da8a8e816b0d5440840b386a62042056c3571021029e1ac881081430d74408409f86be2042049c351102102461b08810811b0cfc408407d88ba1322039c45d01f1016e23f882280a712044114051890a208a025c4b11045011e24b8822808714844494041827a056a01ec14f015100b600888ce80530db40e7401d960e08b408d40059a9e01f465c40038052000c2ab81830aba20440d6803d026e0014024802c800b00a400e858b007a16cc023916b02d2000c2ae81ad026e188468785570306204400281990c8217640ce817d01b60e3c23c81a5022a350c3c18040807b00a400e80030aae2772014c0030aba001466c8557065a06b40cc8029243a114c0cd4029800a3364001864115ee0aac2ae8557033217342ec8241011a3ac40f1818b21362cd4028401d808e000c2ab8005035a06643208029003a26ec56e88ef007a1c0c3b288471616212200ec0290006155c0028641003a2bdc66c84870f0226f200ec0030aae012400185570086157402981ad1dda060c00e8811009600b2029c0030aba20440d6921d0286000c2ab8043003a012e2e68f7f055e33ac46d40438006155c0c1855d102206b40cc81790f02145c09984890636208c580921d0c7a065a016c60f0c7a038a014c0030332155c1f981330e1e3aa418082568007011c001802d02e206b40a9812102f603a2001c00519b203cc00280fb0096000c0b880470c5200a455b8d0f1eee0abc0da82a11f721c52014c00302e206b40a984f1020e030c01487ae803b0074072800506ca011a00ec01d008603c40234043800a007466c86410aba204402185c912b22bdc2438e9d0eae1c1c5ae401d8aba20443108557035a06643208183008e45ac7ac88d300a6024415782cf00b6164c2d98d0f02d204dc062809312ea095c37e87051f3e1d5415081b5062a069400e8f09063618f4747915f088201ca049c0471eb2014c0ba88b880b70abc469809311a6016a049c8bf037625f2048c0471eb2014c31085571efe2adc2cf8091117e06444be4091808e155c7ac88d300a6188455b805b9182349a029c1ad12bd010e072855712b9008e408818301c604ac0fa401d832e18f414f8043013e0acc293835f1ac90016023801d035a00b402980051eb2157a002c0050c82))) (q (ReplayFast.packedGroup 6 0x32c0028f9d035200f42c985b710ea001a007c65d003e005c011850f0342003c0c38013018603940168349010d004e00b81a1001e000422980211f3a0344834806f005e0d2406486f1009d003e00084530cba007c00b8095001e004c23383470bfe032401d802d1f3a0344020802f016201bc098402d8046143c00b80090186017405b80bb0085008e06f805510a2000422983f310aa211c04684a9004600b45e28e010d9201845ad8e091bee07b400f402d8002114c00b80950c96031451a809b008e0694065804480472c9405b80dc802f01540118017035a037c069906321360a0200bc023035a005c01180010cba007c58a90cd233e06b406f80870156025c0778009007a00b45be842b18c5010e017832c807b007c0439235022a016c5be804e80672034064402d809e014200bc3470692005c03780d6804f0d24035806f00f5008e0d68023004e01d403e803d032a196c0318260804f008c3f982170059008e0118043006602043fb8027109100ce01987f6808712a4016403d80fe01f406680e6805b00b4019c00310b2039c583909d212e018c019402d80061ff2013c1950572009c004402981923e2c2ed400582f20012013cb07213a425c0194023835a009c00080990332008c1a48f9b00862ee2011c001007a008c01487f50d8e009c04c80a51bca06540854029800200f401180c1004e32740cc80991f360d240144027800200f401180c1013206640138b6300ca0664000803d0046009c060809900533134650802d003e13842148ca6804f3c2c3fa82b9017d008e0cc8023004e018c0cc80290cba000404c8bb91bc602cc6f28a07012e0732013c00109c20664014910f00c6331c6f584291bc9008e00f8023035a0664014800101323bb40138bbd01d22ee2013c1990052000404c80ad00c63792011c0010132007c043865d012e07345158f4a800301540458001004e06b45ad80790bb20164866804d0142108401380230bb206b45ad8dc1177a06bc06f81d880b3009c0d68b5b01be0f4c1ec80930222139a013c1ad003e0154039402380aa06b40118073003e2d6c04980df0bb2166c2e6805900023a042f983d302220cb448680d51a85008e05780790046420c06f8055035a166c01381a723e21fb45f98092815f01e405781768127024c063408b80b2022c05a40af8116016203cc09500b101de004807900ee149c7d34001815e037c0d6805900e617cc04a801f0ba62d6c04991df00622434000876b030e350a057c1ad015e02d602a85d900e6007a057c059012a02868c290970a7d01ce05080b500c201cc6ff40a1814202bc0488bba814337d40508bc2816b02d40568bc28127024c5de809f1bdd024e04980a7177502a66b680a71ac5008e0d6909c800f001c011405f80be02a2074c007052d0396003826281c7001c3af40db8dba02a2066c7bf0151030e11380a8817f001c4014063800e018a05ec007098902ee00390ec816f001c7634099889e02a204bc6390151025631280a88117188c0544089800e2002040c007100901fe003880e80fb001c4044075800e1fba034c63d0151016631f80a8807b112c0544029800e0b4a012c001013601f4061401f8152157400f40218152001c12980150c4a0684145921923f9007e00f8e0d004a00846fe4025978206b400f8e0d013e3bb46f94021814e2f0200fc0a90aae00846f9801f0079008605482d7003f06b401480c90152001c0d680291bfa112c68f801f01f6023470e401f81522f0468f801f1946008422583f300b233ec04b80b70d6e06f45fd8003004901660d680291bfa347c02c801f07e610345e0806900fe328c0108b231f3a043466580bd01be02540918b1116fa02dc6e18e050d76235436a8239028d01a668f8ca31882041402c81151f3a332c04a8a30804b00e406d401f81522c8c00f8df3004a155c01e40258152009431c8b23080a00a42a68541022e4852014c0a90d92112c51a921d1796383a012cb230192007e78087bb015218e428c80ea803b0a4c003c0a9004a18f4054801d004a007c0038f2e803f02a400e801f018206b4012805500522d8c651802d00cb01848b28c9f0142328a02bcd4d06362e4c03280a122ca3542014c0a9004a155c2a88fd300ae060c2ec82f705ea193c6a1856702c600a4024806480a7006c02940659a9e35340598b9280bb192c01c8288803f02a402a801d004a017400f845280bb02a402a855705520074012818308a6012424e8f5d15ae020202bc0a9003a0b5a016cb63015a328200ec0a9004a18f402e8057003a3d04054801d004a017420682a70cba23fc0fb82f6803b0074054802500ba10342d482a70aae166c124802d031500760d680a900ba0094032865d0806155c0c185d905ea00746a140658152154402e8061004a11342ab806880bb02a4012863d1fa6019405480250c7a3f4c0f8805d011e000c3258557009200e46aa4065922202a202ec0a9004a11342a8805704da0d1c3d2863d019201740d180a9004a18f42ab85d91fa6060c6a1405d8152009431e844d0aa2015c136834701921e942ab85d91fa6060c09a81a11a8500ae1d880a28037006c01540578152127c154802500ae022447f40578152009431e85d50c19010e7768b5b1bc602846f34039895a1294427403798360322019cbb91a9606bc6de403185ae) (q (ReplayFast.packedGroup 5 0x20a406f8827000620bc000861502f2071c0444001800a14942cf800b001a003c02a80df0b26060c09b8049000202345cb40018306190c0038009013e02440538d5d015217640ea80011dae033c2c28083004a0cb2007c055001a002c004852501be01240c1808d026e3592006c59f0016015406f8597001200342c185fd104e22dc18d803509f1003602a80df0b2e14940138089036a0ad48f9825902be05e4423809d001a3d7a005c5a1105500061338000801301a40004007812a001600e80018006005c00080050132036c06f81ad0cba001c00480130016030416281570092015a003c005000202640d6865d06920d1c5958007028a003a004c017000a000404c81ad0cba02540088f9d0026002476b827b02de032427085d30b9a138c1e9805302e606fc78685830bfa016a004c0090026005c0028001013206b432e80df01b6350c105853703060d1c01481570b9a01dc3634013800a005c000809901b600c2004c011000a005c0008099035a037c06d85d90baa002405e80e300660342004c017000a17640088001013206b432e80df01b602540ab82430d8e002413d81a102de00da004c0050bb2007c2e78001013206b432e8009010e0d24595800e8013005c0048005000202640d680df01b6018457980b88023005c0028001013206b432e80df01b6001c00881570d8e004c2ec85cf0486032460d8af303420522009c001000a005c06d8099035a197400881570d8e001c0a080df002601dc6a185cd15e60322009c017000a036c0d68001013219740ab86c71e163b5c01880c90b9a012c79285a12009001e0028001013206b432e80070691004606f8017030600140008099035a036c024832d00ad003e00b809500de03940074005835a0012007c15b0509001e00b807101ca030a002c0550046005c00280070002114c20180950cba143c20680cb007d001e000800522ca114c011850f000e3e742a2802f00360ec400780d10f2a235a007c001000a459400385451f3a114c017801b00ce06e2003c0170cba001c06280b70185001e00b865d012a001c000800508a6008c287800f008e023c02d80cb01b2017c7b1400f800e005c00285d90cba02543f481a50072371a003c00f002e00142e9800122ca114c2fe83e907d6026c042864b0342087c0038870801f005c00285cd0ba600048b2865d08a6025400880150032094423380e11dae100c04d85730c96003c015801a801f043c00b40079f3a034400d806f0145001600b800108a6025432e8005001e005400c8251068e119c06484030349001600084530cba005c011850f012a01b403880c5069203243dd8403081a) (ReplayFast.packedGroup 0 0x35a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38362 : (runProg 6 (evenMask 217) (s38362,get4 s38362 0) p38362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4005 u12 12) u38 38) u76 76) u102 102)
  have u67 := (R (R (R (R Z4006 u12 12) u38 38) u76 76) u102 102)
  have u5 := (R (R (R (R Z4007 u12 12) u38 38) u76 76) u102 102)
  have u69 := (R (R (R (R Z4008 u12 12) u38 38) u76 76) u102 102)
  have u20 := (R (R (R (R (R Z4757 u12 12) u38 38) u76 76) u84 84) u102 102)
  have u29 := (R (R (R (R (R Z4815 u12 12) u38 38) u76 76) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z4850 u12 12) u38 38) u76 76) u102 102) u107 107)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s38362 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4827 u12 12) u38 38) u76 76) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,Z5784,Z1125,Z1125⟩,⟨Z2163,Z6897,Z2163,Z2163⟩,⟨(R u121 Z2963 121),(R Z7751 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5002 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1386,Z6168,Z1386,Z1386⟩,⟨Z2345,Z7088,Z2345,Z2345⟩,Z3321⟩,⟨⟨Z657,Z5312,Z657,Z657⟩,⟨(R u1 Z1672 1),Z6464,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z7382,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3566⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5646,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z6772 u68 68),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,⟨Z2766,(R Z7589 u28 28),Z2766,Z2766⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4849 u12 12) u38 38) u76 76) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z5858,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2198 43),(R Z6938 u80 80),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u121 Z3045 121),Z7781,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z421 65),Z5038,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6240,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2396 u102 102),(R Z7130 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3373⟩,⟨⟨(R u7 Z707 7),(R (R Z5457 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1735 u38 38),(R Z6548 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2602 116),(R (R Z7449 u28 28) u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3616⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5671,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1986 7),(R Z6809 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,Z7623,Z2836,Z2836⟩,Z3860⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4878 u12 12) u76 76),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1210,(R Z6004 u68 68),Z1210,Z1210⟩,⟨Z2253,(R Z6996 u28 28),Z2253,Z2253⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7831,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5242,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1578,(R (R Z6312 u28 28) u80 80),Z1578,Z1578⟩,⟨(R Z2449 u107 107),Z7241,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3424⟩,⟨⟨(R Z754 u80 80),Z5494,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1788 u3 3),Z6660,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2649 116),Z7508,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3668⟩,⟨⟨Z1050,(R (R Z5713 u38 38) u102 102),Z1050,Z1050⟩,⟨(R u71 Z2022 71),(R (R Z6843 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,(R Z7690 u28 28),Z2865,Z2865⟩,Z3884⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4929,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1363 u25 25) u28 28),Z6068,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2304,Z7059,Z2304,Z2304⟩,Z3231⟩,⟨⟨(R u29 Z609 29),(R (R Z5266 u38 38) u102 102),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6392,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z7300 u80 80),Z2485,Z2485⟩,Z3503⟩,⟨⟨(R u65 Z849 65),(R (R Z5604 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z6736 u68 68),Z1836,Z1836⟩,⟨Z2719,Z7543,Z2719,Z2719⟩,Z3737⟩,⟨⟨(R Z1098 u30 30),(R (R Z5742 u38 38) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6874 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2945 57),Z7729,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R (R Z4773 u12 12) u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4833 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,Z5821,Z1129,Z1129⟩,⟨Z2169,Z6918,Z2169,Z2169⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7756 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5007 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,Z6184,Z1390,Z1390⟩,⟨(R u62 Z2351 62),(R Z7097 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3327⟩,⟨⟨Z683,Z5435,Z683,Z683⟩,⟨(R u65 Z1692 65),Z6480,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),(R Z7404 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3572⟩,⟨⟨(R Z915 u90 90),(R (R Z5653 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,(R (R Z6782 u68 68) u80 80),Z1908,Z1908⟩,⟨Z2771,(R Z7593 u28 28),Z2771,Z2771⟩,Z3822⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4854 u12 12) u38 38) u76 76) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1169 71),(R Z5956 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),Z6946,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u121 Z3057 121),Z7791,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z428 65),Z5052,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1542 126),(R Z6256 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u43 Z2407 43),Z7138,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3380⟩,⟨⟨(R u7 Z716 7),(R (R Z5462 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,Z6572,Z1753,Z1753⟩,⟨(R Z2634 u52 52),(R Z7458 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3635⟩,⟨⟨(R u20 Z971 20),Z5691,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1993 7),(R Z6814 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u56 56),(R Z7633 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z4884 u12 12) u76 76),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u120 Z1223 120),(R Z6020 u68 68),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2279,Z7039,Z2279,Z2279⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z493,(R (R Z5247 u38 38) u102 102),Z493,Z493⟩,⟨Z1588,(R Z6332 u80 80),Z1588,Z1588⟩,⟨(R Z2453 u107 107),(R Z7250 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3441⟩,⟨⟨(R Z780 u12 12),Z5504,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6688,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2665,Z7518,Z2665,Z2665⟩,Z3691⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R (R Z5726 u38 38) u102 102),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z2052 u38 38),(R Z6848 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2877,(R Z7696 u28 28),Z2877,Z2877⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4954,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,Z6092,Z1370,Z1370⟩,⟨(R Z2316 u61 61),Z7063,(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z626,Z5288,Z626,Z626⟩,⟨Z1634,(R Z6410 u28 28),Z1634,Z1634⟩,⟨(R (R Z2504 u80 80) u128 128),Z7313,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3517⟩,⟨⟨(R u65 Z856 65),Z5615,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,(R Z6742 u68 68),Z1846,Z1846⟩,⟨Z2726,Z7553,Z2726,Z2726⟩,Z3759⟩,⟨⟨Z1106,(R (R Z5748 u38 38) u102 102),Z1106,Z1106⟩,⟨(R u121 Z2117 121),Z6885,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),(R Z7737 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4780 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4838 u12 12) u38 38) u76 76) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1139 7),Z5830,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,Z6924,Z2180,Z2180⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7763 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),Z5013,(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1427,Z6200,Z1427,Z1427⟩,⟨(R u62 Z2364 62),Z7106,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3339⟩,⟨⟨Z695,Z5442,Z695,Z695⟩,⟨(R u65 Z1700 65),Z6500,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R (R Z7413 u28 28) u80 80),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3589⟩,⟨⟨(R u20 Z922 20),(R (R Z5659 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1919 u69 69) u102 102),(R (R Z6789 u68 68) u80 80),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u62 Z2790 62),Z7602,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4861 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R (R Z5972 u68 68) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2213 43),Z6964,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7802,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z5210,Z440,Z440⟩,⟨(R u29 Z1554 29),Z6272,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2429,Z7181,Z2429,Z2429⟩,Z3386⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),Z6588,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2640 116),(R Z7479 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3645⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5701,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u71 Z2007 71),(R Z6831 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2852 120),(R Z7645 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3874⟩⟩,⟨⟨⟨Z290,(R (R Z4889 u12 12) u76 76),Z290,Z290⟩,⟨(R u121 Z1276 121),Z6036,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2289 u107 107),Z7046,(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5256,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R Z1600 u93 93),Z6352,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2461,Z7261,Z2461,Z2461⟩,Z3469⟩,⟨⟨Z811,Z5588,Z811,Z811⟩,⟨Z1820,(R Z6715 u68 68),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7526 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3708⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R (R Z5731 u38 38) u102 102),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u120 Z2062 120),(R Z6853 u68 68),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u120 Z2914 120),Z7701,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4965,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z6112 u80 80),Z1375,Z1375⟩,⟨Z2325,(R Z7069 u80 80),Z2325,Z2325⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5293,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6428,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),Z7346,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3524⟩,⟨⟨(R u26 Z873 26),Z5630,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1852 116),(R Z6748 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,Z7561,Z2735,Z2735⟩,Z3775⟩,⟨⟨Z1112,Z5766,Z1112,Z1112⟩,⟨(R Z2131 u107 107),Z6889,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2955 121),(R Z7742 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4801 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4843 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z5845,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,(R Z6932 u80 80),Z2187,Z2187⟩,⟨(R u57 Z3031 57),Z7772,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z396 1),Z5034,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6216,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2384 126),Z7124,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3353⟩,⟨⟨(R Z701 u80 80),Z5449,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1706,Z6524,Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R (R Z7444 u28 28) u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3610⟩,⟨⟨Z954,Z5665,Z954,Z954⟩,⟨(R Z1923 u69 69),(R Z6801 u68 68),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7613,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4866 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1187 20),(R Z5988 u68 68),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u43 Z2245 43),(R Z6992 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u116 Z3105 116),Z7823,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z473,(R (R Z5236 u38 38) u102 102),Z473,Z473⟩,⟨Z1560,(R Z6296 u80 80),Z1560,Z1560⟩,⟨Z2437,(R Z7205 u28 28),Z2437,Z2437⟩,Z3413⟩,⟨⟨(R u71 Z746 71),Z5488,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6636,Z1765,Z1765⟩,⟨(R u116 Z2645 116),Z7493,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3661⟩,⟨⟨Z1027,(R (R Z5709 u38 38) u102 102),Z1027,Z1027⟩,⟨(R u71 Z2016 71),(R (R Z6839 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2856 120),Z7682,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z4897 u12 12) u76 76),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z6052,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7055,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨Z599,(R (R Z5261 u38 38) u102 102),Z599,Z599⟩,⟨Z1604,Z6368,Z1604,Z1604⟩,⟨(R Z2475 u64 64),(R Z7294 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3473⟩,⟨⟨(R u65 Z840 65),(R (R Z5598 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R Z6731 u68 68),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7535,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3716⟩,⟨⟨Z1082,(R (R Z5736 u38 38) u102 102),Z1082,Z1082⟩,⟨(R u120 Z2076 120),(R Z6862 u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7714,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4994,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1379,Z6128,Z1379,Z1379⟩,⟨Z2336,(R Z7075 u80 80),Z2336,Z2336⟩,Z3317⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5305,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1659,Z6448,Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z7355 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3546⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5634,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u116 Z1861 116),(R (R Z6754 u28 28) u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2757,(R Z7578 u28 28),Z2757,Z2757⟩,Z3784⟩,⟨⟨Z1119,Z5773,Z1119,Z1119⟩,⟨Z2151,Z6893,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z7747 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4807 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4828 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1126,Z5785,Z1126,Z1126⟩,⟨Z2164,Z6898,Z2164,Z2164⟩,⟨(R u121 Z2964 121),(R Z7753 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5004 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1387,Z6172,Z1387,Z1387⟩,⟨Z2346,Z7091,Z2346,Z2346⟩,Z3322⟩,⟨⟨Z659,Z5431,Z659,Z659⟩,⟨(R u1 Z1677 1),Z6468,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),(R Z7398 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3568⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5648,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z6775 u68 68),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,⟨Z2767,(R Z7590 u28 28),Z2767,Z2767⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4851 u12 12) u38 38) u76 76) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z5864,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2200 43),(R Z6939 u80 80),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u121 Z3046 121),Z7783,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),Z5041,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6244,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2401,(R Z7132 u28 28),Z2401,Z2401⟩,Z3375⟩,⟨⟨(R u7 Z710 7),(R (R Z5458 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1740,(R Z6552 u28 28),Z1740,Z1740⟩,⟨Z2611,(R (R Z7452 u28 28) u80 80),Z2611,Z2611⟩,Z3619⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5680,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1987 7),(R Z6810 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2837,Z7624,Z2837,Z2837⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z4879 u12 12) u76 76),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u120 Z1212 120),(R Z6008 u68 68),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2254,(R Z6997 u28 28),Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7837,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5243,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1584,(R Z6316 u80 80),Z1584,Z1584⟩,⟨(R Z2450 u107 107),Z7245,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3425⟩,⟨⟨Z773,Z5495,Z773,Z773⟩,⟨(R (R Z1813 u67 67) u107 107),Z6664,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2651,(R Z7512 u28 28),Z2651,Z2651⟩,Z3670⟩,⟨⟨Z1053,(R (R Z5715 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u71 Z2023 71),(R (R Z6844 u28 28) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,(R Z7692 u28 28),Z2866,Z2866⟩,Z3886⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4931,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1365 u25 25) u28 28),Z6076,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨Z2306,Z7060,Z2306,Z2306⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u29 Z615 29),(R (R Z5267 u38 38) u102 102),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6400,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z7302 u80 80),Z2491,Z2491⟩,Z3505⟩,⟨⟨(R u65 Z851 65),(R (R Z5606 u38 38) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R (R Z6738 u28 28) u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2720,Z7547,Z2720,Z2720⟩,Z3754⟩,⟨⟨Z1103,(R (R Z5743 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6878 u68 68),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7733 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,(R (R Z4774 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4834 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),Z5822,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,Z6919,Z2171,Z2171⟩,⟨Z3018,(R Z7758 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5008 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z6188,Z1391,Z1391⟩,⟨(R u62 Z2354 62),Z7098,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3328⟩,⟨⟨Z684,Z5438,Z684,Z684⟩,⟨(R u65 Z1694 65),Z6484,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),(R Z7407 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3574⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5655 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1909,(R (R (R Z6783 u28 28) u68 68) u80 80),Z1909,Z1909⟩,⟨Z2772,(R Z7594 u28 28),Z2772,Z2772⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z4855 u12 12) u38 38) u76 76) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1171 71),(R Z5960 u68 68),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2208 43),(R Z6949 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u121 Z3059 121),Z7793,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5053,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1546 126),Z6260,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2408 43),Z7142,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R (R Z5463 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z6576,Z1758,Z1758⟩,⟨(R Z2635 u52 52),(R Z7469 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3641⟩,⟨⟨(R u20 Z973 20),Z5692,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u7 Z1995 7),(R (R Z6819 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2849 u56 56),Z7636,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z4885 u12 12) u76 76),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u120 Z1224 120),(R Z6028 u68 68),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,Z7042,Z2280,Z2280⟩,(R u126 Z3197 126)⟩,⟨⟨(R u43 Z506 43),Z5248,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨Z1589,(R Z6336 u80 80),Z1589,Z1589⟩,⟨Z2454,(R Z7252 u28 28),Z2454,Z2454⟩,Z3443⟩,⟨⟨Z782,Z5505,Z782,Z782⟩,⟨(R (R Z1817 u67 67) u107 107),Z6700,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7522 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3692⟩,⟨⟨(R Z1072 u69 69),(R (R Z5727 u38 38) u102 102),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6849 u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7697,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4955 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,Z6100,Z1372,Z1372⟩,⟨(R Z2318 u61 61),Z7064,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3254⟩,⟨⟨Z629,Z5290,Z629,Z629⟩,⟨Z1637,(R Z6412 u28 28),Z1637,Z1637⟩,⟨(R (R Z2505 u80 80) u128 128),Z7316,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3519⟩,⟨⟨Z859,Z5616,Z859,Z859⟩,⟨(R u116 Z1847 116),(R Z6743 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2729,Z7554,Z2729,Z2729⟩,Z3760⟩,⟨⟨Z1107,(R (R Z5749 u38 38) u102 102),Z1107,Z1107⟩,⟨(R u121 Z2119 121),(R Z6886 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),(R Z7738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4782 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4839 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1141 7),Z5831,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2183,Z6925,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R Z7765 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z5020,Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6204,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2367 62),Z7107,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3341⟩,⟨⟨Z696,(R (R Z5443 u38 38) u102 102),Z696,Z696⟩,⟨(R u65 Z1701 65),Z6508,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7416 u80 80),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3591⟩,⟨⟨(R u20 Z924 20),(R (R Z5661 u38 38) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1920 u69 69) u102 102),(R (R Z6796 u28 28) u68 68),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7605,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4862 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R Z5976 u68 68),Z1177,Z1177⟩,⟨Z2242,(R Z6972 u28 28),Z2242,Z2242⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7808,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z5211 u38 38) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u29 Z1555 29),Z6276,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2430,Z7184,Z2430,Z2430⟩,Z3388⟩,⟨⟨(R u7 Z725 7),Z5471,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,Z6592,Z1762,Z1762⟩,⟨(R u116 Z2642 116),(R Z7483 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3651⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5703,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u71 Z2010 71),(R Z6832 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2853 120),(R Z7648 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4890 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1277 121),Z6040,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7048,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5257,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R Z1601 u93 93),Z6356,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2463,Z7262,Z2463,Z2463⟩,Z3470⟩,⟨⟨(R u1 Z814 1),Z5591,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z6716 u68 68) u80 80),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7527 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3710⟩,⟨⟨Z1076,(R (R Z5732 u38 38) u102 102),Z1076,Z1076⟩,⟨(R u120 Z2064 120),(R Z6856 u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7702,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4980 u38 38) u102 102),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1376,Z6116,Z1376,Z1376⟩,⟨Z2326,(R (R Z7072 u28 28) u80 80),Z2326,Z2326⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z647 u69 69),Z5296,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6432,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),Z7349,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3525⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z5631,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1855,(R Z6750 u68 68),Z1855,Z1855⟩,⟨Z2738,Z7563,Z2738,Z2738⟩,Z3776⟩,⟨⟨Z1113,Z5767,Z1113,Z1113⟩,⟨Z2136,Z6890,Z2136,Z2136⟩,⟨(R u121 Z2956 121),(R Z7743 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R (R Z4802 u12 12) u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4844 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1148 7),Z5846,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2188,(R Z6933 u80 80),Z2188,Z2188⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7777,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u1 Z398 1),Z5035,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6224,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2386 126),Z7125,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3355⟩,⟨⟨(R Z702 u80 80),Z5452,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨(R u116 Z2590 116),(R (R Z7445 u28 28) u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3613⟩,⟨⟨Z956,Z5666,Z956,Z956⟩,⟨Z1977,(R Z6802 u68 68),Z1977,Z1977⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7614,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4867 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1193 20),(R (R Z5992 u28 28) u68 68),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2247 43),(R Z6993 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u116 Z3106 116),Z7826,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z484,Z5239,Z484,Z484⟩,⟨Z1562,(R Z6300 u80 80),Z1562,Z1562⟩,⟨Z2441,Z7212,Z2441,Z2441⟩,Z3415⟩,⟨⟨(R u71 Z748 71),Z5489,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 Z1767 43),Z6644,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u116 Z2646 116),Z7494,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3663⟩,⟨⟨(R u29 Z1032 29),(R (R Z5710 u38 38) u102 102),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u71 Z2018 71),(R (R Z6840 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2859 120),Z7684,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4899 u12 12) u76 76),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6056,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2294 u76 76),Z7056,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3211⟩,⟨⟨(R u29 Z602 29),(R (R Z5262 u38 38) u102 102),(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R Z1605 u93 93),Z6376,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2477 u64 64),(R (R Z7297 u28 28) u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3475⟩,⟨⟨(R u65 Z843 65),(R (R Z5601 u38 38) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,(R Z6732 u68 68),Z1829,Z1829⟩,⟨(R u116 Z2706 116),Z7536,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3722⟩,⟨⟨Z1088,(R (R Z5737 u38 38) u102 102),Z1088,Z1088⟩,⟨(R Z2078 u102 102),(R Z6864 u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7715,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4995,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1381,Z6136,Z1381,Z1381⟩,⟨Z2339,(R Z7077 u80 80),Z2339,Z2339⟩,Z3318⟩,⟨⟨Z652,Z5306,Z652,Z652⟩,⟨(R u1 Z1663 1),Z6452,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z7357 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3550⟩,⟨⟨(R u26 Z882 26),Z5636,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1866 u68 68),(R Z6760 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2758,Z7581,Z2758,Z2758⟩,Z3786⟩,⟨⟨Z1121,Z5777,Z1121,Z1121⟩,⟨(R Z2157 u58 58),Z6894,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2960 121),(R Z7748 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4809 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4831 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,Z5788,Z1127,Z1127⟩,⟨Z2166,Z6900,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5005 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R Z6176 u80 80),Z1388,Z1388⟩,⟨Z2347,Z7092,Z2347,Z2347⟩,Z3323⟩,⟨⟨Z663,(R (R Z5432 u38 38) u102 102),Z663,Z663⟩,⟨(R u1 Z1678 1),Z6472,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),(R Z7400 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩,⟨⟨(R Z913 u84 84),Z5649,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1895 u5 5) u38 38),(R (R Z6779 u68 68) u80 80),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,⟨Z2769,(R Z7591 u28 28),Z2769,Z2769⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z4852 u12 12) u38 38) u76 76) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z5868,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2204 43),(R Z6941 u80 80),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u121 Z3048 121),Z7787,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5049,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6248,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u43 Z2402 43),(R Z7133 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3376⟩,⟨⟨(R u7 Z713 7),(R (R Z5459 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z6560 u28 28),Z1746,Z1746⟩,⟨Z2613,(R Z7456 u80 80),Z2613,Z2613⟩,Z3620⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5685,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1990 7),(R Z6811 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,Z7627,Z2838,Z2838⟩,Z3862⟩⟩,⟨⟨⟨Z247,(R (R Z4882 u12 12) u76 76),Z247,Z247⟩,⟨(R u120 Z1217 120),(R Z6012 u68 68),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2256,Z7018,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7839,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z5245,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1585,(R Z6324 u80 80),Z1585,Z1585⟩,⟨Z2451,Z7247,Z2451,Z2451⟩,Z3427⟩,⟨⟨Z774,Z5501,Z774,Z774⟩,⟨(R Z1814 u67 67),Z6672,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2656,Z7514,Z2656,Z2656⟩,Z3689⟩,⟨⟨Z1056,(R (R Z5716 u38 38) u102 102),Z1056,Z1056⟩,⟨Z2024,(R (R Z6845 u28 28) u68 68),Z2024,Z2024⟩,⟨Z2868,(R Z7693 u28 28),Z2868,Z2868⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4935,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1368,Z6080,Z1368,Z1368⟩,⟨Z2310,Z7061,Z2310,Z2310⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u29 Z618 29),Z5270,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6404,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),(R Z7303 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3509⟩,⟨⟨(R u65 Z853 65),(R (R Z5607 u38 38) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),(R Z6739 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2722,Z7548,Z2722,Z2722⟩,Z3756⟩,⟨⟨Z1104,(R (R Z5745 u38 38) u102 102),Z1104,Z1104⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6880 u68 68),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u121 Z2949 121),(R Z7734 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4776 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4836 u12 12) u76 76),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1135 7),Z5824,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,(R Z6922 u28 28),Z2173,Z2173⟩,⟨(R u57 Z3019 57),(R Z7759 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5010 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1392,Z6192,Z1392,Z1392⟩,⟨(R u62 Z2358 62),Z7100,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3333⟩,⟨⟨Z686,Z5439,Z686,Z686⟩,⟨(R u65 Z1695 65),Z6492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,(R Z7408 u80 80),Z2556,Z2556⟩,Z3575⟩,⟨⟨Z917,(R (R Z5656 u38 38) u102 102),Z917,Z917⟩,⟨Z1911,(R (R Z6786 u68 68) u80 80),Z1911,Z1911⟩,⟨(R u62 Z2777 62),(R Z7596 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4857 u12 12) u38 38) u76 76) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1172 71),(R Z5964 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2209 43),Z6955,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R Z3069 u107 107),Z7798,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z431 65),Z5056,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6264,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u43 Z2413 43),Z7155,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3384⟩,⟨⟨(R u7 Z720 7),Z5466,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1759 u102 102),Z6580,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2637 u52 52),(R Z7470 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3642⟩,⟨⟨(R u20 Z976 20),Z5696,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1996 7),(R Z6825 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u56 56),Z7639,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨Z284,(R (R Z4887 u12 12) u76 76),Z284,Z284⟩,⟨(R u120 Z1228 120),Z6030,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2282,(R Z7043 u28 28),Z2282,Z2282⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5251,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1597,(R Z6340 u80 80),Z1597,Z1597⟩,⟨Z2456,(R Z7253 u28 28),Z2456,Z2456⟩,Z3445⟩,⟨⟨(R Z783 u12 12),Z5508,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1818,Z6708,Z1818,Z1818⟩,⟨(R u116 Z2694 116),(R Z7523 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3694⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R (R Z5728 u38 38) u102 102),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6851 u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7698,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R (R (R (R Z4740 u12 12) u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4960,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1373,Z6104,Z1373,Z1373⟩,⟨Z2322,Z7065,Z2322,Z2322⟩,Z3255⟩,⟨⟨Z632,Z5291,Z632,Z632⟩,⟨Z1643,Z6416,Z1643,Z1643⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7322 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3521⟩,⟨⟨Z864,Z5627,Z864,Z864⟩,⟨Z1849,(R Z6744 u68 68),Z1849,Z1849⟩,⟨Z2731,Z7557,Z2731,Z2731⟩,Z3762⟩,⟨⟨Z1108,(R (R Z5752 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6887,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),(R Z7740 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4783 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4841 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),Z5833,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,Z6927,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7769,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z389 1),Z5029,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6208,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),Z7119,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3351⟩,⟨⟨(R Z699 u80 80),Z5444,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1703 65),Z6512,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7418 u80 80),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3593⟩,⟨⟨(R u20 Z926 20),(R (R Z5662 u38 38) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z6798 u68 68),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,⟨(R u126 Z2803 126),Z7607,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4863 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5980 u68 68),Z1182,Z1182⟩,⟨(R u43 Z2243 43),Z6978,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7814,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u26 Z459 26),Z5220,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u29 Z1557 29),Z6284,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2431,Z7202,Z2431,Z2431⟩,Z3390⟩,⟨⟨(R u71 Z742 71),Z5472,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),Z6600,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2643 116),Z7490,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3653⟩,⟨⟨Z1023,Z5704,Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z6834 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2854 120),Z7656,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4893 u12 12) u76 76),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z6044 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7050,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5258 u38 38) u102 102),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R Z1602 u93 93),Z6360,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2469,Z7277,Z2469,Z2469⟩,Z3471⟩,⟨⟨(R u1 Z817 1),Z5596,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z6721 u28 28) u68 68),Z1823,Z1823⟩,⟨(R u116 Z2700 116),(R Z7528 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3713⟩,⟨⟨Z1077,(R (R Z5733 u38 38) u102 102),Z1077,Z1077⟩,⟨(R u120 Z2073 120),(R Z6858 u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7705,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z4990,Z334,Z334⟩,⟨Z1377,Z6120,Z1377,Z1377⟩,⟨Z2332,(R Z7073 u80 80),Z2332,Z2332⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5297,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6436,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2516 57),(R Z7353 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3530⟩,⟨⟨(R u20 Z877 20),Z5632,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u116 Z1856 116),(R Z6751 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2740 u61 61),(R Z7568 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3778⟩,⟨⟨Z1114,Z5770,Z1114,Z1114⟩,⟨Z2143,(R Z6891 u28 28),Z2143,Z2143⟩,⟨(R u121 Z2957 121),(R Z7744 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4803 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4847 u12 12) u76 76),Z35,Z35⟩,⟨(R u7 Z1149 7),Z5848,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2194 43),(R (R Z6936 u28 28) u80 80),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 Z3033 57),Z7778,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),Z5036,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6232,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z7128 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3359⟩,⟨⟨(R Z704 u80 80),Z5453,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1726,(R Z6536 u28 28),Z1726,Z1726⟩,⟨(R u116 Z2598 116),(R (R Z7446 u28 28) u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3614⟩,⟨⟨Z958,Z5668,Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z6803 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z7615,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4876 u12 12) u76 76),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z1194 20),(R Z5996 u68 68),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u43 Z2248 43),(R Z6994 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u116 Z3117 116),Z7827,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5240,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u29 Z1566 29),(R Z6304 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2443,Z7216,Z2443,Z2443⟩,Z3417⟩,⟨⟨(R u71 Z749 71),Z5492,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 Z1770 43),Z6652,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u116 Z2647 116),Z7497,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3665⟩,⟨⟨(R u29 Z1038 29),(R (R Z5711 u38 38) u102 102),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u71 Z2019 71),(R (R Z6841 u28 28) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2860 120),(R Z7688 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4900 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1341,Z6060,Z1341,Z1341⟩,⟨Z2295,Z7057,Z2295,Z2295⟩,Z3229⟩,⟨⟨(R u29 Z605 29),(R (R Z5263 u38 38) u102 102),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1606,Z6380,Z1606,Z1606⟩,⟨Z2481,(R Z7298 u80 80),Z2481,Z2481⟩,Z3500⟩,⟨⟨(R u65 Z845 65),(R (R Z5602 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R (R Z6733 u68 68) u80 80),Z1831,Z1831⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7539,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3733⟩,⟨⟨Z1092,(R (R Z5739 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2083,(R Z6865 u68 68),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7717,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5000,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1384,Z6148,Z1384,Z1384⟩,⟨Z2342,(R Z7078 u80 80),Z2342,Z2342⟩,Z3319⟩,⟨⟨Z653,Z5308,Z653,Z653⟩,⟨(R u1 Z1666 1),(R Z6456 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z7358 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩,⟨⟨Z897,Z5639,Z897,Z897⟩,⟨Z1871,(R (R Z6764 u68 68) u80 80),Z1871,Z1871⟩,⟨Z2761,Z7584,Z2761,Z2761⟩,Z3787⟩,⟨⟨Z1123,Z5781,Z1123,Z1123⟩,⟨(R Z2159 u58 58),Z6895,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2961 121),(R Z7749 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4812 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4832 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1128,Z5819,Z1128,Z1128⟩,⟨Z2167,(R Z6907 u28 28),Z2167,Z2167⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5006 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,Z6180,Z1389,Z1389⟩,⟨Z2348,Z7096,Z2348,Z2348⟩,Z3326⟩,⟨⟨Z667,Z5433,Z667,Z667⟩,⟨(R u65 Z1689 65),Z6476,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5652,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1897 u5 5),(R (R Z6780 u68 68) u80 80),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2770,(R Z7592 u28 28),Z2770,Z2770⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4853 u12 12) u38 38) u76 76) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1167 71),Z5871,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2206 43),(R Z6942 u80 80),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u121 Z3055 121),Z7788,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5050,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),Z6252,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,(R Z7134 u28 28),Z2404,Z2404⟩,Z3378⟩,⟨⟨(R u7 Z714 7),(R (R Z5460 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R Z6568 u28 28),Z1752,Z1752⟩,⟨Z2632,(R Z7457 u80 80),Z2632,Z2632⟩,Z3633⟩,⟨⟨(R Z969 u67 67),Z5686,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1992 7),(R Z6813 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,Z7629,Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4883 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1222,(R Z6016 u68 68),Z1222,Z1222⟩,⟨Z2259,Z7037,Z2259,Z2259⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5246,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1586,(R Z6328 u80 80),Z1586,Z1586⟩,⟨(R Z2452 u107 107),(R Z7248 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3430⟩,⟨⟨(R Z779 u12 12),Z5502,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6680,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2658,Z7515,Z2658,Z2658⟩,Z3690⟩,⟨⟨Z1062,(R (R Z5725 u38 38) u102 102),Z1062,Z1062⟩,⟨Z2030,(R (R Z6847 u28 28) u68 68),Z2030,Z2030⟩,⟨Z2869,(R Z7694 u28 28),Z2869,Z2869⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4953,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,Z6084,Z1369,Z1369⟩,⟨Z2313,Z7062,Z2313,Z2313⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),Z5275,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1633,Z6408,Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7310 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3512⟩,⟨⟨(R u65 Z854 65),Z5610,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R Z6741 u68 68),Z1845,Z1845⟩,⟨Z2723,Z7549,Z2723,Z2723⟩,Z3758⟩,⟨⟨Z1105,(R (R Z5746 u38 38) u102 102),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6884,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2950 121),(R Z7736 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4778 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4837 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1137 7),Z5828,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z6923,Z2177,Z2177⟩,⟨(R u57 Z3020 57),(R Z7760 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5011 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1393,(R Z6196 u28 28),Z1393,Z1393⟩,⟨(R u62 Z2360 62),Z7104,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩,⟨⟨Z687,Z5441,Z687,Z687⟩,⟨(R u65 Z1698 65),(R Z6496 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7412 u80 80),Z2560,Z2560⟩,Z3579⟩,⟨⟨(R u20 Z921 20),(R (R Z5658 u38 38) u102 102),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1914,(R (R Z6788 u68 68) u80 80),Z1914,Z1914⟩,⟨(R u62 Z2781 62),Z7601,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4858 u12 12) u38 38) u76 76) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5968 u68 68),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2210 43),(R Z6961 u28 28),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3071,Z7799,Z3071,Z3071⟩⟩,⟨⟨Z436,Z5209,Z436,Z436⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨Z2425,(R Z7178 u28 28),Z2425,Z2425⟩,Z3385⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),Z6584,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2638 u52 52),(R Z7473 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3644⟩,⟨⟨(R u20 Z982 20),Z5700,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1997 7),(R (R Z6829 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2851,(R Z7643 u28 28),Z2851,Z2851⟩,Z3873⟩⟩,⟨⟨⟨Z287,(R (R Z4888 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1229 u84 84),Z6032,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2285,Z7044,Z2285,Z2285⟩,(R u126 Z3199 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5253,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1598,(R Z6348 u80 80),Z1598,Z1598⟩,⟨Z2459,Z7258,Z2459,Z2459⟩,Z3446⟩,⟨⟨(R Z784 u12 12),(R (R Z5587 u38 38) u102 102),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1819,(R Z6713 u68 68),Z1819,Z1819⟩,⟨(R u116 Z2695 116),(R Z7524 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3696⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R (R Z5730 u38 38) u102 102),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R Z2055 u56 56),(R Z6852 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7700,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4964,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1374,Z6108,Z1374,Z1374⟩,⟨Z2323,(R Z7068 u80 80),Z2323,Z2323⟩,Z3257⟩,⟨⟨Z638,Z5292,Z638,Z638⟩,⟨(R Z1654 u128 128),Z6424,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,(R Z7343 u28 28),Z2507,Z2507⟩,Z3522⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z5628,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u116 Z1850 116),(R Z6745 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2732,Z7558,Z2732,Z2732⟩,Z3763⟩,⟨⟨Z1110,Z5764,Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6888,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2954 121),(R Z7741 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4800 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4842 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),Z5834,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,Z6928,Z2186,Z2186⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7771,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z5032,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6212,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2380 126),Z7121,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3352⟩,⟨⟨(R Z700 u80 80),Z5447,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),Z6516,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z7424 u28 28) u80 80),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3596⟩,⟨⟨(R Z943 u3 3),Z5664,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z6799 u68 68),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R u126 Z2807 126),Z7608,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4864 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1183 20),(R Z5984 u68 68),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u43 Z2244 43),Z6988,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7822,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),Z5221,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1558,Z6292,Z1558,Z1558⟩,⟨Z2435,Z7204,Z2435,Z2435⟩,Z3412⟩,⟨⟨(R u71 Z745 71),Z5487,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u102 102),Z6632,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2644 116),(R Z7491 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3658⟩,⟨⟨(R u29 Z1025 29),Z5707,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u71 Z2013 71),(R Z6835 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2855 120),Z7672,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4894 u12 12) u76 76),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6048,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7054,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5260 u38 38) u102 102),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1603 u93 93),(R Z6364 u28 28),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2472,(R Z7293 u80 80),Z2472,Z2472⟩,Z3472⟩,⟨⟨(R u1 Z823 1),Z5597,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6727 u68 68),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7530 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3715⟩,⟨⟨Z1079,(R (R Z5734 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u120 Z2075 120),(R Z6859 u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2920 120),Z7708,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4991 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1378,Z6124,Z1378,Z1378⟩,⟨Z2334,(R Z7074 u80 80),Z2334,Z2334⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5301,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6440,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),(R Z7354 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3531⟩,⟨⟨(R u26 (R u20 Z878 20) 26),Z5633,(R u26 (R u20 Z878 20) 26),(R u26 (R u20 Z878 20) 26)⟩,⟨(R u116 Z1858 116),(R Z6753 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2741 u61 61),Z7574,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3780⟩,⟨⟨Z1118,Z5772,Z1118,Z1118⟩,⟨Z2147,Z6892,Z2147,Z2147⟩,⟨(R u121 Z2958 121),(R Z7745 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4806 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4848 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z5852,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2196 43),(R Z6937 u80 80),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7779,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u29 Z1461 29),(R Z6236 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2393 126),(R Z7129 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3372⟩,⟨⟨Z705,(R (R Z5454 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1734 u38 38),(R Z6544 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2599 116),(R (R Z7448 u28 28) u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3615⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5670,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1984 7),(R (R Z6808 u28 28) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7617,Z2825,Z2825⟩,Z3859⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4877 u12 12) u76 76),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1206 u56 56),(R Z6000 u68 68),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u43 Z2250 43),(R Z6995 u28 28),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3120 u128 128),Z7829,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),Z5241,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u29 Z1568 29),(R Z6308 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2448 u107 107),(R Z7217 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3422⟩,⟨⟨(R u71 Z751 71),Z5493,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u43 Z1773 43),Z6656,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u116 Z2648 116),(R Z7502 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3666⟩,⟨⟨(R Z1046 u5 5),(R (R Z5712 u38 38) u102 102),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u71 Z2021 71),(R (R Z6842 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,(R Z7689 u28 28),Z2862,Z2862⟩,Z3883⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4926 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R Z6064 u28 28),Z1358,Z1358⟩,⟨Z2297,(R Z7058 u28 28),Z2297,Z2297⟩,Z3230⟩,⟨⟨Z606,(R (R Z5264 u38 38) u102 102),Z606,Z606⟩,⟨Z1614,Z6384,Z1614,Z1614⟩,⟨Z2482,(R Z7299 u80 80),Z2482,Z2482⟩,Z3501⟩,⟨⟨(R u65 Z847 65),(R (R Z5603 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z6734 u68 68),Z1833,Z1833⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7542,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3735⟩,⟨⟨Z1095,(R (R Z5741 u38 38) u102 102),Z1095,Z1095⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6868 u68 68),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u57 Z2940 57),Z7727,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4772 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5001,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1385,Z6160,Z1385,Z1385⟩,⟨Z2344,(R Z7085 u28 28),Z2344,Z2344⟩,Z3320⟩,⟨⟨Z654,Z5309,Z654,Z654⟩,⟨(R u1 Z1668 1),Z6460,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2538 121),Z7366,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩,⟨⟨Z909,Z5645,Z909,Z909⟩,⟨Z1885,(R (R Z6769 u28 28) u68 68),Z1885,Z1885⟩,⟨Z2764,(R Z7588 u28 28),Z2764,Z2764⟩,Z3789⟩,⟨⟨Z1124,Z5782,Z1124,Z1124⟩,⟨(R Z2161 u58 58),Z6896,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2962 121),(R Z7750 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4826 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38362 ok38362)
