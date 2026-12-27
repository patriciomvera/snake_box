import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s24774 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1917034) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 1130507971886301232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 745555) (lf 1007725)) (node (node (lf 9731940489) (lf 119860995244116) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 7969741112153366380552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510321755) (lf 3309887)) (node (node (lf 120407060603027) (lf 1103472078054785036) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691389105) (lf 828759099599880230) (lf 106115691389105) (lf 106115691389105)) (lf 131407277777095) (lf 3449251)) (node (node (lf 15235080355) (lf 1130511268944838682) (lf 15235080355) (lf 15235080355)) (lf 57729259970569) (lf 1076488969238724782) (lf 8486367059599694495788))) (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 134705074077790) (lf 1433647) (lf 1433647)) (lf 1098997070630109380) (lf 3211529)) (node (node (lf 14161240211) (lf 136354072559706) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 7969876220142187741192) (lf 136352328261814) (lf 136352328261814)) (lf 123160269275294) (lf 3342663)) (node (node (lf 86322065875085) (lf 1103512759985618956) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 891813892698193962) (lf 14161600707) (lf 14161600707)) (lf 1908841) (lf 94568469331996)) (node (node (lf 6912663591) (lf 1103486373316771876) (lf 6912663591) (lf 6912663591)) (lf 1044953874296258696) (lf 2007219) (lf 123157516910646))) (node (node (node (lf 1188989885118226436) (lf 8634112156672061128762) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819226795) (lf 1130525565414785092) (lf 12819226795) (lf 12819226795)) (lf 8120901717) (lf 3227925)) (node (node (lf 12282159251) (lf 1130484879457419272) (lf 12282159251) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 828747003898052630) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15504007363) (lf 3359067)) (node (node (lf 10671579287) (lf 1130514567077117972) (lf 10671579287) (lf 10671579287)) (node (lf 14295834821) (lf 972885284000301124) (lf 14295834821) (lf 14295834821)) (lf 15638241481) (lf 8043645193033766928412)) (node (node (lf 7046733833) (lf 1130500274633703462) (lf 7046733833) (lf 7046733833)) (lf 13624713357) (lf 2040053) (lf 123158187999296))) (node (node (node (lf 647199) (lf 128655746220096) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 1103509466953613406) (lf 1466419) (lf 1466419)) (lf 16711950553) (lf 3457321)) (node (node (lf 1515657) (lf 1103489669972656136) (lf 1515657) (lf 1515657)) (node (lf 106115691405487) (lf 828753601907441700) (lf 106115691405487) (lf 106115691405487)) (lf 128108474179749) (lf 3359079)) (node (node (lf 15100780689) (lf 1130511268676403222) (lf 15100780689) (lf 15100780689)) (lf 113263121064130) (lf 1126030764498763946) (lf 100067101294636)) (node (node (lf 102815948431523) (lf 1103478677137915946) (lf 102815948431523) (lf 102815948431523)) (lf 7449862223) (lf 1693419988264583272) (lf 136353669906516)))) (node (node (node (node (lf 548899) (lf 8486340043499488362550) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 1103503966308384816) (lf 103915460059301) (lf 103915460059301)) (lf 14698569923) (lf 2007229)) (node (node (lf 11879456905) (lf 8634103163766457532500) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 7969786148149640167432) (lf 105015642742935) (lf 105015642742935)) (lf 6510321693) (lf 3440961)) (node (node (lf 120409073868947) (lf 1130496974353940492) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559217) (lf 882806693175001126) (lf 12953559217) (lf 12953559217)) (lf 128108608413863) (lf 3187075)) (node (node (lf 1351717) (lf 1130522264061280282) (lf 1351717) (lf 1351717)) (lf 119310502125765) (lf 1949872) (lf 116559775957036))) (node (node (node (lf 4630683653) (lf 7379562422871689527354) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 134706147819630) (lf 7449485359) (lf 7449485359)) (lf 1098997070629994644) (lf 3178765)) (node (node (lf 10182981046450943836164) (lf 136354475212896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 8560262102494514708488) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1585320401457348696) (lf 3293515)) (node (node (lf 846763051944411276) (lf 1103466581033435156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1613893) (lf 891813893100847152) (lf 1613893) (lf 1613893)) (lf 8121032807) (lf 109961632350236)) (node (node (lf 100067236438178) (lf 1130512369127571492) (lf 100067236438178) (lf 100067236438178)) (lf 1486237360290619458) (lf 2023603) (lf 1490998))) (node (node (node (lf 9887652997286160605188) (lf 8265042170506912530496) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040583343) (lf 1130514570432561222) (lf 16040583343) (lf 16040583343)) (lf 53332287332425) (lf 3227927)) (node (node (lf 10134659209) (lf 1130488177992351752) (lf 10134659209) (lf 10134659209)) (node (lf 12685107357) (lf 6494001593950499291158) (lf 12685107357) (lf 12685107357)) (lf 8634112179769926238370) (lf 3277151)) (node (node (lf 14966579351) (lf 1130488178931875862) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 1044943977549987910) (lf 117111478853765) (lf 117111478853765)) (lf 1925227) (lf 8412670146501176623132)) (node (node (lf 1333122667527847944) (lf 1130507971215212582) (lf 1333122667527847944) (lf 1333122667527847944)) (lf 13557596300) (lf 8121147495) (lf 116561655005256))) (node (node (node (lf 1695889) (lf 116561655005256) (lf 1695889) (lf 1695889)) (node (lf 12282388643) (lf 828739306377019400) (lf 12282388643) (lf 12282388643)) (lf 52233044189211) (lf 3244331)) (node (node (lf 972878684649324680) (lf 1103500665089097736) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7084410014100092207262) (lf 828759099465662500) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1099005867796758692) (lf 3441003)) (node (node (lf 15101075601) (lf 1103500666028621846) (lf 15101075601) (lf 15101075601)) (lf 126457663250626) (lf 7315742821) (lf 119858310889516)) (node (node (lf 129205167055019) (lf 1130507971483648042) (lf 129205167055019) (lf 129205167055019)) (lf 14966972615) (lf 136904835801273) (lf 126458467762266)))) (node (node (node (node (lf 1597573) (lf 105565330604086) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 134702926594110) (lf 97318390243469) (lf 97318390243469)) (lf 46734814781461) (lf 3252619)) (node (node (lf 1812111379) (lf 128657088397396) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925142) (lf 909828288926007304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510338079) (lf 3195205)) (node (node (lf 981886983818403986) (lf 1103489670241091596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4765294659) (lf 999900283486847014) (lf 4765294659) (lf 4765294659)) (lf 135805726941351) (lf 3416479)) (node (node (lf 125905692565667) (lf 1103473179177041956) (lf 125905692565667) (lf 125905692565667)) (lf 128106595147913) (lf 974947) (lf 123156845821996))) (node (node (node (lf 13221568645) (lf 105565599039546) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 1130514569895690302) (lf 4228243495) (lf 4228243495)) (lf 6376022039) (lf 3162383)) (node (node (lf 117108525670547) (lf 128658162139236) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 891813890684928012) (lf 103916399648939) (lf 103916399648939)) (lf 6913040483) (lf 3293521)) (node (node (lf 6375596059) (lf 1103475377126588436) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 1071957878195994672) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7047258185) (lf 125354795368476)) (node (node (lf 1035927981531652258) (lf 1103503965503078436) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 13893198019) (lf 1859795) (lf 119859250413626))) (node (node (node (lf 10537279629) (lf 116561118134336) (lf 10537279629) (lf 10537279629)) (node (lf 11215908654132681342992) (lf 1130531063107223622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12691900407449987481672) (lf 3195163)) (node (node (lf 14563860617) (lf 1130494775062216712) (lf 14563860617) (lf 14563860617)) (node (lf 864795044787617948) (lf 972878684648833046) (lf 864795044787617948) (lf 864795044787617948)) (lf 57731139018789) (lf 3490145)) (node (node (lf 15100797085) (lf 1130494776001740822) (lf 15100797085) (lf 15100797085)) (node (lf 15369543813) (lf 1044957171689521246) (lf 15369543813) (lf 15369543813)) (lf 61030076801067) (lf 9150566931048665137180)) (node (node (lf 58827831894059) (lf 1130514568285077542) (lf 58827831894059) (lf 58827831894059)) (lf 647239) (lf 7986798647) (lf 126457259802696))) (node (node (node (lf 113261375897744) (lf 123158724870216) (lf 113261375897744) (lf 113261375897744)) (node (lf 837769598262853778) (lf 6493929528659879837704) (lf 837769598262853778) (lf 837769598262853778)) (lf 104576584825608357357961242) (lf 3309873)) (node (node (lf 50031738740763) (lf 1103509461182251016) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144030826654) (lf 891813892295540772) (lf 864796144030826654) (lf 864796144030826654)) (lf 57731273252903) (lf 3309935)) (node (node (lf 2885984291) (lf 1130534358420930582) (lf 2885984291) (lf 2885984291)) (lf 40136939708425) (lf 1648378493627121710) (lf 136350985551916)) (node (node (lf 1053944579064430763) (lf 1103500667370799146) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 184724396556360) (lf 1121530463204868280) (lf 126458870415456)))) (node (node (node (node (lf 106663500726404) (lf 119858981978166) (lf 106663500726404) (lf 106663500726404)) (node (lf 792728653582860428) (lf 138001998348358) (lf 792728653582860428) (lf 792728653582860428)) (lf 102762974726248130400632852) (lf 3350935)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (node (lf 12953526455) (lf 7305766411889671651336) (lf 12953526455) (lf 12953526455)) (lf 123160269373646) (lf 3162439)) (node (node (lf 1279072873654468628) (lf 1103500665357533196) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13624713411) (lf 7305793449980110340134) (lf 13624713411) (lf 13624713411)) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 1026915284114751620) (lf 1103478676735262756) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 128107668906121) (lf 2023669) (lf 136350985551916))) (node (node (node (lf 11074183301) (lf 8634058113476532584506) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 1130534361105285182) (lf 11879702695) (lf 11879702695)) (lf 12618104419557378146326) (lf 3293455)) (node (node (lf 954848892909928580) (lf 138000118751274) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 828759098391920660) (lf 102816351084699) (lf 102816351084699)) (lf 15772459235) (lf 3490133)) (node (node (lf 1302683) (lf 138001058529300) (lf 1302683) (lf 1302683)) (node (lf 125907571876035) (lf 999903583229689918) (lf 125907571876035) (lf 125907571876035)) (lf 128108608659657) (lf 7379517370382741323804)) (node (node (lf 3288653833) (lf 1103512761596231716) (lf 3288653833) (lf 3288653833)) (lf 15772246211) (lf 2007157) (lf 1523770))) (node (node (node (lf 11610988677) (lf 123158187999296) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 1130531063375659082) (lf 12953460909) (lf 12953460909)) (lf 136903762026697) (lf 3391773)) (node (node (lf 1777813) (lf 1130500272620437512) (lf 1777813) (lf 1777813)) (node (lf 96111964126363120197550110) (lf 828753601236353050) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 107598678058756990325784612) (lf 3424613)) (node (node (lf 1286289) (lf 134702523662358) (lf 1286289) (lf 1286289)) (node (lf 6912811079) (lf 7969885260326791331908) (lf 6912811079) (lf 6912811079)) (lf 109412288176133265261609002) (lf 123155772080156)) (node (node (lf 10994736881380318601250) (lf 1130525563401519142) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 6375989323) (lf 16577781943) (lf 123159530176596))) (node (node (node (lf 139277) (lf 9150620998433449492552) (lf 139277) (lf 139277)) (node (lf 30239992635415) (lf 7305649318299359805448) (lf 30239992635415) (lf 30239992635415)) (lf 1126021967331868874) (lf 3359035)) (node (node (lf 10404369013426366930962) (lf 1103464381473275916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 21475369022) (lf 8191210142822503530532) (lf 21475369022) (lf 21475369022)) (lf 131407277777123) (lf 3252619)) (node (node (lf 12013838499) (lf 1130500273828397082) (lf 12013838499) (lf 12013838499)) (lf 48933166964745) (lf 16040943823) (lf 100067101294636)) (node (node (lf 26941055131685) (lf 1130534359763107882) (lf 26941055131685) (lf 26941055131685)) (lf 1513262256589701136) (lf 1007675) (lf 136354743648356))))) (node (node (node (node (node (lf 548869) (lf 2031736) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 1103490772168654896) (lf 97318390292645) (lf 97318390292645)) (lf 14698586323) (lf 893021)) (node (node (lf 1187981) (lf 8412724220483030745172) (lf 1187981) (lf 1187981)) (node (lf 105015777091751) (lf 828755799051681800) (lf 105015777091751) (lf 105015777091751)) (lf 6241869909) (lf 3350935)) (node (node (lf 120409073885339) (lf 1130493675819008012) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575609) (lf 7305703377987562766374) (lf 12953575609) (lf 12953575609)) (lf 131407277777063) (lf 3473785)) (node (node (lf 12013887651) (lf 1130512368456482842) (lf 12013887651) (lf 12013887651)) (lf 7047159881) (lf 16040927409) (lf 105564659515436))) (node (node (node (lf 1409392645) (lf 126456051843126) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 138003608961118) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109332) (lf 3227913)) (node (node (lf 7748434236364146507923) (lf 125359358771296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7969885227341442498568) (lf 1531963) (lf 1531963)) (lf 122610177917086) (lf 3162443)) (node (node (lf 10537312397) (lf 1130534357749841932) (lf 10537312397) (lf 10537312397)) (node (lf 15235342531) (lf 8560262121186212380714) (lf 15235342531) (lf 15235342531)) (lf 66527500755045) (lf 100066027552796)) (node (node (lf 10847144912193109418018) (lf 1130507971080994852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1044953874296242312) (lf 2056439) (lf 125356540198966))) (node (node (node (lf 13490069641) (lf 126456320278586) (lf 13490069641) (lf 13490069641)) (node (lf 16040452267) (lf 1103509465208782916) (lf 16040452267) (lf 16040452267)) (lf 6510288969) (lf 3326229)) (node (node (lf 12282224791) (lf 1103464381204840456) (lf 12282224791) (lf 12282224791)) (node (lf 9224227823600260169882) (lf 6125057705276382412822) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15504007331) (lf 3391835)) (node (node (lf 12819095707) (lf 1103500665894404116) (lf 12819095707) (lf 12819095707)) (node (lf 15369576645) (lf 1044942878038360132) (lf 15369576645) (lf 15369576645)) (lf 136904835899593) (lf 8265006121918684200988)) (node (node (lf 7046832137) (lf 134702523793446) (lf 7046832137) (lf 7046832137)) (lf 1654980) (lf 2007269) (lf 125357211287616))) (node (node (node (lf 1216014783430770704) (lf 136352327729216) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3959873587) (lf 1130531064717836382) (lf 3959873587) (lf 3959873587)) (lf 16711885001) (lf 3522857)) (node (node (lf 1777801) (lf 1103490769484300296) (lf 1777801) (lf 1777801)) (node (lf 106115691405471) (lf 7305658340891777351716) (lf 106115691405471) (lf 106115691405471)) (lf 1099005867797004484) (lf 3457383)) (node (node (lf 15101075613) (lf 1103490770423824406) (lf 15101075613) (lf 15101075613)) (lf 1035941177416278210) (lf 1126030764498567338) (lf 105564659515436)) (node (node (lf 129204227498147) (lf 1130500274902138922) (lf 129204227498147) (lf 129204227498147)) (lf 13893198023) (lf 1693419988264583256) (lf 1736788)))) (node (node (node (node (lf 1161964990027153412) (lf 8633913996089433210934) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 95119232770189) (lf 1130525564072607792) (lf 95119232770189) (lf 95119232770189)) (lf 14698569875) (lf 16779215036)) (node (node (lf 1450129) (lf 9150611997831264501844) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 855785093397463048) (lf 135802505322663) (lf 135802505322663)) (lf 6241820701) (lf 3522881)) (node (node (lf 837756402579759250) (lf 1130500272888872972) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953526449) (lf 891813892429758502) (lf 12953526449) (lf 12953526449)) (lf 131407143526599) (lf 3219847)) (node (node (lf 6778363941) (lf 1130525562596212762) (lf 6778363941) (lf 6778363941)) (lf 128106595147973) (lf 15973810352) (lf 8265123224305089069100))) (node (node (node (lf 4630814725) (lf 8043645209526441345082) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 138004682702958) (lf 3154468903) (lf 3154468903)) (lf 6376071239) (lf 3195149)) (node (node (lf 1243039678052057092) (lf 9150621013826612281444) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11585104751532957909018) (lf 8560289124092278980616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101321433) (lf 3178833)) (node (node (lf 1302559) (lf 1103472078591655956) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 909828291610361904) (lf 55531042021443) (lf 55531042021443)) (lf 7047274569) (lf 116558702215196)) (node (node (lf 126455515504802) (lf 1103492970386636836) (lf 126455515504802) (lf 126455515504802)) (lf 1486246156383641666) (lf 2056419) (lf 105565599039546))) (node (node (node (lf 1206980094371930116) (lf 109964048269376) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1450033) (lf 1103500669249847366) (lf 1450033) (lf 1450033)) (lf 66526963769429) (lf 3277079)) (node (node (lf 1237129) (lf 1103472077786349576) (lf 1237129) (lf 1237129)) (node (lf 12953559213) (lf 828753600967917590) (lf 12953559213) (lf 12953559213)) (lf 1876069) (lf 3318163)) (node (node (lf 14966841503) (lf 1103472078725873686) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1071965575314260038) (lf 125907571875973) (lf 125907571875973)) (lf 61030211084363) (lf 116558702215196)) (node (node (lf 1400875) (lf 1103489671985922086) (lf 1400875) (lf 1400875)) (lf 1605772) (lf 991351) (lf 119860189937736))) (node (node (node (lf 1433759) (lf 119860189937736) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 828743704423596040) (lf 12282388627) (lf 12282388627)) (lf 52232909905947) (lf 3260715)) (node (node (lf 1269787) (lf 1130522262853320712) (lf 1269787) (lf 1269787)) (node (lf 864796144299327662) (lf 7305703376888051138596) (lf 864796144299327662) (lf 864796144299327662)) (lf 1892455) (lf 3457387)) (node (node (lf 1008911880251736208) (lf 1130525562327777302) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 1646665) (lf 7315742765) (lf 123156845821996)) (node (node (lf 129205167022243) (lf 1103490771766001706) (lf 129205167022243) (lf 129205167022243)) (lf 16040714439) (lf 1121531563521933528) (lf 136354072559706)))) (node (node (node (node (lf 1335443) (lf 8265042165009354391606) (lf 1335443) (lf 1335443)) (node (lf 103915728511117) (lf 138001461477438) (lf 103915728511117) (lf 103915728511117)) (lf 48933972254741) (lf 3260675)) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (node (lf 9076626847213796245654) (lf 972878683709308936) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12913153249393756454942) (lf 3227973)) (node (node (lf 981886983952621714) (lf 1130511268005314572) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033730115) (lf 1044936279760633894) (lf 5033730115) (lf 5033730115)) (lf 131407143297191) (lf 3441021)) (node (node (lf 125905692565637) (lf 1130494776941264932) (lf 125905692565637) (lf 125905692565637)) (lf 128107668906181) (lf 1007715) (lf 9150611975841031946284))) (node (node (node (lf 10000375941) (lf 109963645616186) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 1103500668712976446) (lf 7449468967) (lf 7449468967)) (lf 6375923735) (lf 3211535)) (node (node (lf 14295474325) (lf 136354743648356) (lf 14295474325) (lf 14295474325)) (node (lf 103916399648923) (lf 8560262104693537964044) (lf 103916399648923) (lf 103916399648923)) (lf 7181475939) (lf 3342673)) (node (node (lf 4228112407) (lf 1130496974890811412) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565910847266820) (lf 8560262124484747264048) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 8121032777) (lf 126454307012636)) (node (node (lf 3288653861) (lf 1130525563267301412) (lf 3288653861) (lf 3288653861)) (lf 14698537163) (lf 1859763) (lf 123157785346106))) (node (node (node (lf 11611021453) (lf 119859653066816) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 1103512763877933126) (lf 11879702701) (lf 11879702701)) (lf 123709622493385) (lf 3244315)) (node (node (lf 14564139159) (lf 1103475376321282056) (lf 14564139159) (lf 14564139159)) (node (lf 1564735) (lf 999900282413105174) (lf 1564735) (lf 1564735)) (lf 59930162274341) (lf 3514795)) (node (node (lf 1581215) (lf 1130496975025029142) (lf 1581215) (lf 1581215)) (node (lf 125908377182341) (lf 8191237178713918963774) (lf 125908377182341) (lf 125908377182341)) (lf 61030076604459) (lf 119857237147676)) (node (node (lf 10994520702001000833058) (lf 1103500667102363686) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 778319) (lf 974903) (lf 136352864600136))) (node (node (node (lf 1187857) (lf 8486529204579442917448) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 828744803935240200) (lf 1499191) (lf 1499191)) (lf 104576584816600607743361050) (lf 3277107)) (node (node (lf 10404224882845128286226) (lf 1130531058946473992) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 860289795624386718) (lf 972878685588357156) (lf 860289795624386718) (lf 860289795624386718)) (lf 61029808136231) (lf 3482023)) (node (node (lf 2886000675) (lf 1130493676758532122) (lf 2886000675) (lf 2886000675)) (lf 5973286983) (lf 1648378493358686254) (lf 1409068)) (node (node (lf 1053944578930204834) (lf 1130522265135022122) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1513262256589701136) (lf 2056315) (lf 136354475212896)))) (node (node (node (node (lf 872488965) (lf 8412724203990356328502) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 138002266783818) (lf 846773498580123788) (lf 846773498580123788)) (lf 119311307530437) (lf 3514795)) (node (node (lf 14161191059) (lf 125358956118106) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 8191210127429340741640) (lf 136902151184567) (lf 136902151184567)) (lf 1008928926708908190) (lf 3211591)) (node (node (lf 1279072873654468620) (lf 1103503963892465676) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14161584323) (lf 8560181054193896308774) (lf 14161584323) (lf 14161584323)) (lf 9076843046387410583718) (lf 94568469331996)) (node (node (lf 125355399856260) (lf 1130500274499485732) (lf 125355399856260) (lf 125355399856260)) (lf 1044953874296258756) (lf 2056437) (lf 105565330604086))) (node (node (node (lf 13221666949) (lf 119859250413626) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 1103490773510832196) (lf 12819243183) (lf 12819243183)) (lf 1777753) (lf 3326223)) (node (node (lf 1237015) (lf 138002266234954) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 891813891221798932) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15369789635) (lf 3359063)) (node (node (lf 1302679) (lf 1103486372243030036) (lf 1302679) (lf 1302679)) (node (lf 14295802051) (lf 1044939579503476798) (lf 14295802051) (lf 14295802051)) (lf 16712016103) (lf 8043600157037493141532)) (node (node (lf 7046832167) (lf 1130534359360454692) (lf 7046832167) (lf 7046832167)) (lf 15772377291) (lf 991349) (lf 109964048269376))) (node (node (node (lf 11611119757) (lf 125357211287616) (lf 11611119757) (lf 11611119757)) (node (lf 11879686289) (lf 1130534361910591562) (lf 11879686289) (lf 11879686289)) (lf 14564368585) (lf 3490077)) (node (node (lf 12416360585) (lf 134702523547656) (lf 12416360585) (lf 12416360585)) (node (lf 11732417495893667069982) (lf 828759098794573850) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 107598678076771388835266596) (lf 3457381)) (node (node (lf 1581213) (lf 138001058545686) (lf 1581213) (lf 1581213)) (node (lf 12027736546106405347394) (lf 8560262136579375169606) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 109412288167125515646877738) (lf 125354795368476)) (node (node (lf 96218878664867) (lf 1130531060959739942) (lf 96218878664867) (lf 96218878664867)) (lf 7449731147) (lf 136356019617974) (lf 125358553464916))) (node (node (node (lf 3288473609) (lf 128656283091016) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 7969732104954111623176) (lf 34638307581975) (lf 34638307581975)) (lf 1126021967331868826) (lf 3391803)) (node (node (lf 10404369013426501148690) (lf 1130485979237498892) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 175926223028272) (lf 7969885242734605287460) (lf 175926223028272) (lf 175926223028272)) (lf 128108608643271) (lf 3375481)) (node (node (lf 15235063971) (lf 134702523695130) (lf 15235063971) (lf 15235063971)) (lf 5973286981) (lf 16040943791) (lf 7084387488397454164012)) (node (node (lf 26941055131661) (lf 134702523875376) (lf 26941055131661) (lf 26941055131661)) (lf 1728595) (lf 2056427) (lf 1867876))))) (node (node (node (node (node (lf 286739) (lf 8043618185729653817398) (lf 286739) (lf 286739)) (node (lf 103915728511147) (lf 1130512369932877872) (lf 103915728511147) (lf 103915728511147)) (lf 14295916739) (lf 1711434936395595868)) (node (node (lf 11879456909) (lf 9150593983432754987092) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 828759097586614280) (lf 105015777091735) (lf 105015777091735)) (lf 6241869853) (lf 3375425)) (node (node (lf 120407194820755) (lf 1103473177566429196) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575601) (lf 7969786164642314584102) (lf 12953575601) (lf 12953575601)) (lf 135805324288199) (lf 3506553)) (node (node (lf 15235113123) (lf 1130514567479771162) (lf 15235113123) (lf 15235113123)) (lf 5973286921) (lf 1949928) (lf 8412670155297269645356))) (node (node (node (lf 2483134469) (lf 128655075131446) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 134705745166440) (lf 3288719399) (lf 3288719399)) (lf 9002984002601856041108) (lf 3260681)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 8191246156226359771144) (lf 34638576115739) (lf 34638576115739)) (lf 1843297) (lf 3195211)) (node (node (lf 12684861581) (lf 1103464382010146836) (lf 12684861581) (lf 12684861581)) (node (lf 14161633475) (lf 8781650071668893925418) (lf 14161633475) (lf 14161633475)) (lf 7047274597) (lf 102265050841116)) (node (node (lf 127005875298467) (lf 1103489671851704356) (lf 127005875298467) (lf 127005875298467)) (lf 1663051) (lf 2023651) (lf 126456051843126))) (node (node (node (lf 109960827576452) (lf 128655343566906) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226791) (lf 1103512763743715396) (lf 12819226791) (lf 12819226791)) (lf 8120967257) (lf 3162391)) (node (node (lf 100066162565266) (lf 1130485978969063432) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559227) (lf 6493992586751244533782) (lf 12953559227) (lf 12953559227)) (lf 15772442819) (lf 3440987)) (node (node (lf 14966579355) (lf 1130525562193559572) (lf 14966579355) (lf 14966579355)) (node (lf 13490495621) (lf 909835988728627270) (lf 13490495621) (lf 13490495621)) (lf 16712016073) (lf 7822320292945868685340)) (node (node (lf 1333122667527847972) (lf 138001058676774) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 13557596300) (lf 2007253) (lf 126456722931776))) (node (node (node (lf 1302673) (lf 8265096218100487585864) (lf 1302673) (lf 1302673)) (node (lf 11289668611578869858322) (lf 1130534363252768862) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1117015867454554312) (lf 3162411)) (node (node (lf 1777849) (lf 1130512367248523272) (lf 1777849) (lf 1777849)) (node (lf 105015911309487) (lf 7969741127546529169444) (lf 105015911309487) (lf 105015911309487)) (lf 1099005867797004452) (lf 3539303)) (node (node (lf 1843345) (lf 1130512368188047382) (lf 1843345) (lf 1843345)) (lf 126457260597442) (lf 1126029114627145898) (lf 109962706092076)) (node (node (lf 129205167038635) (lf 134702523826218) (lf 129205167038635) (lf 129205167038635)) (lf 14966972619) (lf 1693419988130267224) (lf 123159932829786)))) (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1130531061630828592) (lf 103915460059277) (lf 103915460059277)) (lf 981901281160872082) (lf 3187075)) (node (node (lf 1204243) (lf 125358553464916) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 882806691161735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826911) (lf 3547567)) (node (node (lf 981871590655615122) (lf 134702523580428) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 869299194305118384) (lf 909828290939273254) (lf 869299194305118384) (lf 869299194305118384)) (lf 131407143526567) (lf 3375485)) (node (node (lf 55528357404677) (lf 1130531060154433562) (lf 55528357404677) (lf 55528357404677)) (lf 110514274869385) (lf 1900720) (lf 119858310889516))) (node (node (node (lf 9463472261) (lf 8265006138411358617658) (lf 9463472261) (lf 9463472261)) (node (lf 4228243499) (lf 1130511271360757822) (lf 4228243499) (lf 4228243499)) (lf 6376071191) (lf 3244301)) (node (node (lf 10537312403) (lf 126459138850916) (lf 10537312403) (lf 10537312403)) (node (lf 11585104749883086422042) (lf 828752500785184780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15101313240) (lf 3211601)) (node (node (lf 2080595991) (lf 1103473178103300116) (lf 2080595991) (lf 2080595991)) (node (lf 55531042054213) (lf 972878686393663536) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 119857237147676)) (node (node (lf 126456052375714) (lf 1130514568150859812) (lf 126456052375714) (lf 126456052375714)) (lf 1486246157188972619) (lf 2056403) (lf 109963645616186))) (node (node (node (lf 1206988890464952324) (lf 8043735284817523802176) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 3288719405) (lf 1130525565549002822) (lf 3288719405) (lf 3288719405)) (lf 66526426865737) (lf 3326231)) (node (node (lf 1515671) (lf 1130493675550572552) (lf 1515671) (lf 1515671)) (node (lf 12953559197) (lf 828759098526138390) (lf 12953559197) (lf 12953559197)) (lf 59930162520133) (lf 3408225)) (node (node (lf 1302685) (lf 1130493676490096662) (lf 1302685) (lf 1302685)) (node (lf 15369674949) (lf 1071967774337515594) (lf 15369674949) (lf 15369674949)) (lf 61030211084331) (lf 8265123215508996046876)) (node (node (lf 58826892337187) (lf 1103490771497566246) (lf 58826892337187) (lf 58826892337187)) (lf 1695823) (lf 8121147447) (lf 123158724870216))) (node (node (node (lf 1695903) (lf 8634085142770878251080) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 6051207670890045292552) (lf 12550824099) (lf 12550824099)) (lf 52232909840411) (lf 3309867)) (node (node (lf 50029725442067) (lf 1103503963624030216) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144299327646) (lf 7969786163542802956324) (lf 864796144299327646) (lf 864796144299327646)) (lf 61029942616135) (lf 3162479)) (node (node (lf 1335331) (lf 1103509462121775126) (lf 1335331) (lf 1335331)) (lf 4899528773) (lf 7315693613) (lf 125355869110316)) (node (node (lf 837765199746654370) (lf 1130512369530224682) (lf 837765199746654370) (lf 837765199746654370)) (lf 16040845519) (lf 1121531563521933496) (lf 1785946)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (node (lf 103915460010125) (lf 134703329247300) (lf 103915460010125) (lf 103915460010125)) (lf 51132995510293) (lf 3285391)) (node (node (lf 10134659219) (lf 8412724223781565628506) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1044936277747367944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025195727) (lf 3260741)) (node (node (lf 1286173) (lf 1103490769752735756) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1071957877524906022) (lf 5033746499) (lf 5033746499)) (lf 9076870068535266394310) (lf 3473789)) (node (node (lf 94569074278532) (lf 1103475378200330276) (lf 94569074278532) (lf 94569074278532)) (lf 119310502109321) (lf 811091) (lf 9150638997438796218412))) (node (node (node (lf 11074117765) (lf 8412670162993851039802) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 1130525565012131902) (lf 7449600047) (lf 7449600047)) (lf 7986733079) (lf 3244303)) (node (node (lf 14295408773) (lf 136354877866086) (lf 14295408773) (lf 14295408773)) (node (lf 103916399583387) (lf 828752501322055700) (lf 103916399583387) (lf 103916399583387)) (lf 7181492323) (lf 3391829)) (node (node (lf 6375596055) (lf 1130500273425743892) (lf 6375596055) (lf 6375596055)) (node (lf 13490495683) (lf 891817192172601406) (lf 13490495683) (lf 13490495683)) (lf 15638257893) (lf 136349911810076)) (node (node (lf 2617548809) (lf 1103509463061299236) (lf 2617548809) (lf 2617548809)) (lf 15772278987) (lf 1728691) (lf 125356808634426))) (node (node (node (lf 95118293049477) (lf 8412724209487914467392) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460911) (lf 1130534361642156102) (lf 12953460911) (lf 12953460911)) (lf 136904298930389) (lf 3277083)) (node (node (lf 1220745) (lf 1130496974085505032) (lf 1220745) (lf 1220745)) (node (lf 35738356244535) (lf 1044936278686892054) (lf 35738356244535) (lf 35738356244535)) (lf 107598678076773038304280644) (lf 3375461)) (node (node (lf 1843359) (lf 1103478675795738646) (lf 1843359) (lf 1843359)) (node (lf 8412670170696942895236) (lf 8560181067388035842110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 58830516477995) (lf 8412724189696705167388)) (node (node (lf 10994736874783114616866) (lf 1130522264866586662) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 909391) (lf 16712130791) (lf 1638472))) (node (node (node (lf 1140957193) (lf 9150611991234194735176) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 828747002958528520) (lf 34638307680295) (lf 34638307680295)) (lf 122610245066955) (lf 3359031)) (node (node (lf 10404368998033204142098) (lf 1103512759717183496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1581121) (lf 1044936279626416164) (lf 1581121) (lf 1581121)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 11208532131) (lf 1130494776270176282) (lf 11208532131) (lf 11208532131)) (lf 7047028807) (lf 13503516619794991923246) (lf 8412535047308448284716)) (node (node (lf 1053944579064422562) (lf 1130525563669954602) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 184723188547600) (lf 1007723) (lf 1835104)))) (node (node (node (node (lf 1409359877) (lf 123157516910646) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 134704671424600) (lf 846771849111306380) (lf 846771849111306380)) (lf 119311307530389) (lf 3547567)) (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 8560145008904202862600) (lf 16711622839) (lf 16711622839)) (lf 123160269373598) (lf 3227975)) (node (node (lf 10537361557) (lf 1130525561656688652) (lf 10537361557) (lf 10537361557)) (node (lf 15235326147) (lf 8560262118987189125158) (lf 15235326147) (lf 15235326147)) (lf 9076870068535266164902) (lf 8043555121041219354652)) (node (node (lf 1026915284114751620) (lf 134702523777060) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 972888033719779464) (lf 2007267) (lf 116560447045686))) (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1130512371275055172) (lf 16040468655) (lf 16040468655)) (lf 6510288981) (lf 3178773)) (node (node (lf 1252030385236402194) (lf 1103458883646619656) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9224227824150620029082) (lf 972878684514615316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15369789603) (lf 3408215)) (node (node (lf 1564831) (lf 1130507970007253012) (lf 1564831) (lf 1564831)) (node (lf 15369543875) (lf 1071961177267748926) (lf 15369543875) (lf 15369543875)) (lf 15638257865) (lf 100066027552796)) (node (node (lf 7046750217) (lf 1130496976098770982) (lf 7046750217) (lf 7046750217)) (lf 129207314768067) (lf 958565) (lf 116561118134336))) (node (node (node (lf 774704907479523460) (lf 8634112159970596012096) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953460881) (lf 1130525566756962392) (lf 12953460881) (lf 12953460881)) (lf 16711885013) (lf 3326245)) (node (node (lf 14563844233) (lf 138001058430984) (lf 14563844233) (lf 14563844233)) (node (lf 11732412989545260630046) (lf 891813891624452122) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 107598678076773038304034852) (lf 3506533)) (node (node (lf 1843357) (lf 1130507970141470742) (lf 1843357) (lf 1843357)) (node (lf 127007083520195) (lf 8560289158177139441734) (lf 127007083520195) (lf 127007083520195)) (lf 131407411765419) (lf 128653330300956)) (node (node (lf 102816082665643) (lf 1103512761730449446) (lf 102816082665643) (lf 102816082665643)) (lf 6375989319) (lf 2039929) (lf 126458065109076))) (node (node (node (lf 139273) (lf 136352864600136) (lf 139273) (lf 139273)) (node (lf 65425170161703) (lf 828753600028393480) (lf 65425170161703) (lf 65425170161703)) (lf 1126021967331803290) (lf 3244351)) (node (node (lf 120407194837147) (lf 1103466580496564236) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369008) (lf 8560262117887677497380) (lf 21475369008) (lf 21475369008)) (lf 128108608643239) (lf 3408249)) (node (node (lf 11476983971) (lf 138001058578458) (lf 11476983971) (lf 11476983971)) (lf 7047028805) (lf 16040911055) (lf 8043618180232095678508)) (node (node (lf 24741897609229) (lf 138001058758704) (lf 24741897609229) (lf 24741897609229)) (lf 696403) (lf 2056411) (lf 1884262))))) (node (node (node (node (node (lf 548883) (lf 8412553067204515938358) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1130514568956166192) (lf 97318390292621) (lf 97318390292621)) (lf 14295916691) (lf 2056381)) (node (node (lf 1187977) (lf 123159530176596) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 7305703361494888349704) (lf 101717107859607) (lf 101717107859607)) (lf 6510321749) (lf 3408193)) (node (node (lf 120409073901723) (lf 1130494775330652172) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115557171377) (lf 855785095410728998) (lf 106115557171377) (lf 106115557171377)) (lf 135805324288167) (lf 3539321)) (node (node (lf 8338730055520019054755) (lf 1103500666297057306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7047028745) (lf 15973810352) (lf 8634031084182186917932))) (node (node (node (lf 4630618117) (lf 136351656640566) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 138004280049768) (lf 4228259887) (lf 4228259887)) (lf 1098995421161226388) (lf 3326217)) (node (node (lf 46731190509587) (lf 128657893703776) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638576050203) (lf 8560181037701221892104) (lf 34638576050203) (lf 34638576050203)) (lf 6510338137) (lf 3244363)) (node (node (lf 103914386137229) (lf 1130485979774369812) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 855785096081817648) (lf 15235375299) (lf 15235375299)) (lf 66527500755017) (lf 105563585773596)) (node (node (lf 127005875364007) (lf 1103490771363348516) (lf 127005875364007) (lf 127005875364007)) (lf 58829979607107) (lf 2023635) (lf 136351656640566))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1130534361507938372) (lf 16040452263) (lf 16040452263)) (lf 8120901705) (lf 3211543)) (node (node (lf 1237141) (lf 1103466580228128776) (lf 1237141) (lf 1237141)) (node (lf 12685107373) (lf 828752501456273430) (lf 12685107373) (lf 12685107373)) (lf 15772442787) (lf 3490139)) (node (node (lf 12819095703) (lf 1130534358286712852) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 972886383511928902) (lf 125908377215173) (lf 125908377215173)) (lf 1117020816129425608) (lf 8633977032190565351452)) (node (node (lf 1333122666856742920) (lf 1103486373450989606) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 1654924) (lf 2023543) (lf 1572928))) (node (node (node (lf 1433745) (lf 9150539933640156676168) (lf 1433745) (lf 1433745)) (node (lf 12550856883) (lf 1130534363923857512) (lf 12550856883) (lf 12550856883)) (lf 1794139) (lf 3195179)) (node (node (lf 14564139145) (lf 1130514566271811592) (lf 14564139145) (lf 14564139145)) (node (lf 105015911309471) (lf 828755800930730020) (lf 105015911309471) (lf 105015911309471)) (lf 1099004218327990436) (lf 3391851)) (node (node (lf 1843393) (lf 1130514567211335702) (lf 1843393) (lf 1843393)) (lf 126457663258823) (lf 9224444022773874507946) (lf 116559775957036)) (node (node (lf 102816082649251) (lf 138001058709546) (lf 102816082649251) (lf 102816082649251)) (lf 16040714443) (lf 136905775325369) (lf 125358956118106)))) (node (node (node (node (lf 1335429) (lf 7379562420672666271798) (lf 1335429) (lf 1335429)) (node (lf 103915728511141) (lf 1130534360165761072) (lf 103915728511141) (lf 103915728511141)) (lf 1744981) (lf 3195139)) (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 891813890416492552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510338139) (lf 3178821)) (node (node (lf 981886983952629915) (lf 1130507969470382092) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1597507) (lf 972878685722574886) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 3391869)) (node (node (lf 10773348923200854310916) (lf 1130534358689366042) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 128107668906183) (lf 1007735) (lf 8412724198492798189612))) (node (node (node (lf 11074084997) (lf 8633941019886220738618) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1130512370872401982) (lf 7449468971) (lf 7449468971)) (lf 5973270551) (lf 3326221)) (node (node (lf 14295408787) (lf 9150639028225121796196) (lf 14295408787) (lf 14295408787)) (node (lf 105016045559979) (lf 828753600296828940) (lf 105016045559979) (lf 105016045559979)) (lf 1859683) (lf 3244369)) (node (node (lf 4228112411) (lf 1130494775867523092) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 1044936280431722544) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121032805) (lf 123155772080156)) (node (node (lf 126456052433063) (lf 1103500666968145956) (lf 126456052433063) (lf 126456052433063)) (lf 12175328519692063694914) (lf 2056371) (lf 116560715481146))) (node (node (node (lf 9731940485) (lf 8265096213702441074752) (lf 9731940485) (lf 9731940485)) (node (lf 4362477613) (lf 1103509465343000646) (lf 4362477613) (lf 4362477613)) (lf 66526963769417) (lf 3162395)) (node (node (lf 1777815) (lf 1103473177297993736) (lf 1777815) (lf 1777815)) (node (lf 12684992669) (lf 855785094336987158) (lf 12684992669) (lf 12684992669)) (lf 59930430971973) (lf 3440993)) (node (node (lf 12953313437) (lf 1103473178237517846) (lf 12953313437) (lf 12953313437)) (node (lf 14295801989) (lf 1044953873154637912) (lf 14295801989) (lf 14295801989)) (lf 61030076801099) (lf 8412697168098940895260)) (node (node (lf 58827831877675) (lf 1130512369261789222) (lf 58827831877675) (lf 58827831877675)) (lf 647243) (lf 974951) (lf 125357748158536))) (node (node (node (lf 1695919) (lf 9150593976835685220424) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 6124994647185017716744) (lf 12550824083) (lf 12550824083)) (lf 104576584825608357357961290) (lf 3391789)) (node (node (lf 50031738724379) (lf 1130525561388253192) (lf 50031738724379) (lf 50031738724379)) (node (lf 864796144299262110) (lf 855785095276511268) (lf 864796144299262110) (lf 864796144299262110)) (lf 61029942616103) (lf 3285391)) (node (node (lf 2617548835) (lf 1130531059885998102) (lf 2617548835) (lf 2617548835)) (lf 48933166964805) (lf 1957999) (lf 126455380754476)) (node (node (lf 1053937981860438178) (lf 1130514568553513002) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1071978770998051014) (lf 1121531563521802424) (lf 125359358771296)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (node (lf 846773498580123812) (lf 134703463465030) (lf 846773498580123812) (lf 846773498580123812)) (lf 102762974726248130400632900) (lf 3318163)) (node (node (lf 10403094675) (lf 9150593986731289870426) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 1071957875511640072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123710025195679) (lf 3342661)) (node (node (lf 15944730714125) (lf 1130512367516958732) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 8191210143922015158310) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394278) (lf 3506557)) (node (node (lf 125355869642914) (lf 1130496975964553252) (lf 125355869642914) (lf 125355869642914)) (lf 128106595131529) (lf 111830139851395718072385586) (lf 128654404042796))) (node (node (node (lf 13221601413) (lf 8412697184591615311930) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 1130531062570352702) (lf 11879702699) (lf 11879702699)) (lf 12618104422856315781190) (lf 3260687)) (node (node (lf 117108525670533) (lf 136355146301546) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 828753600833699860) (lf 105015911211163) (lf 105015911211163)) (lf 15504023779) (lf 3473749)) (node (node (lf 6375858207) (lf 134702523645972) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 972881985465417790) (lf 117111478853827) (lf 117111478853827)) (lf 136904835916005) (lf 1277980)) (node (node (lf 7046750245) (lf 1130531060825522212) (lf 7046750245) (lf 7046750245)) (lf 14698504387) (lf 9224480056518695862450) (lf 128655343566906))) (node (node (node (lf 10537246853) (lf 8634085138372831739968) (lf 10537246853) (lf 10537246853)) (node (lf 106114751766673) (lf 1130525565817438282) (lf 106114751766673) (lf 106114751766673)) (lf 15101272277) (lf 3293467)) (node (node (lf 1515669) (lf 1103478674856214536) (lf 1515669) (lf 1515669)) (node (lf 34638576148527) (lf 828752501724708890) (lf 34638576148527) (lf 34638576148527)) (lf 107598678076773038304280612) (lf 3391845)) (node (node (lf 15101075615) (lf 1130500273559961622) (lf 15101075615) (lf 15101075615)) (node (lf 1630279) (lf 8560289153779092930622) (lf 1630279) (lf 1630279)) (lf 109412288176133265261609034) (lf 9150593952646429409308)) (node (node (lf 10994736881380318609451) (lf 1103503965637296166) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5302214727) (lf 16712130743) (lf 119860995244116))) (node (node (node (lf 3288473613) (lf 125357748158536) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680279) (lf 828752500516749320) (lf 34638307680279) (lf 34638307680279)) (lf 122610245001371) (lf 3522871)) (node (node (lf 10404369013426501156891) (lf 1130534357481406472) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 175926223028272) (lf 1071957877390688292) (lf 175926223028272) (lf 175926223028272)) (lf 108203214755541699262988326) (lf 3391859)) (node (node (lf 11476967587) (lf 1130496975293464602) (lf 11476967587) (lf 11476967587)) (lf 4899528713) (lf 16040943847) (lf 8633895976193365557292)) (node (node (lf 1417261) (lf 1130531061228175402) (lf 1417261) (lf 1417261)) (lf 184724396556304) (lf 1007707) (lf 126459138850916)))) (node (node (node (node (lf 2483101701) (lf 8634103147273783115830) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 138003206307928) (lf 846773498580074636) (lf 846773498580074636)) (lf 119311307415701) (lf 3178761)) (node (node (lf 12013756563) (lf 128657491050586) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 7305793433487435923464) (lf 16711688377) (lf 16711688377)) (lf 1008928926708908190) (lf 3260743)) (node (node (lf 10537361549) (lf 1103509461450686476) (lf 10537361549) (lf 10537361549)) (node (lf 13624729795) (lf 828759099868315690) (lf 13624729795) (lf 13624729795)) (lf 9076870067985174806694) (lf 8264916049926136627228)) (node (node (lf 125355869642884) (lf 138001058660388) (lf 125355869642884) (lf 125355869642884)) (lf 1044945627757707400) (lf 2007251) (lf 119858981978166))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1103500669115629636) (lf 11745452199) (lf 11745452199)) (lf 5973385289) (lf 3195157)) (node (node (lf 10671546515) (lf 1130480481410842632) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 1044936278552674324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15772475619) (lf 3277145)) (node (node (lf 1826975) (lf 1130512368053829652) (lf 1826975) (lf 1826975)) (node (lf 125908377182403) (lf 891820490707484740) (lf 125908377182403) (lf 125908377182403)) (lf 16712016101) (lf 7822284264148849655836)) (node (node (lf 3288637449) (lf 1103478676869480486) (lf 3288637449) (lf 3288637449)) (lf 1053962173398212802) (lf 958549) (lf 119859653066816))) (node (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 1103509466550960216) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101272265) (lf 3227943)) (node (node (lf 14564139157) (lf 1130507969201946632) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405495) (lf 999900282681540634) (lf 106115691405495) (lf 106115691405495)) (lf 128108474425541) (lf 3539301)) (node (node (lf 12953297041) (lf 1103489670912180246) (lf 12953297041) (lf 12953297041)) (lf 127007486189767) (lf 1126030764498763978) (lf 136349911810076)) (node (node (lf 129204361732267) (lf 1130534359494672422) (lf 129204361732267) (lf 129204361732267)) (lf 7449731143) (lf 13872496543863466164312) (lf 128657088397396))) (node (node (node (lf 401425) (lf 8412697198885266473044) (lf 401425) (lf 401425)) (node (lf 65425170161687) (lf 7305658325498614562824) (lf 65425170161687) (lf 65425170161687)) (lf 1126020317460381850) (lf 3277119)) (node (node (lf 102814874558611) (lf 1130488178260787212) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575613) (lf 828755801064947750) (lf 12953575613) (lf 12953575613)) (lf 135805726957799) (lf 3424633)) (node (node (lf 12013854883) (lf 1130507970409906202) (lf 12013854883) (lf 12013854883)) (lf 4899512329) (lf 16040911023) (lf 102266124582956)) (node (node (lf 26941055082509) (lf 1103486374122078256) (lf 26941055082509) (lf 26941055082509)) (lf 6107603027) (lf 2056379) (lf 136355146301546))))))
set_option maxRecDepth 524288 in
private def p24774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6e0b982db0bf619f434086f90d96197c31c81a300c613ac1f08be1196b08f42c04ca382ee328a349c6f90d2532ce0cb819b02ee086a350c6830d4132c62fd85ff040e07c2657cc2f00c532b601a820b195705dc0ca4ca9847a1612653c9e3054e2802652c68905f9328e2fd85ff040607ca650c0750092010464fc6230c59327604980bc99370a9c0e944718902100424784709933123c4514c9784760bba64ac05b0439324e12782fc992315f42c24c8f8bf617fc640467b8e2219ea335c6ef0cd5323635986830c5d322e18b8360991325cc643c0850422097a642c085042230d2641cbf912f11a2637f8688990305f411f81f498ff129424c4c7d847206a263dc5e118f3181437e87110e1d1986379866098ef018c5f2cbe50081186e30d86b898eb08e45ee46cf8d9e12a25f8c13d17f22fc46048013001a30140ca4c738a1206ba361c7110d8531c62fd88008dff1c0437f4c6f8c72018a636c97f17ce2572635c95b18d32f9c4be46b58e221ad2633c1f513d1218617a8b830bf6319c16a886098cf17ec4124c638bf617fc6314c6582860bca631c1f303e2004c0358bd298c3148c5b64be782822f9a62fc5fd0bfe317a49ec5fd0bfe006c00e890f127a317e04b81210221303e0418c0e987f25dc2a98984982f305c1258588982f30fc2d785a30bfe092409e82f3182e0a4c4e281b90196237224ec49d1191305e2ff8249027a0bcc61f8beb0bf60a2462f858103560f341f6801317e2305c2ff82ef05ea279c111807f04a1317e1258c5d8a06163262dc223044a26f262cc9f5086627b2623c3dd07b2311a142c5ff028e0a141794c57837e264a62ac081185930fe1258c3f0b11314e0328be298a301740088037077e0f0a61fc249060530662fd8c190b0107560ea8bfb80c62fec33346658e1219924cbc997187e2422627c5fd0bf627bc5ce89ec989b02f44a94c4b836606e4466499783fe07ec4cb46238df2188a624c5fd0bf6239c5ce88e49837154c4e846118c22306a623c9d1173a273a622c5fd0866128c4ec4c4386320f2a620c06d05e530fe0fc8902987b17fc2d785a3027a0c0c14982f2987727442798a4898731c2c3154c378bfa17ec4ba898509e62e744c14b738b2e18145b986f4986b00d402e4c338e16199a618c3e9184930be31887090c5130b6016805c98570f6c1ef8a488c331a8403186190c7530a631a8062984f1be434e4c258bfa128a611c01303e930865038b9d1409307e2a9831508da0eba60ecb9d1499306e32480bc98330f3412846158c2a018a338c6f90c91185e32486f90c69185630a863684a3018c31c82510c2e19c260bcc15131604d44a44c15825a04c44b54c138aa6259a608c0350329303e0918be28c8b1c243224be597ca187a606c5ff06020a0c17546158c2a192c05e4c0b825a02f2604c11f17e9301e3858650980b181c2ff85fb0436087c1208c009807087c600c17703e9291e2fe85fb173a0f0452a8a4706da18345328bff87ca128a34cc7090d3118361e8813100c618c430686ab17fb123c1f94bfb8e1618ca5fcc13d0bfe08ec5fbc30505dd2fbe5f78a2a97eb17fc2fe810e97df2fbc1814bf380ca097a181c5ff027a0c0c1774bf182862f4a5f7c23b141e09144ef80e1037223da5f6c6450e12187a31fc70b0c7d2fae2ff85fb033d1b9e38886e697cf17fc2fe8be6833f09040f84197832e003c0cf4be9894629925f3c09d02252f96384863097c700cc02e4be18bfa17ec1ee83d917bf29545ce8a5a97bb05d40d44bdb81122f66018804497af0c5c1b24bd58022005c0ca470d8e1a18125e9c5ff0bfa044a176c3e909450bae176806b05d52f462ff85fb0492160403682ee8cef17141a084208c3b187433b418182fe06042db461b8c361c125e7c5c50c152ee619483ca8a4f172429385de8cf32ee433c4bcd8c1a1aac1fa4bcb8b820a742f74bc382962f0c1774bc98bae170414d85ee976f17045db4bc782f600625e2c03503311a1634286758e3219d25e1c06f09412ef61648bbc9783118c5d94bbf859217045dec5ff0c152eee2a285848bc716ec2f146c18e321b025dcc7190df52ede29d85ea976b022c12f4bb38b8215142f546bb8e321aea5d8c5ff057a0afc13681ee84ab097412a8070975f061412181ee975b16ac2ce8b76975708fc0f74ba9869a0f0a5d3c3bb07851b3e37f87010d9d138e2e184e2974b16fc21f83fd082d2e8e0bc817717312e8615e8b9902ee2e7e12081ee841305dc10481ec89370fa424d4b9d87c60c7c1df4b9b954e0dd455142c18bfe0b1c1604b998bfe0b025cbc2cb0c152a9e1c18373154d2e56377864a972713ec28285b69723181436c87010e2505ee0bc817b0b6d2e3e1f18360971b17ec4778b8b87ca0efa5c4c5850b1a08f45c3c3ed00e1126e09f849a8be317042f84b8580d605aa5c1c5fb0bfe21125c0c08900892dfe1cb804496fb1a6438486aa893b239c23688ee89331274036849896f716b42cf8b79859e182a5bbc2cd0c152dd623786050d822dce38c870c96e3090c0f84b6f82fa07b25b6c5bb0bc2135c5b5c6fd0daf1c4436b4b698b5a2d9e2cf860a96cb16ec2e685e296c710142038018855317e413182d5055106c60be823f03612d8624085f7091e10042374849888a111c4244b5f888a111c40941c5834207122efc5bb0bbd) (q (ReplayFast.packedGroup 6 0x2994236899284ff323c31d82a70bfa17ec526846d14920b741df827304fd29460ea806b00da051c09e8a2d025604fc50680630c621c243558cbd086a29441c383f4945b28b4116822f145e10d451c4a2d991e27a44f684351989244e66289128a9710c42a54a0d80da01ac2fe85fb141a2f845268cc91855283621a83d31499264e2fe85fb17bd23ee2fe85fb145e28d45ce846d146118ee627846d13e9051e09c81d5191e04ac31d83d1028e263c4bb8ce9045e018a0a3c14711f604f4493ccc71975244e4f4822f1471051e47d83d10c760754647812b0176051c50689e9147208bc03186330e161a944898c1f1461244e0ea8c8f07a204ac47d863b147227a4117806300da01ac2fe85fb077e334c18c8a2c91f70f4431d899303aa323c09582d3198a018c319870b0ca2199c674813b027e314c4898c0101e6335c00280910126074c49381f719d6303c4a681fd11f5300609f813b03aa323c6004c538bfa17fc41d8c01854e335a489c11503aa323c1e8812b0c7633140318ce9027e04ec31b86ef0cfe18cc38586670ca2264c0778cd7122630046298c8918a207dc0e98cc102e22532628c06d00ca17f42fd8c509913338c21988fa98a7323c6628c7504e60b72600c047022e338c2198926922701ac032812b03aa323c4c983d10c763314031813b027e335c60086330e16199c169806d0bfa17ec6758ce7191233040fb8c53122633941e34cc183a6075c0b889bb1366154c6604ce78036339a675c5af0b4631d406b829099d30f4431d81d5027201b403585fd0bf633741df8cd306322602673c1d5191e0f44095863b198a154603186310e12187c2a6c377008109de2a6855104ed32264a988fb129a314c0b88c8899cb0c641df42d9835e097c13982f505b1300603186370dde19fc31a86f90d3a18cc385866706e20c441ad84eb035606bc0b6827303a6300416c4ce392d6251448e8093022e03ca670c5fd0bfe20ec2368cdf8866259a66ec1d5191e04e466dcc71187e263a66cc553075d335e4a98cd5886627d2662c22d1989334e31a86f90d3a0c3c00b8371197e0d6a668c273035118ee1e8806d0bf601ac2c084eb03aa323c0958cd106ee0fd42fe85fb0d5e1acc37c86830d3a18ec1ad8063061e0c5411683bf13dd25be4b7843314c5334665d813d0276331e219895c997704fc09e8a3498ff31fc1fc4cb9981a288a633c6230d5d152e2a983aa886b17ec6634431845a0a9c003800901f60e9c0ec427f802e06a213bc27f04ee2dca152c09308da153c2a580fb01ea124c1528489086a10c45b94c2b973a295a4c9c9930b1130766158a5507ae296a506ca35029225724c9c99303a9267e3188062932732f42c649619996089c4f441d5827607524adca0d0a022812408c58313191cf62c18a3688d311a41198235139111a64ef823114710f7660e8a5685b717f44f7846d113909f62a983ac84a317f42f985fb0bfe0a9c41d82dd108a11b423584690aa215344e888bb04fa09d45b941d583aa01ac2fd85ff12a209444a981f502ee06d44a6425183aa25441288971037206f44ab858312dd09460ea8951027e25ac1ee8139129217f42fd825112ce11b42a9889e84a3094409c894900da17f42fd8b9d077e2594187831909e62584010837106b61a6c385860f0016024449380d712b5094603585fb0bfe05b40b981f512a507562d785a30176094439e81d505a60a5c13d8231027204ac03681b9036a204461a897912e6328c03e82db12ed20460da81b904f601ac4c982a70cfa267c1858810933f279c651899e83ab094405d806b027e32ec66881b9036a06f45098a010616075239ec13f0e7a0bd412880bb00d632ec0dc81b5037a30f40eac12b00ca01ac6338a01134628dc12f8ca3190e160c65c81f713d2243c51c822b00ea0f840ea46f78e221bdc2cb4cd1817601ac61e4cbb987a28d239ec2f504a202ec09c85af0b460b4c14b873d186a04fc118812b00ca01ac0dc81b5037a282c4d98a6304be328c643858303ee27d448e8a6502e60a9c03a83d517f6074a644c1f703a5311e25283f8986b04fc4c5473d84f60bd439e81390bfa17ec2198983173a32241e3473d9976264c077873d02a2123c40e49938bfe2032128c0bb027201ac2fe85af0b4617ec4ba8c3d027e0a5c4e489d904a220c423689d1173a10cc4e748318bfa17fc65d82d51075094609f89d9188e01ac05d8c3d139204e44ba812b00da17f42fd85ff106226f40fa81f1002e07dc1df89d108da214c12c89c100f6089c12848538bfa214a418c06b017630f44e4813912ea17fc153883100d602ec61e89c9045a04fc4ec8c47029e264c4e0830b1389264e095806500f609440fb81fb03f2241c61a899298cf01ac2fd85ff02da05cc6334ccf89d61602666c9f9194626ea644c13900d606e40da8c8912f1332e116822314013326036806b0bf60f5c1ed8a4d14ca331e289858098bf006c00e890718be24ba1c0c02107020102623c5fd0bf6311a662c23513f1330e03e8062998317f42fd89ad173a10cc4d44cbf89d606aa65ec06d00d617ec281858097c30f845f04cbb8bfa206265ccca313d201b403585fd0bf6321c2c18a390aa628c465bcc43077d300617a81f704bd0f762fe85fb07b20f744b38b9d12c9266e430882e8d031b2c336467d8bf617fc4cd8c0113c5) (ReplayFast.packedGroup 6 0x9443068131054e08b403e8be100c618c431b87090dde1aac33f89bb05b92ff604283ca937717fc2fd85a30bfa2e742d5851f10862f845fe81a1139d18360e889bb0c1a323c4f48bf90b1118364dd860d18e6090411b8ceb939233a60dc8a0098e718340e889bb1472051c2ff807d18e611a4114823305de2704672c301138931ce2fd85ff03ea05dc0f881f717c204c403186310e1218a46394a3997de28e2306c1d113f226f4119860c937726ec672823703a21622672c9bb04421836306863a9377074403e89bb191e18ec60fcc8f06ee2f840988cc5179926ee0e882d308d217ec1288be1026217fc03186310e1218a44dd8c1f03e207d40fb817718e716246588c7319b3006c0264c73920e06d44814c1f83a22f8409882d308d2018c31c86cb0de218ec4de8a4789e615ca4ddc1470bf617fc4fc81f103ea07dc0bb89bb148e007c026892296fb0a5c066828e94c7018c31c86cb0de215ca181c0cd143509460e8846d17c204c403e83030442018c31b86ef0cfe23ec4f782511462091411d874684a309444d9c2390b110946236825114b523ee11b8588860707440a3830300e2022c2c4430388da01f40e88a5b17c204c40a385ff07de0d5c18189ef045e018c31b86ef0cfe26cc47d82f305de29044e88283143529060dc8a1b0602281a4d9c46d14b608bc09882a705ba09cc1288c730b090946098822f04a10c0e23685fb0bfe0c0a0e8c5fd0bf607444d98b9d07ce0efc526830f063229041b88a6307a201f42fd858109d60fd45be8cd2936707444d98a63847a091c66049b383a2051c2ff8c1f136627d4531812f182a28d41798bf90512330650581b913b1298e2fd858109d6074452b81470bfe336451a82f31982298c670c3cf062a334a66cc5fb0b0213ac1e7807d045a018c31986350e161be432886670d3a10c46698a63949a10d428089d9037a298a669c37706b526ce2fd81d11365307e0e88a5707d6293460f8a35147a27d46698cd91829334e2ff814705de0ddc0e88a5700fa334c1118a0b19bb0c045114cd3879e2f32660c27314ae0f3c03e869d0d3e1be437786350c96018c11589d9051232746004c1f83a20fac5268377079e01f40978a3d13ea08b45e6c063179a18c251ec5fb136717fc64789b2921701ec03a890a83a30744123823d044201bc23685fd0bf61d1c5ce83bf06322836098807d07a618340318a3d0c620dfc5e647479912281a0e8ca0d03a2051c2fe85fb0e8e307c2c08cc1173a0efc00b8011063201c41e58053010a163429a853d033233a41bb85ff106533062fd8c1f0b0228342368a3117f216345038503191306e44e84c1f83a2283423683eb07ce29246448ce08e8f11b40a385fb0bfe1d1c2c08c1f197a27a462782ef04aa18342c689e30a06316a60fc1470bf617fc51889ef05de323c0f889d104b206e450347478bf617fc1f38746941b07440a385fd0bf628341168cc108da04c42fd807d07a6018c31887090d56307c2c08cbf149210d428089d1037a296265fc3d300fa2ff61bb8bfc983f11b403e813107a6018c31a86f90d3a18cc38586670ca218c4384861f00d20fac5248377197e074c60f80f3000300040204cbf82da00240b9835b197e274260fc11503ee28b61e3805d006e0f0a506c46d141a32f45168c4e941b17ec2ff874793de0c0e6478a0c83a30744181824919a628d2181ccd3146a0c0c51141d1983e074411082490c1a23ea0e8c5fb19ba17f41f383bf06320f2c0088017197a2e7460f846d0e8e051c2c0807100a60214028858d0a6a14f40cc8ce503a233a647d89a9140a339e0fc8c1699cb313c671c43312a5337660f846d146209241818a1a8e8f1d1c6698a35049233661428a2299a717ec2ff82a713ea323c12189b383ea27640bb81b513651d1e60f874711f609240a3846d0bfa17ec6448cc187ce0efc038831901060f2a3a3c46d183e33043a382210c191d1e2fd846d191217f41f383bf06320f2c0a380710b020214028858d0a7a074607783770c1a07443a34c89946209246444cc1828e17f42fd8cc107ce32f41df89e9063209241e58cc9810601c2660c9ef14620904644c2851435307e23685fb0bfe0a9c60f863b191e090c0fa8177191232f62ff85fb048607d400b85fd07ce0efa644c27713a1307e1538a2d88da051c2fe85fb145a29462fd85ff13de323c1218a0c945b0f9c1df801706320f2c516860d80fa0ddc3064a2d8bf617fc110822700e207d404289e2941b07d44e8817704ef06d44d6414780fa051a0eaca65086625c20a3c1d5027201b403585fd0bf6051c13b8983173a10d466e4277828e0754647812b00da01ac13b813b027a04fc5168a0d00c618cc31b870b0dde194433386a50d9232ec21a85fb0bfa32ec5ce8cbd1912307c04980fb054e2942644c971191228e265ec5fd0be617ec45c89e9189e254c4fa89f9054a227a65dc96513da28bc644c093054e03ea07bc0f501ee024c153895c9857000c0204c1f92ba259c2188cd897bf0ea46274b83973a294613e8a30917717f42ff827f854e20ea13bc14703aa323c095806d00d617f42fd813b027a04fc47d8a2d0c76283415380630c6618dc38586ef0ca2199c352867f14a209fc5ce8bdf180209dc235c09301e509de15385f3090a152c52b88bb08d62e0c13b82dc980325ac236896697bf))) (q (ReplayFast.packedGroup 6 0x8b403149b78bf617fc0f8890f84b601c231cc12f0462018c31981bd036a1c2c52c89b70ca2199c2188ca313ed09f621580f10bfa17ec03783cd0c7228d45178131173a0fac51884691472018c31886330e121c2c31486a50752000c487827d13d1243e2fd85ff18e607c44ea890e934717ec2fe8b9d01e2001c07a81b5022a268c39ecc85078d18e61e6842b01e217f42fd85ff025e28f423480630c661c2c352873d173a18e413f8c53875233946274639885603c451e83cd025e11a40318c0d0e7a314c1b586390d961bc4187836509d615ca606c6330e16199c328812f132633342188c0c98a718c438486ab079a0fd2606c6330e161a941e680f10752264a39ec0f10bfa17fc4e7883b054e1cf251ec12f079a01bc2fd85ff07ce0fac52489cf0462018c31886330e121c2c31486510cce1a941d480030862245e4f68c7303e2245c4eac1f7009926a609784310e7b27b40da8ca3135110ae07885fd0b56168c1ab842b19ee147c39e89c913aa28e239ec357085633dc23483d1025e32fa215c35701e217f42d585a30856272439e8a390a3e2756279889c8e7b0f4407883e714620c544a68ce109e21cf24a6c69b125f1c2c35283a888570ddc1e8812f085611a403186310c6a1c2437c861f0d3a2534063804100060074669894709e624ba4a6c06f01e2314c51e8ca3086625340da8950885704bc1e88c0d00c608c44ec84330856254406789d4981b0f9c1bb83d106ae03c401f85fd0c6618d438586f90ca21a744ad8cd30b0625bc0678c0c99cb31cc1e34c0d874221aa4b7c96f09e22764219895092b704bc0788007062a03ec1538a5081e301f407848458bf609242c0858d0a4214044ad81d18372273a078c1d10bfa051c07884a285bb0a2417941a38bfa17ec1df40f183a20fb42c4814700de17fc16e81d107d233c40e883ed0b120b740e883e5034603c45188c0d143503c607882dd03a20fb451c8d050bf617fc420c553108903c61e682dd03a20fb451c8d05045e03c4031865f8c621c2435589ac83470b740e88d0507ca01bc0a385ff0346197c51882ef0602286a32fc1d107da168c1f485ab0a3e0b7451c806f028e17ec2ff8553108213cc67241a385ba07441f68a391a0a08bc1f283cd00de051c2ff80f100c618d437c869d0cbe33bc0b984f319c2068c6768a309a0b07441f6858905ba07441f28d051a0e31cc5fc89e89a0f0b745fc890e9a0b011c1e3462b8036012c315870b0d5a26b216ec07d05b933ee13d8553101533e611c807099ef16ac2d185fb19ed33d61238cfa85bb17f40e8814717fe0b7263fc37f07e52ff62fe85fb077e0c6411c8bfd00e10b760e881470bfa0b741e684a2886b091c21a454b8b56168c2fd823d0b0230c467a42dd85ba08b409781d1028e17f403186330e16194433386a518fe34142a58cf89a0b31fc0e881470bfa340e67f84a29a0306e40de895a99ff0fa41f68a548a9704bc2a54cfb98ba160267bc23d0b0233d62c1851a98ff0b74116812f00c618c438486ab135a074216ec1d105ba17f40a38bfe85bb07440a3891d19ee33d411a812f03a2051c2fe80630c621c2435582dd191e33ec4d6c5fd135926ee0a38c24935b0ddc63f42dd99ea08d409781d119fa0b744d689ba99f30bb452449bb83a226ec0a385fd05da273a4ddc1470bfa0bb44dd49ad846a04bc3a381470bfa240c4e089ad00de128a4d6c5fb0bfe07d40bb8c569207018c31a86f90d3a33e216ec06303a2051c2fd85ff046e328c63981f103ea07dc0b682dd186218c4384862919b2245a16ec0630c661c2c30786310e1218a4481801f036a2744483831505b9240e319870b0c1e18c43848629135a240c18a801b05bb0b740244cfd846a04bc03186350df21a740a385fd13de26f467c8cfb85da27b267cc4f319c133d60e8891d19e933de6188c1c99eb27e464789df199a06e45074ccd93f2323c4ef81b5199933ce1138231138133762fd82430b0214042c64cb9939e26ee0dc8a04923b17f40a382508c1b17f4128c3ed094507460e882510c1a247466e8a35137632e266ec07d025e17ec2fe8b9d19e6299452683df045e2f3248ec25113ea323c4ec8cdd123933ce2fd85fd173a0ddc5264cdd846e28f2306c07d0c1932c6279884098e708dc658460d83a2094452b860d146a31cc65cc9d919721622639c251137724740a385ff04763374177460d83a2094453283db025e08d403186330e16194433386a50c1a323c2a589f48c1b07441288a6507b604bc11a80630c661c2c33389d90c1a27d42a982a702e60762306c25113b2074453283db025e08d4031860d123b06e4505460d8c621c2431482510bf617fc11b8cb103e224740fb8cd885bb03b4005425180fa07442c481d117c204c4306825113760b7451c822f0bf617f45ce8c73197f018c31887090d56291e1bb83f485bb04c415389b300fa08b45f080630c721b2c37886370dde19fc65f82dd04e6291c2b94cbf97c217ec2fe8b9d141a2952523c4eb035d283603186310e121aac65f49bb84a226ec2fe85fb00de0efc18c8b9d044228324ddc07d03a216240e88be10c1a26ec51c85fb0bfa09445ce8131045e018c5238cee99e328bc17783011431291e5238c7299df051c2ff8ce5939233941774a478c721b2c378822f148d33b613982f298e72fe451749bb83a2) (q (ReplayFast.packedGroup 6 0x183c1f583e70be6000463881470bfa17fc4c189cf1492044c0b983a7011a025c005801d127d17ce00083ed075e17ca34cc98514ae2f9c66f4431847a051c2188c8f0d321b260458cf88d3300044bb8be712a60fb41f589f50866152a33ec6990c3d0f7600081470bfa17ec2ff897f07ba27a2218c07d047a00040a385fb086233dc2c083570a0226dc62789bd13ee0f3c1188387186218661d78bcc886301f411e800107da0fac218854b075e08c42f9c3cd197d152e00081470bfa17ec2ff898307ba27b2218c001028e17f42fd85ff12ea26f41eecc2302250ebe099813712d62f9c4c542d98c323382000c07d00010a16418885284fb2e7428f42779836277a000c00107a20f541e783dd123a264a07bc2a704f62012078c5fd0bf63082000c0f70b12000407b81470bfe03c412482f304ee0b7414182d884ef03dc13b83af108909de50283eb086a2112078c00101ee03c41428277191e0b744b083ed07ce0fac2a58a49145e09f44f6427780020a1421880f10bfa17fc13f80f700020a141d7827719ba32e21d7c3eb03a10a1607b80f10bfa17fc50283eb19ba329c41d400181ee1624142837701ee03c42fe85fb000209242c0858d0a7a21aa000c0f7050a0b740a385fd0be6000216ec5fb19e900061bb80f705ba332c03186310c661c24385861f0ca20ebc00082a7086306e44e4400181e200021d7c0f71996018c319870b0ca218c4384861f039603c4653800085bb03dc16e83af19e608944e443af85ba0a142fd806304ee32f41218ccf08610b7607b8a0113c632f448b428581ee1624142806f028e17fc1f683af0a960b7460a43af87ce0fb41428c8f00de03dc0a385ff0cfa0bbc17982f505060a2466b83af04461a921d7c0f70d4a288c1d78cde8d4b282c21989568cfb0ddc07b86c907ce0a1464780f701e227a44f189ef044e18e2142c0f70b1203dc1f6828502623302142c3ed01ee330407b867d03960a1462d822b13810a1633e814700de17fc45c82ef05ea0f9c07b8285075e29044e843af80c618d437c869d0c661c2c35280f1062a33841d784eb1832073c152428580de27f4219828512ad19f62ff806f117203dc2fd867f03ea05dc497867d044a315a33ec06f01ee19f2497c5fb00de17fc0a382ef05ea19fc0f881f707ce018c31a86f90d3a24bc60c84eb037233844e8492f80de19f64e081b50cf922e61f380f7117233ac48bc0f701e233cc528863980c60c5431c48b986ee03dc364cccb179919fe4f18277837226f207bc14704ee03dc1e683d107aa0f3c4c9843517fa292231cc92f0c6517ce251854a81ef09dc11c80f70927051c5ef40f797f203da16cc3eb14310a962fe85ff107503de16c80f7025e152c1f48a2e81ef0b6413b8c8f01ee244c07885fd0bf6018c319870b0d4a0a944f48a2f170628e2152c277191e03dc48980630c6e1bbc36486330e16194416c80f10bfa17fc60682a504fe27d41f489ec854b323c2fe85f30bf617fc41d889f09260a9c2538c4f11720a944f980cf12a50b6613b814705b204bc096863912b90b6613b8c8f01ee244c0788063122e18cc38586a505b228d41f28a310cbf0c541d442d984ee323c07b891300c618dc377867f0c6a1be434e86330e16199c328891700d208e4078865f054e03ec003800519a6074c27581f705b1197e647865f13e9245e07b8277028e245c66386398c72284a48bcc1f04ed18e61438c7d0026031207bc277191e03c41f683e707d6152c07b8a2f13da2924116827d80c618cc38586510cce1a9413e454b825e04c451a40f781ee09dc64789e7142603c445d40f787ce0fb403482770472323c07b80630afa06bc143854b19c608b466340f784ee0ddc11c8c8f01e2051c31886330c6a10c4384870b0df213ac35586510c9206bc139828707f21294185816b022a327407b89528a9728d411689f4886318d437c869d0c661c2c3288ce119a6256c518427797f209da13ec431075109de13e8277079a26ea13bc277139209f40a385fd094603c41f483ed07ca28bc51c8a3109e60c544a68ce088571c2c352427784fa051c13b83cd07a20f541e7854b132509de13e81470bfa09dc25143ad846e01c213bc12f04fa0fa41f6846900c618c438486ab04ee26b44e74277825e018c319870b0d4a18c4384862907ca0fa403780f10bf617fc13b837719fe29241d683a90aa6000c48b4277825e018c319870b0d4a199c32883ed07d20f940788277149226a41d44277825e018c319870b0ca218c4384861f01e22f9409780630c6a1be434e8ccd19fa13cc6518ce104ed09f607885fd0bf610ac13e83dd0c7228d44e48a2f02622e745188a3708d2018c319870b0ca21a944d183a8946f051c11e8583136e28dc4f4838704562f321eec5fd0bf60f4c1e783dc8c7309f421580f1028e18e42348a5914792f7e045807094b317ec2fe8b9d025e018c07885ff14b22f7c13f86330e161a940788c5297bf0dac187836094b318cc38586510c621c2430f812f01e229645ef8be5854e000600080fa97bf18cc38586a501e2051c4ea8bde94b318c4384861f185528f62fe85ff10760a9c4f689d5846e26da31cc0f1028e17f42fd85ff19ee08f45ce8583136e18e44ea827f1379275609780f10462018c319870b0d4a2f341c383a914b118e609780030c72276c1c389bd17ca) (ReplayFast.packedGroup 6 0x10c41e78c6303ee17f42ff8147022602345fa81150d922f9c03186310c6a1c2437c86290c9215440dc8c5f0092241c1058c568aa3255c42989c0886318644dd861083ab0b641d38c710c2e323c2f98be70d9222e42f985fd0bfe051c0898097198a0d5c60e81d50862250400e85508863331403186310e12187c63885fd0bfe051c089809717ea0454218862b0aa620c20eac5f317ce31c43a3881119aa154c0ea4811908a25c23a3c9670d4b10cc52b464b940e278c2a98a0e8c2f0b641d3854d0c2e09dc4084617874e0b64234854d0bfa17fc0a38113011a004c5f386c907ba128c16c8469074e15345f386c90bfa17fc0a38113002602341ee864b074e15345f381b90d490f762fd85ff00de07d430b42d9874e0f7416e83a707ba0b642a681470bfa17fc08980150e8e27044e783690a02070c4ed4747874e0f7416c854d028e17f42ff8113002a06e41d38a051a020da22a6c00107bf25d400081b912f10b661ee83a705ba0f741ef8811074e1b2416c82430a9a1d1a408c001028e17f425183ae8d93051c604890a8a9b0c541eb8cf3028e2f9c03186330e16183c33f854d0c9731144a8454d8bfa17fc0a38113012e02340b9800b003a06e449a42d98bfa051c2fd858100e213ac03984a319e600041d7874707ae0b621efc3dd000226141d3800112f2051c2fe84a300020f5c113807b075e32fa1eec3a70002051c2fe85fb0bfe01bc1e683ed07d601f41d783dd17ce044c009808d03ea152c1ef8a0512ca018c31a86f90c9206e405e8cd1139d0f7e1d385ff00de17ec2fe814707ba044c00981f50a96025c00083ed075e0f7c0d584eb122d152e665896113c510c603e8933003a15321efc3cd074e33cc00083ed075e01f465f43dd80020fb41d7807d07d60f344bc8983044e32fa1d3c00118e2051c2fe85fb0bfe0e9c1ef897f18da28e4089893d002a0f74117855314622e741df8a2f079a0f9403e8a3506ee04d463b43dd87be0f7411b89e887bf051c21886c9086200040a385fd0bf617fc1ef854b173a0efc4c180150225152e1ef83a708d210c40a385fd0b5e168c2a58be717be0a5c25182370bfe2f9c0008c71075e184430c8c4f13a2259c13d880d039e094c3bc46198bfa17fc0a38113011a2f9c63883db0aa626f44a9827b017a192c377863700c601d460489088c2300041d785fd0bfe051c089808d17ce299447f8be10c961bbc31b861100c5152e0a389d50be50f7e21881470bfa128c1d38469086200040a385fd0bf60ebc2a583a5077e0054187831917a626044c78c3706e20f7c1ad869d0df218d4661461180ea20c22a5c3a706ae307400083af08d210c463881470bfa16bc2d185ff00fa18445f3811317be0a5c04682370a96204403186350df2192447f84331825184603e8357183a00044c78975120626122f9c00119b5152e2d185ab06ae147c34c85f288630f3403783a70002051c2fe85fb0bfe01f4218854b075e24746478cc50c322f9c0898013011a06ac4918b9d12ca018c63e863504e61842491c3ef0a12161248ec0010862152c1d783a708d224722a5c06f18e2051c67f8c3107ca152c2a98a48923b01f41e6806f028e17f42fd85ff0c322f9c0898013011a07d430b8b9d139e259413d86148c2f0f34638861700c618d437c864911fe154c4e8885312cd23fe4b8885313bd185e1e689bd12a609ec03186171899186603e83cd00de000463885fd0bf617fc4c1898f173a30fc6518c7303e225cc47f81f700c6007c617804c886301bc1d38c71028e17f42fd85ff08622f9c0898013012e07d46628277035613ac30c83e51172245e1bb807d079a0b644a0801d18ed18661d38619086109de2ff806f0bf617f40a38113002607d40468be718e216bc2d182970c320f9413b88b9826625c44b388458aa6254a13bccc500fa0f3463888450d32018c31a86f90c9209dc279897110a709ec05e484586ae168c2d5851f00fa0f3416c89d10927124c4b346198bfe01bc2fd85fd028e044c00981f5198a0ddc03e83cd00021862418cc09124520461ab85a30b56147c53289d912d613cc249469993f213cc4de45f3937a254c249c27b104510c61bb807d079a0004638898f046a10c46478c3f07ca1862218c001131e0d5c63885fd0b56168c28f897509e6124c61f83e508622272249c001194606d44b944318002263c11a807d079a0ebc506898a874f051c11e8431092617cc2498583074e00040a385af0b460954142829717ce25d40de898c8be7051c3644493892600041f683af07d60f3403e823d028e17f42ff854b130608b45f3811300c6259404686350df2192405e85f304f6273a249c00107da0f9c34c8493191e00041f683af079a01f411e81470bfa17fc4088be70226004c0d584eb05b208b466b48118926323c00083ed075e0f3403e8977045a32fa249c00107da0f9c34c800107da0ebc1e6823d028e17f42fd85ff09262f9c089801303ea204411682311379204603e82d90b0625ba249c00107da0ebc1e6807d12ea08c416c84f110210e9e11e8147074e10c65ef800118da0fb41f58a35086628ba1d3c07d074e08f424943a780020fb41d783eb079a10c411680630c6a1be432483a7197e17ce00081470bfa17fc4c18be702262594009808d017a09cc63e43a7886208b400083ed075e0f3403186330e16)))) (q (q (ReplayFast.packedGroup 6 0x446a849d117503de30385fb0bfe300c0f840f181e2162400080f705120b6a07bc60701e217ec07b82430bfe07c40fa8177043e020c0368581028e0c0c18042898c0e03c42fd80f7048617fc0f881f502ee087c041807107da0a941d380e100920a221d3c5ff048617ec0fa81770603000462588d0828f003c000830111b103de2fd814700da01ac2c0806501e204ec09f83c7074e0c0c07b43a780ca000446a89e3137a0e9c0dd89f6874f00b41794303805a0c062c682f38a7a01120a3c001028e0b6e47380e114350b6630380e106190a9600088d9054a282a031c63700c5051e078814705b203844e242d981e2051c3068cf3025e0f1c16c82a702e60a941e78087141601fc03186330e16194433381d303ee30b46078115128a024407942d993ea0a9623680e10513181c2d785a3051e0c34142414799e604bc00088d111aa236403f83cf054e05cc03186330e16194433381d303ee07ec0fc88bf119a00d4607808311820174048811501e503c6000814701e2232461a813b01c62524216898881e303c413fc0010511057e2a9899a81e3051c09f85af0b4609fc14b80f1028e01b400083c702be0a1424e83c3071a322a0afc14f04b23142078c14701e228bc09d892681e3168c0a3806d19ee16ac28f85af01e2274452d8c3b02760a5c24940f1828e04fc0a3806d19ee057c67280f084ff04ec0a340f181e227d213bc3910089051e672814683ab32bc02641478002051c0ea8cdb04ee09fc14485af0b460a5c2ff82a7054a27444b3827b10190a9615383570b5e168c14b85fd0bf617fc15282db05b220e4408855304f6277a16cc357054a17f425182d885b70fa445d82d988da300413d89d8854b0a9c2fe85fb0bfe2014405846d0aa6340c532427f800209fc144c8df01c2284a13fc5a303aa16ac28f827719b616bc0a382970bfe0a9c13f89d112ce296c61d827b101109fe13b81d519b616bc2d18147052e057c61282a704fe0a242d185ab0a3e17ec2ff82a513be154c43089c5061620ba152c5fb0bfe09ec4b28971102232c2144c0690b4616ac28f85fb0bfe202c404855313be295427883c70786299c0168b7e84ff00042fd85ff11a2231467d88f684ef075466d85af0b46051c14b85fd13d226f44a9827b04ee0d5c17685fd0c76206213bc5ab0b4627b428f8699104507560a38001047a0754464808904ee252416c89830866262a0eac14703aa09fc1f58c31047a03dc044807084ff0b6407b827f145e331c51a427f85b20a9c1528c0104fe1a94524427f980211b4526842f01c6297207bc5af0b460a5c00085fd0bfe234446288df093a03da0eac23d0002235404481d504ef0fac03841d592a60b6462c4147828e075466d80cb04ed057e15385fb0bfe21040af8a6484ef00042fe85ab0b4617ec2ff88d111be239c47b82a70aa620e424e8c310a3e32c447241d5847a022c038800103aa032c46441d587da000418181d5019623ba0eac147019611b400085fd0bfe09fc46f415f854e11b415241478002032c46a40f18b56168c4f6851f0d320b6a024c46d144500060248bf9000207540784001809203c40a38c8f06020e9c6048c050002305c5f88996800303c402483a70b12051c180824517ea17fc17782f302be01c41f682890002255c09a8a0a81e301240a385fd0bf617fc078827717ce044c00a83bf00de30f216cc3ed19ed000600082d9074e075216cc001028e17f42fd85ff04ee044c00a83bf00de0b62000c07d009203c40a385ff048a0bbc64783d90002056c5fa4001809200044bb822319050f6602480f1028e17fc12282ef0bfa0c045fa8113011a057c03883cd00c601240a385ff048a0bcc13986350df2192405e8049028e17fc12282f30506000463543a797f20122180c04901e2051c2ff824505e60a0c000897c81e331c4078804904ee0b6412082490c962fbc33f855319110b665f38c3d009109de2a680f1809200040a385af0b4617fc11d82ef05e60c046348292809300040a385fd0bf617fc1d3804912fe31b408986c9002600540788a31173a0efc517806f079a0f9c1f281f5122628d409a8cbe81e300040248c6d12fe17f42ff81470226023400983a70d9231c407889c9191e27a42a585531472091c16c8277026a28d416ec3ed05b909de13b806285b30f341eb8435145d09de31a86f90c92334405e40f180920e9c6744049874e012407881d58b1207461f382dc81e30e9c2fd85fd00922e741d281d503a203c20eac3a7009207542fd85fd028e17fc2a68113002a09dc1df41d58002051c1f381a3002a2f4c1ef404998e20b640248c8f0be62f9c45c82d90092323c2f985fd0bfe051c0898097011a005400983a70d922f9c66281d507b229244b38941003a0f7403183cd17c2128c52b43dd8c6218d438486f90c3e192402080bd06d609cc21843d985b2012464785f30bfa17fc0a38113012e023400a8013074e1b245f38c710c9633140ea83dd00c60f341ec83db17d10f766388c8f0c6218d438486f90c3e19241ee855313da24cc626801d04e601041b58431835201bc1b043dd8c621c2430f894714aa007402081c306d6299c2848364809307541d38001028e17f42a68be7009204cc1d782ed12c901261d381d500923224078404985b211a41d3854d17ce1b242fe85ff028e044c009808d07ba) (q (ReplayFast.packedGroup 6 0x24d61a6842692670d1c214492f811612b409f8b88924f18ac32a855a92470d34273491d83ca0b0248bc48d08f5244e25c855e921f0eec23c490b820611ea484c4bd0031241e2b5855a9207090417748ff816e109a47bc4bd09760062479c44b11df2ee420b48eb880611e2473c253121d2396163860a88e7120c23946898d120be246fc45709592376059842291b3110445c48d583ca1582468c4b909c9233663c85de9193079415d48c584b21622460c459176522fe0bb81ee91771bfc37448b998f2178a362c4710d8a1bfc2f148618966156a239c3ff08e5214e12082b718c92116006819490830c5c1c483608cfb12fc2af437180420dc41ad867d008120de0a0809d021520c6044882f80622dfa0cec5b702f6006425d819c8e2701e4013804c8143042c08780a108f10b6e26382da8a17005404c809b06d2142c28785b68647006c389432186460c842db43098612182a415c23b01160c1412f48119746066a406c3d507a22d345a2850107160d8a183c3070c151c5600d837f0e29202e1c288098082189c32483f8900b1a1417b477d822e012a3a3c4b909c51c3e17782f105921c3a38cc4810c251c5e11e825e8e2b1a9402047138c52012a002c2a7045a053c33280f3000a0762079c2a7025e03ca388c2130c151c3e1338b988e170b8c03846f582961bd2384c57900e11c0618d83548df30fa41b446f584922e1a379c3e906cd1bc61f483608ddf005c0cd46ed8a020da2375c06700ca0bba371c2150c151b862e0860a8db7104c054429583ee0a522b8c6370ae11b6618b83688da70a8c07946d182f60672365c3eb062e0d8a354c07b070a1aa2364c31707160d52363c0350106085435fc12500b91ae612482f0863b0c5c1aa431b863a0c6c2db46b3826219fa354c3d507e91a963108c3900950a5608a805c851b0a342d482948d4701fc523469d80fa31fa34cc52117351a5e2ff8ba08d230f44669468d870a2a9a345c5fd1719156e2fa855a8ab317d42ac45578bea155a237c5f708dd13662de84d889b716f426d44198b7e10622f0c5bb0bc111ce2fb8472855b17e415642ab8bf20aaa2f2c5bb0bc9105e2df841689bb16f426e44d58b7a135226bc5bd09ad1a0e38086d88c631c44318466f8e2219ba32cc7110cb1190637c86408cff1c244cf46738e121bb2336c7090d4519ae346868a8cc71a3433146698da61b42333c6d30d8d196e36986b88caf1b4c32d46558de61baa328c6f30dc5193e37986da8b2f1c642cb464b8e321b82324c6830d6518ee34186968c6f1b2c37842658dde099231ac6ef0d7d183e385860e8c671c2c34846058e2e1812318c70f0c0918ae38a86048c271c4c30245978dea165a132c67304c9002e309800a8c1f183c00546198126302a238c5f708e113962e184e48ac317ec2b042bd8bfe0af22f5c5c10bd5108e2e2842288f717f423d45658bf6159223ec5fd08f911fe2fe847e88f317f423c44e98b8613a2273c5c309cd10a62e28428884b171421244218b8a1082213c5c5084d158e2fd85628acf17ec2b3455f8bf6157a2f6c5c10bd917be2e085ee858717fc16142bf8bfe0afa15dc5ff0575185e1d28146875f04bc1d7461180023122306c5d5176d17ce18f8b8e8b4700bc5c0459b800223da2a8c00111dd153600088ea893b000447344938002239221ac00111b110c600088d487bf000446843dd800223321edc00111810d7e00088be8607000446443018002237a16ec00111e50b6e262801885b31aac1fb4285827e128a13fc13f0941057e3358654829f1c24327414797f20126024813918120f1a078c00111b9012613f804914260c04024c3dd009203c42d785a3028e053c07080cb05220a140af8a2a850b091c2d785a3052231740d7414f828e012416c414787ba0a9c02480f1191e000430385fd0bfe23642c4814f050a20ac127877d042e05d40a3428580020b7424e414f81e2051c0078c8f078e020c00088d90c0e17f42ff8247028e05d4466821703f201743be814f170e12720a3c24718ba06aa024c0f1191e16bc2d1804912260f740a380cb01c20a44515828502bf057c50d428581e2323c024891307ba051c0708a1b01e20124647891307ba051c2d785a30c0e0b6c142821d005a032c04580e1052231f40b68239035e01140a98cf9079a0d7c2a64285811608e42d785a304be0a14185800f086a31f20a3c2a7191e00044738147027e30c44728315000223dc2a983db011608e41ef825f03ee075c33686cb0d520eaa16dc0e109250a16185808b047216bc2d180cb0522054c0d782f3192233e2024c00105b603c42c18303011608e42d785a3079e0f7421883c7019603841488c7d035e05b42a68285192201c409f80488a9b0384116812f01e2323c2fe816702b6126461681f7193619b436586570d52012432f8cba8a9704ec03844938b5e168c63a843581960a42218c303079e000447283c7062a0c0c00088e50b0623cc1ba82a7045a022c11c859b0bfa16ac2fd85ff07be097c64381f7119a13940b88c9b0cd21be434e835b09d616041f6849d0a4a20da1efc001061623721eec0f10002323c46a80e113cd0f660ba819a874f019403484a286070fac21a40f181e209fe4be800101c22322078c0f104fd0c0600080e111bd0a961218580851300bc022415f8bf617fc153815e828f) (ReplayFast.packedGroup 6 0x5aa346c6990d19310e62587ce8d9b1fb43668802987f03f46218c3e98ff072c1d287df1002072c63f4c4398860efa61fcc5903c203f41df8011033630fc163821f00a60b1c2ff860b140e323a650c07f1799310e1038c42993f15a442a4c9b8022066a61fc0fd077e005461f4c7398e62002171c2c703ba09645bd83bf002a004461f82e31936087a64ec4ff0549326e12c81e118b2066a171c25916f617fc0298071172e0b8c647c5a10d4d30fe09c810c96f70f9c2c440fd987e2dec1db83b3191e016c167810101fa326c0fa8019046e087c01e8ae28dd31ba42ad4c9b82ee239c10f4c8f82062dee5bd847a991314fc2724c8382ee139a63fc5bf18e7312c3fd4c53865a2e9261fcc3f18e611ec2cf85fd0c16081410683b3076e314a63cc39306a9314e62c83cb0b12314c1218355001e07d2477c5bf0c0a196c4774c7388f6167c2fe88e498df00f41e54c6d868a0f2a635c68916c931a61a88c658326139a62fc54106860e7a627c01900a6313a62dc35107951f7e3ed87df189316f46254c3f9892316c61f4c5d8486161a62dc06700ca07d4009810a98b316242c682430a6a160261fc3b3187d315e09c816a98a716342c48c518a7a0a9261fcc3b046e30fa624cc4907660edc163810903c2313400c8c4f879600f412d821e98930ecc0298c48989b07740838070924f1f6c3ef87b70b7a249a625c5f5124f15a44934c49840e30fa493c4b3124d311663c85e4987f16241218c3a987b04e40854c3b827201c261bc2430b1130d62e687a898631fe42b487fe8f6f17e42fa87b6985f0a8450e4c2d8bea2002612c445117128e62ff8a38981300a46044a1b8a46286a349c3130d2527e629489f88a170fac28546a387aa1a8a5d7c5b3175d2ff60458bfc8873172c21c4b8d804a2e32506c5691419308e03c804a935b08ec4d6471580f21c52610c22d19352f9600d8ca0976f0f3c5f2449f828a127a157c145055d136e2b484da8d73052c35c4277811209da345c07519b10006000868a822317f42ff8111002a17ec087806d077e050c024424189fa2eda104c241041128be0168a2e96df08fc5b74c1f820611f260ec103183711ec2da8b9898330fb41218070982b0fa44204c1388a612b25f6c10317d93036292818b0ada25d2605c239035d302620980aa9807004c006819a975f0af416182c7175d30060d7824713651afe04186be97fb0c2c0b54bf582ea06b25f8c039017110e622083fd08712d362ec84b70a291a665a686988d1b2d343468aa8969b0ddc5a64bef82ee06625f6c40308f525be0a2896e83ab01e41ea81d497d316dc18d8be7898600625f2c31307512eae2808a46973705f45d54a5d94ba06e45cd449f87ca11dc24f4be1898a0ee42af4bdf8e36062c3984bd383ca085a5dbc5a50b3a16ac2d88181176708e40d54ba3806e017250dc5c90962286c2f04ba187f6105a4e4c48307fe105a157c4770219082615782088d03065427341d383a61a044e4454d8a9a182a5cdc1b515d52e3e2d88426971b07fc0264b87896e138a5c1c7030bc92e06164810c957729ac1bb8aba96ff172c2f14b5d86fe28ea5adcce70861185e30b849c96b30db45464aa395460dfc5ac4b4d870a0e1c5ad4b45896615a426b4b03896e139228ec4b109a9146628e85a50a312ba61dd855e95c7016c1e54ac3954a2a3a555c25f0b192a9e0108041066218cc31049f78ada27da552c37706fe2cfa14dc5d7053617b2544ca8916ba0e1c5524a8986ee0dd45554a6787fa105a532c42f15850dc6188837094bb2b8c0df8b0294b706cc0da8a8894b30b344ab4a578bfe239252ac2cf00b6087a528c1b9036a2ba2526c4b70a3529262d885b5030d1a9e16382bc8d270f3c1d4832f0d261a9a523c3eb06c5290603480670b0128f60c081a89473017451bc2c90c1528d609a8c6e94630c9c2db4a2f81020112515c6890bc9288e31586550aad25de162897694371bf436b84d4943317fc162860a941f17242ef445988b219da506c32d141712cc26a4a07827a2602502c3bb079114e625b8538940312e40ef856086970b3c02d821a86730ce41a5801893fb2bfc5868553162927e60d08b128a7314e427149f7831613724c1c983095127d623085ee93e7196c20b49ef8aee161a4f6c453084127a62e1860a93cf12cc26b49e389f216da4efc6550ab1276e2fc863093b3006c0208c9f19b125264a4841693ab16ec2ef86fd0dae18c42c984d693a308fc0be81aa87030e045f680bc939f060c0c285b68d9b2d84222848f0d861b3425449c9844631ba4e0c175035526f6045830b04bd26ee0e18b12936f050c15b810a935b022c4d4c13d00e1268e045899f827e01c24cdc3eb06cd265e11b8203132705dc0f6498f96d6178226dc4b309b526362dd8c7916c9262e00d804a88d704b423549898476097a4c2cc6707e9260e33486048db700a436d4981848201c24bfc03d003125f62ec85b684af095c165897980a6086a4adc3e312b525de16f8267057525d625884d692e7192c36a49718bae14fc2f6496f812e042a4b5c3410851259e2d884e292cb100c33b496184820bc24aec4030841256e18f836292af17f430546e98d061ba24a9c5ab0c1525462f585a509c9253629f88d09293196c30249478806108a4a2c403084d25062fd860a927f1504271493d8806))) (q (q (ReplayFast.packedGroup 6 0x6a428f400b8016200207ec4bd1905002e07e800b0b822ef439b40fd833a03f42e18ccd0fbd03f607e8265001606745d085f50b7e1dcc39b87ed02c6120c3e386310d0e324a07ec2650016067407e848302ba1d4a07ec265058e067407e82bf095a2b8c02d8319187e08742c2803d18f109960ce82650b86148c3efca19189d1d362b586048a470994005819d0fbe148c24188f30e991f7e24385228b930ffc4a4452391e60afa195c18b16d90996195800b033a0e9423985f50b7e1cdc5d087fb0fda200c1648c490fbe1c340e582670d820992239c483090e2262195c00b033a1cdc3fd87ed10061fd424183ff00b631fa005c00b10010bd62a285f0839b020c02e400b891604540ce800b057e073417a85f50b7e0e9466242f5833a002c2458115057e1fec19383bf07ce335440141cd8ad62e843b883270a7e06361df83e70b09002e2458115033a0e9400582f5058a0afc076818d096617d42df8c4b19be072c0e64265991e2e620e6c5bf0e1a1b043f687a907fe11cc2e68b7301d609845cc418d833a122c08a82bf01da17d42df8b9d0c261bfc3fd8327077e0f9c2c28b4d0a4215043fe87d5089a283a076c56b0ee5002e2fa848b022a16fc0ce82a3074a31842b482bf1446184c2b78683141a002c66b87d480171dcc24585bf189607342b485f50e1a1b04309868309661fb43fe83ff08e617242918cdb16e603b46698a0b04ca0634195800a98c3122c08a819d057e1fec627c3270d020efa60ec4b10b9231825d0c56916d315ac3b64a078b921e92484c4e909ca0d44484419d833a1f8a4b8cc4f05f923be2228882889332a42c641a7996a16320cec1a7033a1cda0d3c2c90766040c60e847b0b6a281a0cecb69194e11241d984ad0bfe16e40ce81a68cb7099c2ec8292834f30b421d848b0b7e1dcc40087d50ad6184c37f846101ca05940678155100601c45b285270f521ff413385d9034e0a4a224c5ff16d2196c2dc8ca7033a0ecc1d284488b2b0a744b84449985a122c08a85bf0ee6200c3fa88010faa14fc2b584490c5619542c2858d0ade08f42ab85810b2a1ffc64288ee8cb717fc5b485b9194e06742458c2d0b8616fc2ff87730fea20043ea856b0896181430987df0cb61bfc13385270ffa12dc29a85d909c616dc1948ba0833b0d0c2a084e30b66170c1a185410796138c27485b10b4a00d40ce49498b7e252266ec5d719b9333e2ff8cce8eb3121c3ac4a07857a05645034ca7994e17fc66787369177218445d8b648fbf16fc3d487f50b9a121c3ef4ca796d220046168ca699bf16fc62581cb12ee1f1a506c52d1419329e1d287fb194e15a424585bf198b288c309856f0d0625e42df8cd3141a062c3b88bbb0ec9329e2b4848b0b7e288c309856f0d06329c2c285210a7a28343ea4ca78b7e122c2b486130dfe15bc66287f5095a161421d8ca6998b16fc24586130dfe112c66287fc99bb0a742f64cdb8ba216f42918c7a99b315bc2c44cd78a7a161260ec2c9183928c61928a3099ab14fc2c24b4d8a6a1ffc28c858b169a31d2193c01700220c9a340c06f00d21a02667c2c902062d9c23d4c4f84961632626c3e700e1306e162826705be0af2340c25f16f50c9e19383190d012da61d982c716d2306c0838cce8e97221c244874a96d30b1c2dc83b703c2313c1d98b69189a11ea662c523141d25e629085848fff12dc29a84e48b73102c084847a87431fe462487fe85f70e6c01883a085a70f9c2c042bf999a03f46628cd5058e295c15f85b90b420aec169897907ce16241258801185a1f1c17d87fb0d0e15a431842bf827204f415f4cd5858e17fc12c821704362dec37183bf0b42005416082bb02860432666c5c314ad331607e83b3058e306c0838109076e239c662821702f23332669c5f5096615a4668cb9109ad333e1638a570b4233364bc82ba99970394149497991ce25e4663c2490b113316473801900b2086a511c5f5096615a4511497991ce25e40384cc380d20efa660c5c514ad32fe03682f0997b082c1e54cbb802a0efa65cc319195d23fe1a788fe99630b2c3704caf88ba1082639c5bb0b7a1fe2621c2d518d523962fe85c511c9249e1a783ca8dd3172c61242e380de0efa07ec7e301fa0b8c493805b02ba200463987ed07fe16fc0e583a50fea312c22586e90ff6310c29a8ca78a42283c3fe4c73900216fc1d281cb1006312c63987fa994b0d0c5714927924e0b8a651cca50bc521862b48860991f03ac2394c7f88961ba429785e498b305340384c3f87ce0efc18c8ae2924f31fc479c2cf0bfe27a2374c6fd0d6a23ca234c5f5096a172437b86e887b7196c36e43af87ce090c61f42e385c603f449383af00de08dc62c43af988615042e18c8103ee07d40078013002e06140bb80b9077e139c034806d07ce0f040228589040a096430582ef07b6166c234830106be0ebc01181d49887310c0fa806f077e0c9c18c84e298e714fc62181f5046e3172621c18502ee1392493c1cb074a249c2df8c72987f07d400b83be8a730d0c29c4b87852205060a0809d02191f7e22588b88dd31bf42f045158a6e12dc28a46cd8a6e2e1a28ac5d50a290b8e07e82e3187d1a6636687f485c70f9c0368069058e17fc0e583a50b12081c1e582e3095a182c2c285b90b8614841c987df1002310c3fd856909661ba450642e385c6) (ReplayFast.packedGroup 6 0x2d8c00c80b10845312e094814d0225311602d83c697cf1ad45d24a85960229445424bbf88c617aa5c8c0e5084505660ac8c5896e704f417741c383862c040de8a8496d7170c5b4c2cf128123962e585e0838706ec0e18a7c8e170b8438548bb8bf62e5a43dc8bb078d1d36223887a8ab7072c2ad4683820611fa2e4c0d50739156e1d2855a8aaf019c03282f080171a0c00541618966155a005ccb910021f8c00581610f1a15a42fa83ff090616f4472400b8fc615a42de8b6909060ffc3a685c90cce002a5b4c1610fd9286e11d82f093cf176428b49838bea2242485c45f074505860b0845491770f9465b41618592040c66782bd1732058424a849713011b1622a816100e20ecc24a8c1e88ab115446f87ef11be1154458845511be22ec240890b0d8a226a485c48708aa237c44648bb977e17d422a88df16d21ba62dd86e888ab32e422a44c189822f9a433c34107851fa61948b7286571734195445588aa1fd2386c33b084d0cae25985690655115634184548d8b100c48546c18ad22daa246c4450d8911565df85bb11be12343f1848708aa219c3f488bb1306227c38686c11721260e3b9844b0a5e062c4f348e58e1a1724360800a91771fa422584870a5e31143d448678fc6123440081031836237c22a8bbf0896219c3b9818b186a2daa433c52f177d11562b48454865714bc195448d977e16ec43387e913be1f8c22588010ad21c3436087ed07fe1724005c32900160f0c24683a508dd14661788249048a1462433c801177e219c22584870592040c5cc81cb0b7617d42b48c4b074a307c246898290cf0b240818b99064e06145cd82bd0d2e1e1c45d881705ce056443383b308fe307c1e185a707d21bd4194851f1436223a45dc8910592040c5cc81cb04e62584472847d074a111445d4bbf977e200a3cac56d0ad21e5265cc5a117792e0e3278b8293cf279c2f241d38446074a3c3c56d0ad21e1a5b5c5df13cf2dac4f34cb58d761bea657c5d50a7617b2239c473110d32a62a28bb0994f12c437b455989661562132c5f504c9242e08182c908fe242c1d988e50941277e24384810fad18ae31584b313bd13d60d084f4991f0d045cf4a3187ce28c41df43db87b61372641c4e3007a06523a6c5f50e991b162e586c498ff0e9419483c29763118c5d84c7997360a0c15d49619732258415e440d8026005c2064c6180d2128262dc247035123662e588d8989f0ca4293497d8b8612dc4be47e98bea1fa2100c1cb008e0802624c4bd0329219602b8c5a8887219421e8445088522165f682ba90cf061c0f3807090cb2194220886690cb2214223886490df0d8428c4867887e21ba005c00b0785110e2218866940f17345034c458b9a233261fc48f0fd930c62dd8c44984b0af45f6c26d04de00625e5c23703dd2ec614f85f0973f02cc22d84289723306c075847096e70fec2104a238a36145c493c3eb06c12396035814b1761237e2e18bbc912f05ec0ca47e98bee227a2e4c5f70b911dc62e688248d0302cc21445b981fa200222ac7970ada22c208cc4890231046e2b68a1a81fb002c07e811b08aa12b208dc0fd0016046c2e285b9077e0c9465c45b99432295c340411b801603f42e28a5702362e84005840308f6171407e85ff0c160acc2dc87710baa32bc1a78be88ee3002c07e8bed02360ecc2fa87710652069c29087fb0b7a282c32788e50c551dc6005877101f9069e0d385848fcf175c22e8bca8ee3100c657411b88060d3465740fd8016237c00585c514ae03f43f9811b0bea1dc42b5800b11721fac24083a5189e31cc38686c116c11d5e2ec84c30b6d1d46019808500b91a6634c8897090a1d5a34cc48109121d4207ec00b0b8a295c00580fd0d0717145de41218fe212043f440fd823603f400b83bf07ce01a4007800b1172237c2dd85f5074a313c397805d1742184c1e587e70d060ca42598a2281fb002c660800b0236237c34c80fd0242249c5d085bb0bea1fd43d485cd1849249e3f684810fe904861648267064e03fc0908b630763015c493412191fe006418c83cb0242109a193cb99173e0af207ec2c911720d3419380fd16e60f2c1df826700ae0ec25b9c2c9069a0c9c07e83cb1732015c07f80188d33046c1d2800b11be1cbc34c4a2392f213523f3c5bb0e5e1c3436087e716c21fba397ca230e5e12143f24a238902122439648b98b8a2862171c5bb117103f619382e301f9283e0598426919b16ec46649f38b660aea32bcb6b0bbd046e08d800b08060d342138cc10cad23963fa87f989121cda32bcc0f0795149e25b853509c5136e02383ca8237002c472852708062fb408d847a874317cc28c411b81d60e943b888df141e1cd43fc8c3118e617d4309860507421a0c32b8119023602940fe84270652136a293c52700162fb439b800b091227ca293c00b17da1cdc4728ba10a4e002a4f9c8df0fe9149e2dd85f50c0a195c30986830dfe100c23d80eb0b72171408c80a50846109c21d8329069e0d045b28527141614b43ea45278bfe1f3c3d1852704ce27cc3fb4a0f8fe6122439a48e591ca002a506c3e70b1527ce2ec8be8929317042ff82670bae16da07ec0fd03dd1f7e2b586308ea7099c16143b180de01b41d8801905e209bc15d46dd8ad2263c505400b80161f8a291c56d0c610afe50589f30db909965c88a0a833b)) (q (ReplayFast.packedGroup 6 0x2a520e0c1c1037a06dc53b41c195c2070453e4b2f8582050c15d41c383862cba6b8cc83032d35be2c285790892268c2c64d6d801e005c1aa4b6588c217aa20cc3fd0882106233ccb650cf20aa26b5c22d0c2935a603a89d89acf0d0c2a083cb09d23596642858c9ac7256c1e34271802e00541384d61869a2e3a296c52d0b96195a6afc0150812042e23f810b08f1357642784890e7d195e32b8a0a9ab70b1c103823b1732050c0384d598912121c3a44c25803204246124c6586a631926abc4bd0322248a120c9d1048215826aac4890c611b962e186e49aa723c41bb8a4e9aa30ddc5254d4f92c6257c03e837099cf16642d085c1135a0c2c67c8ce69a9b0f441fa4d4b80fa0102404c07d101135263f7818b0ed51bbe01e86ef06a91b9610881968c3b187437247d98b8a1f626a3c053043d351603e8cf68d03167434047d38b821f4a132c56904c91a262e68688863b170c2e2831c9a8701b45c44d4199e61612497c92f0b190dbe014836e98c304fc63045878bb20a5a27ac5d109e911d66908c0b0b0d0c961928475077d25be23f896f08f1344e1a6842099e70fb46794c1f8776307a437c14510dd01ee0d08d1280c701ec11180629a7f17144ab4d3d92a60c640244ab3897e2aca69dc5770cf934e659a84f1160d34de12181f49a1f17440d08d0e9a6b16fc24586309a671e8c0c58760912f00bc44b4d31803e0102697c9cf03d90c0e233810c822304441814d2d80360102155c2630555042e0a2810a9a5718ec317423f805e138c0cd417d82fa08fc0d44d2987c60c7c1b44d279122115c4534d25877611fa691c88d08ae228a690c247035d347e24a84ac8c37186c5bf4d1d879e0fd24eac5bd13aa16442c78cd09a3712fc28b465596f615e42af4559890a18c226bc4b30c9e19542ac84d699e300f4678462b8b7a18aa14ac0f3052a30825fbc13d17ed34660c081ac830b07c40f681850abd027604e82ae85ff0bfc305436f86220dbc209832e9a2f12e42b04d15897e2352238c0ef08e1344e1318280868f0d1c49f4d1194fa13cc547497392e613da687c26305aa0a022acc5590312072c10b4d0d84b21632685c6fd0d6a299a287c5d90a1e16cc14b48c9858e23225c7cb8f09cd342646a81e513e5340e2898cc097a7016c1e441618ad205822acc5690ab10ebe2ae83ae941715a45054b8d858e2f4a03bc077171927d62eb829d13e920361e7880c99ef0dfc01080408a4716f429146898d121782663c23b198d33ce11e89a2895312242544a0d8afe162a19fc4bb067e138a21fc87d087e224a479c5110b6d143e2ec851a80a30144599850e8a9b12f40c884e48a1f143c1678051141a1ffc29a819111e6153410d858b0aee15fc0fa48638272044a423c84710c52bf658381b51515283602883cb0a1e0144167854d043623cc57e84e1188a162c506855d05491536287805111e62bf42e1815d0b460b3c23284430a992bf616785c3043e2bf412d868d06a2011467280130c1617f407880d7189523ce479850e95fb087410f84e704a612f425c81f495532bf455481b51639339610e821f04a607d2287c15d0a1d337e2bd8cff0b111a062bd85608a1f143c21d8443069a1a02287c15d0a1d305e67b858c97d310d460b835e96670d341e541f983f20bda287c05107960d34287483b8bee17e441d4b23867e10142134ab38aee1582287c50f1005241e520858a90df052c15e450f920e21bc22a850f00a234143b9846516662acc0ff81fb15fa33cc591490780a214842f286fd0d6a241c1e48bb98652337a483c86f08aa14842f286fd0dce14d41d28906833f10d4024819f07b921be287858d00a20f1c29085e50dfa1ad402883bb17722a12346c5fb13d1143e0ad8cf500a2170c68185270ffe14d425b833d06a221142d18c83032a05d443783c7034633945f4850f08ca1a343ea4d0382b634246818cf70b09241e3dc87fd10021dcc25a81cf120d342602885210bca0f2c37e83290d6a337a683c2d50f51341629987d499eb01bc67a4d0382b6340625c8bb519ff08dc11e856099fb12e43ff8577132e1582667c4b909ca333c67dc03d09c527be29a89ee97e701ac5f94cf794821c5a67ac06904bd305e5f58c1703f610c2611c027184533ce0bb81f2990716cc0bc8c82908b004c4224cf1863200625adc26f0189067e2fd819f16b501460ad805092a7068c024405180a2049467885c312a6139a678c05b00a200d40ca84bd09c6200c29088e50e0e19ac3e38c930ee533be5c583c299db09140d54ceb84921602674c3e906c5339e14b82a0908f211c16a88269973021466d4b4d8972244c2b2817719a52aae1db83c280a3237c02d8cb90a6a1ffc01b819500a22aac00b806f0afe0d845a64ce58b4e288a671c5d904d616da670c01d00812a163f189c90fd9277e5428a7714a22b82239c9df08e5337e3f187f50faa121c5d24cdb94821622662c375070e2a3a65cca2f00b600dc66283c10c2e170c65c4cd38aca15ec0f64ccf8972159465584e4998b0f04662426b84d209aa662c58900b633142e1803719a601bc03682ef199d334e01b85810492333e0248cb888d316ec2344cc580b600dc2e185fb19731afc305478d8f22123c3c64a8599722a12135c26b0031330612381aa97a32f440244cb9837e06cc53e4b2f952a2cbc0dc8b1298b3) (ReplayFast.packedGroup 6 0x25ec048870f142230840af80f2807f008400f825b04a6096401f80cf0a9604ec50e83cd035205aa01fc5c500be04e4091820713ca008412d825912b200fc074817103ee01f416c816b18ae04ac09f813d12f6288450883d3045a2fec61042d9894a12ac51083d305b2288409a867f086608b41178a17142228a41f589ac8247048c3e941398042007c0c4805f0c12096c12c821d063201f4020861f0c8a0fc448680e5123206dc0ae85c1054209cc066813911f2186447e43f180fa0c6434f4139936e04e462b810d0b3216842e082a101ca033414b8d1f19f10c661b5831900420e141bb85c10b86151c0da83f10a12292c0728a1687e3270c07289d28043008433983f100fa008412987cf0d92244467b86270c920fd41e683d31346246a364c0210ce61f3c03e85c30b8a00f40cd8175120a1f64490858507aa1b241fa89150d5e13cc613862318561a423ecc0210ce6170c01e819b02ea24142c181bd123d1f3e0fb8d688d3f07dc4ec4673804207dc480807513b2008448080750c1208742e185c104b607dc1b583190a8e160c4dc837707aa269c28483c713221a2c1f182330c520eb4095867e80430844010867306d60dfc18e89a48ce70164010807d0422081c4ca85c30b8a094c33989b50b061b244dc83c307aa08bc1f18bcd02563322339c07d0422017c29086730b0a0f4c67989b0804301f4108803f00be269c1bb80210b0626d434f839f0f9d1f4e01980b88f9f170c3e986a18a5e1f3a34fc37707a2084401b86738b8a016c1fa80b90d5e24ac3118ce0804308444d3837707a201f41038995137200841e089ab0aa60c542b9c67307e900861088207132a26e4117859d0ac2269c1bb83d100fa094c4d2802106221a7c4d5857307ca268a34fcd1d0aa619ce356842b075515ce4d88573134226b45fb85b907dd15ce09b8c7687e30dac6b983ca833b00ec05c40bf879e261202fc05f01ae017c05f825904b6170c601899d003e067447383cd015a03640b58a1d035312941be419d80da017c04a85c31806267405f801304a626b42cc85a1052206a40da89c280bf017c2d0859f1af1017e1f880cf0b86300c05f83f111ce01f41e68015001a017c495801d0d3e0f342e185c10b8a0d544d2837f033a33da02fc08d0b8602fc1f8825311ce01f41e68015001a004c2e085c5003e1a841aa805f063201040cec6270c92311c232405f879a170c2e085830a8e1f6402f861f1a6206d467b83771396142451d405f8b82170c2a383cd0c8a19cc0da880b00be0f8c1e1405f89d616742cc819d04e602f402f8572901713ac52289dd06e2142452947d989d6353c28481b5129d1a8605f801f079a1a7e1b58625930a01021f8c3f1017e00fc2e18c03011a09644d7801f0c1e09cc06080e912d2193405e8b950c4a352c05f8015001a170c2e2836b06aa0dfc51f464d826606d4519828313a5183e2e08c2e87e302fc129843b0b86300c0db84a5095a268c1e683951256007c1be4395803a0df603e880a817f003412d83f1008a02fc13b839901c2032c06d41b78b8217140db843d088a1f820dbc5c11afa1f6206dca1d12b210bc50b40bf84b600341f8804504b2170c60185c104a61614307857d00e202fc1be839501b60a844ce81b713850e562c280bf0afa004c2cc85a118fa26b4070829086fb04ac275836b011a0df44b68273017a193435080db0a26293c1e8835b085e0c4452f83951485036e2cc85a10b3e161c149814301b6028a307c25904a6096c1f88585002616642d081ab0c1e0df40608297052625b437a80e714c210b452f460f8b0a0054307869b87d60da2307c3f10b86300c307869b01ce267234dc5c31806183c4d383f1135e032c217894a8c1f096c1f8860f01ce034406e8d7b144225642198a168c1f094c00981ab07e2032c30781b71399183e30781b7129d183e21781b713a50fc612c800d1afe030446180150b861714307835507e21b241c988e3085e23a21f8c5c50b86183c006801506aa332c12c825b1afe03044618273011a161467988ed07a604d405e864d0c920fd41f88079094e22f4474805b01b235d2307cccb04b2096c6bf80c1118609cc2e18c0311960234009825303ee2384015869b11e2161467988ed026a02f43238c390e2622f410388d302e2183c18881b711c6340c467469b91c235fc06088c3002616642d0858311ea0f5434d853d03560a5c14989ad01ca0e7447483e9085a23b234dcd7f0182230c13985c30b82151c2758d8111c60c441ad869b0d3e30e45ca87130c3210cc45e88c7085e23b408f8c57095623a26c0c0c10b3216842e085c50a120a5c14989ad01ca0fa447484ad0885332e12c800d1afe030400a85c30b3216842e085c506d60c641aa854711c20db41bd88e311d214246654d7f8b820a8446d4d7d88821fca6bdc5a10b3e2e240a48145014535d62d0859f1aea35e609d8139014535de64683f49aeb05ac6a9c45f125d0df62e082a114490c6618c837d06f60dfc52f88f101ce289218cc36b063228bc6a9831d14860e1c470431d806e0c726a9cd5306ea0e1c47143198b0a0dac2e185a10c12171412d82531aea35cc1e3821d0aba0c641f383ad06aa003c0fa886f0b7135d652183870706238451f80e7142935ce2e185c5007a346e1e3831906a92bd62bb8d1a8383070457a8b13036a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d448b43d98a820f62521c401109924662fe85b7047f102c2048018805f00bc0cd84b7047d245e5d98cc10b151df6011877c87f30f541fc48f9826635aa475c175005e0d0c0cd43d9805e0f62463c13f095922de01a819a915f131c0f18560914f0b1c0f2821a913f231c16148998212028e20580a290af0b1415d482783161dca402c4410fc51fae19a8aaa881f16341e3808514590ce62a0840f0a9a0ce23cac1e51a2d1e4e3ca87930ad622ba3e5c7ff0a6a1dc6107858c8ebf248428f475b859e1d7a3a1c45b12d50a0614082f8855703bc15546f785aa201468742658b7a099235ec145021d1a16106821509ce0f042b2456791e616222aac0870511153e29485330fa114b6297875a8a2f331c177440f89c623dc0c984e886a7341c3dc42ab85aa0aaa130c5b30d0908c66ae848b090e1d0a116cc9f10ad07d6118822d15fd05fe075891681e7098421d845708b617cc1b083e911d607d413685b3124e060c2b385a906ca05fc511852106a6145c2e585bb01e6103c44c8d270802177c37e86f709662ea469145178b6616a41b28a23087614842f9836107d223ac1ab87ed086f172c200848f0bbe32d421b435388b617cc493836506c20fa40fa818304d216cc0bc856706a610ec22e87ff0a5a31cc45b892706c20fa413083570a9e145a296c45d11d61faa1a9c45d08ae1fca0fac45b0be60d9469d835308ae116c22e8a3f0be60d841f4806f124e09842da840f06ae2ea447c8bed04d607d4639852d116e10ec2a785171231153e2e988268a5b10ec29687710bc61bec35d8401086e123c453452d98e617dc21d85cb0802145c5bf86fd0dee12cc6914517880217dc24784370d7a1b0c37b8b610a9e1554592435388b60d842f983e911d61f2c22e845b0be6249c1b2836107d223ac51f88a1087616cc2d485b51a76227c21383290a5a226c3ff853506a6145c2c5826b18e928fe05780b5003128ee1db8d5e937706e44dd465f87ae197a1a4c45b069127662ce89d8946717ec6584a29980a2fa246cc0751a5916fe2df88d8857f15a415f480d879a20324f8c0b31721067e2ff819e8eaf09a43ab40fd8a9203f24f2c04f18d9278e01c8bc693bb11dc5c542438486157445f4137826e298a1b4c9dd06e60da24eecaa306f60e1454f49d98b4a16cc2d5891a816302dc05884c093a709140d749338166014422d8932918326ac237445988b2169c46045438a860d0c27185a5177d272e29885d306b212c40d084f6853714fc14d46cf8d9e2dfa4dcc5d50a2a2934581824717b926de2448612884b116c4b242cd859a34fa1a4c0b5069210920c3c1a5030d26d619b8420935f17cc1e144f5896213d24d5c3a5078526a629581a1163520e6165883887930edc19e83c8934b087c10c82c71a6d267e25c8051127f0d0c49f43219a821632138c2710641261e1ea8ca08d0b0a44149824503010a06342828092ff17344b7c5bb18f525b62fc82630ded2566013832f1a56012a4a6c7830b6234924a1c44516fd24ee222887092630b6c2b2492d95c22bbc13d8ac69257100c1dd896f084d1dfe25c87830c6e28140bb803504161dfa494c5031a4124961a184e892430c841b0491f806e1c02425c54111a1187616a884a80f701ec30e84f4812f025c086491b86420d9248cc45d1151244600b81ed03e6090c5f048cd88962332482c4c70f0524060f282c7043923f629f894d007a1d1a384c5771a2915ee2bd870891f30d3c21345938b262db247ac57719ad23ce10c821f058e0ebc1e348c797020aea45ec2471899210e1f2899e907f169c2da82909073096418648238c8202a2405c52f11451f660a584a08f9f07942b247998032131c0f58783877615923bfc05d00ce2e9c0f7477980322d8c386428f8b661694147470f87a604dc33f46c9849226a234fcc8516ee321a24fc4ab093d0c6e0ba831a8c730dac2f94181830206aa31bc4b909cd0e5618b839488db04c4236863888f711ec1df45758c6e15d2339c50d11e519363538b9b0585183e2f983c68a970f3c1f9435b8082000c1ad4513879e0c4c1d54509845a30a218dc31b12fd0c961f2832489ff0e345ec43f588ee2e721f8c4ff13c50e561c58baa86d30db41bb8aa081e717d4079431990be210c16a882285b3208442d82d5107d08ce3c1877905aa1dfa0eac7990f22112c3c44139858e2cba079c5f70bf220e2010c0210272075407280cd11d2230c217842d11c603cc47641d5804204e446d415f8a8e161209cc2590272057c071860e82bf09642e081390542032c4ac842f085a285c51080f3827e03ca09cc0e10272038c50e4139819616642d08959052210bc216813d142e2884079c3e911cd035e01883ca80bf0fac6818513002e0da201fc23303a9008612c85c1007e0a841398139040e008402f85990b42096c12981f701ae039406680f3094a05540ae815f05b20b045fb829719f20f341ca89690c9a28cc047807d1ad627c20afc931124a057c49482d9821a347c673415f82e209cc30c8647186630840af40f3807e039406b80f3036e250a0afc93b050606d449640f3807e170412c80cd01ca0a841398139040e008412d81f7036e27c44b48171011e193405e86471866016c5fe8c57027a261c6108a32807f171402f81390246081c010825304b207dc4f28171126e00fc08a811f029a) (q (ReplayFast.packedGroup 6 0x8ca30dc4470cf9108e24084890e9d0cd6222878e8297052c682852108b6153a0a9c45b0846116c4da8a3e829734140a9814b15c60d1419a8ca5188a148468680430c36010c2908d0d05d61f6c2ee82a1142628445bc461b859e2fb42dc89dd103d14b625a8b2e8a1b11044564153829614840d1815288fb041c286847d0b6a21ba286c10708fd133e47382030271054e682850d02a6172c62385e30dfa14b46268d350c36133c3fd48338b7211f240fc86f12c1073e22088ee8297052c0e78d050a4224944328c49127d052e0a583489017223c22588a4839f052c68285210b1a069c2c2834907ce073a403c26f11311dde01a886c839f24941a18c850789052e0a581cf191e34120e7cd050a72052c0ae81cf1016121c62641cf839e05740a5462b903a112c40b41cf82961154682853919ae15bc0e787b7101631342258ba11319073e3db804310ba073c3ba862b10410f862b48796826f0f8409b4775900e1dd42b48776900f15ac2b6881e8fb7010c29782d8839f1f6c42e81cf10d11f6e021852f100d1c2e162870a8f0f116c4ae47858f0e1e142b588888297341429c814b1a0a14bc4198731091612243ed84530fdd20ce290854f125e3564419888282972e840a588690b9a3414290815305c610ec497854f188d21a6021852f0ee9052e0a585bb02a618c4343852f19261f0a2a7c34110ce25942a741538a5e21a20a5cd0519ae15f4290858d04ba054c0a5485d808614bc40f478190ba15ac3c04767900215ac3b3497985d60b6459b4679839e19e24b3c34d09d1254e19e84e29213014c1e34759896e293418b8a228e971d643a5490786860f2a41fc34d09c51f2e06c84ac8a9f2e741cd425f80d622fa021c0430a42068c02185210a9e1614224858d0f96097c29c8a41097224fa3e5c521008620fc2a7c0430a42153c0d1c5c30b0a16340d187cb07ce069c468820f12811f2e12c83c717a21c420d1c58d04b216142e185270ffe15f43e5833d0c16068c4a9454f80861774028854f0ffe2f5429387ff007a12dc2ec85c30a42288c13581a50b0a163420789190aee15f46428cb6915b11144434897888a1104427486d80ba3214483483f927e16942d585b106861d1c49285390b8634342c281a7112e0fac62f45878b66161a409c34d12ce344a350c4e9067a24222c3cc8309c915562aa80e88a1f1484686421180d201b40b541a38bfe068c28b858d078e08445f9450d88be24ba021c043069314bc1a4435d907e06021a4c52911590cde2978533102506160c285628087010c0a980430a421634648825485f71114436414b8a420954506807081872f7c2448d4880871a8402180c3029630bc66b40c3808604f406142ef8c2e28a2061c6a1177e010c66b85770afe0bbc2dc886680871a845df845b0a4225e42be804301860d2417d839b0a1e0cdc69e81a50a1a31d2021c6a1177e25e42be857f08b61484038804306820e8a1a4c35d00be161c2da834904d531d62e28b6319c530be2be8c2e98db117c4634c2f8afe12840b28070977f2efc290858d0496172c6518c2e98af15dc2c24bbf8a42311c6488bbe989b14bc4464c47888214bc4774bbf8a4205942c28155177d30fe17282e700e130be297885a985730a42118421067628fa614c40516c628fc1a78428984312840a2847e980b16c40588422916f085c45b821a923f0f0c48f83c68d4314cc3504bfd80422fca5d0cba1100124be290892e977f15fc038477981661de23acc48b0eb11b3e24086ce970f099c16f8b87183522c624584830e9d028e08080a290d317d445848339ab2122c3aa4829858e3422407c4890f991c2e3858884899b0ffc266467d888221a226bc56909ad0e860be83a08c3b19f4407867d0c3a20a233ec83305aa2052326cbbf0cf905ee10d817b116d07ce4e781f28293099c0a481450c9a0a5a5fdc25d0b112fde244896e8d9f11143674b8585a2182a439c6bf0c15204e29488728e731ce4244881290c3073c4304acd80ce2e12539cacd158e06fc539477991fe1de25f4c0e9029a03125e3c2cf19291d7e2d885b50ebd093e2e5896e838b062c606824f0dbe198c0e246cf891e1b3a5dfc5f30a3d21ee050847c85f30b5417c46bf895a21ec04186bf145a00445c54bb3806e1afa266c96d099a27223bfc5c31766169c3bf4bb3877612e42b281eb1a4a2e445d382b506a20cf4612479988062e9c19d834f0f312e060838b810af52e466928109121e0eec15b89310ac61bd45c0c04f078d27ce0f289f30f9d28de1f684a08eff28dc25c860b0efe1e0c1a881eb056224623cccd2502121e625bfc2db0b6d2dd62fb8b748fa71f4c00c8b6316ef0cec210486380b6087452a825304b604a461d8c45076a0f941d988630b723392431c01303c2218a4f3c1a513cd2cbe1fe896c959306cc46742a9836a2b220fcc2d503f20aa2595c4450d9d2c96194895c8c37110430d88ab891622aa578c48b083113ce2798af0950317542f744f389e62bda455c44114cd21e60df8a80857316dc15c8d2e90eb21d4455853110f121d6295852510e9071629281c482eb12f40ba84e4963728bc1e24aa38aa62caa550cc3f0fe92a7e5818354805f00bc2aa4917922e0fda531c89f0225298616382ba948b0f3c1f98917991a0132475c45308510f665b18426805f0f644758175005e) (ReplayFast.packedGroup 6 0x1ee429a8d0f0ff900ae0ae802a81772a4454b8553150500ae0bf80c30cf200ac04a85cd0296178437e86b50bea1d2c4bf87670cae313c5334095927e249425e8c11120d00ae33c817f0186173407e814b0bc21bec35d86fd0d6a17d42ee81f70e9609e423282a1169e14d40c78b410056064c5fa8b0f012a02942aa80bb0172104413a87d106da10e213ac46904ea31aa05cc1a10fb902562ee8465157a02e404a8ad104f631aa0c7c32917ae2d1c533816f8f920d643ee402b95e614d450f85c30996139c5a085b10b4a27640158d19168e2c3c188816f031e197431d836d066109e62e6814b0bc21c1c33586fb0bba16ec2a08539127e0d0c49282a1095e2d0c19c8bf5169e2c4c3448abf0d8210442cb827504f20bdc56a81b901a22a52360c9f90fb91a2604a80dd15aa2a5413d81b905ed0be617c87288cf3030c33bc5dd0a5b14b402846578b9a052c2f086fb0d761c0c328856b0ece1dbc43a87648a5b24fc49284bd10ca25840ca4335945e20c410f417f82fe115c061826d869a0f2c214822d181d05fe06185cd01fa052c2f087050cd21c0c32886fd0cb217741a68527126609b439784250e8205fc17cc9530e6509b62fa85cd0e6e25bc2b5834d0a4e170c2e685e10e0a19a438186510dfa19642dd817f04da1dac3f887e5096a10044b687aa84db12a42478c430ed2295c3d8417f869a149c2128403128a029408c87cd12a61fc208cc4a902fe0462061c0c3100a03f40a587fb0b9a178437e865706521b9c2e683c3074a05842b785890496328a061c5cd01fa052c2f087070cd609b4061833502ba1dec17c43358b9a052c2f087070cd614b464983348a5b17342b484b316da11146a440c384da173407e814b0bc21c1c33580c302ba1e0417ccc930ed9030e13685cd01fa052c2f086fd0bea16ec17c80c317421fbc6aa8730818717d42e685690d82030c4bf42f98296115417c876d0cf21ed217cc5f50ad219dc4bf426d8b8a03f40a582f90e4e295c13686890f6909b621d85cd0bc21bf436b86fb0b7615a436e852d0652098c223842904da1eb2393c14b0bba0a8417c876308761c9c3a1878f884a219c1a08b9d0b911d8e21d85cd0166057446e8429128e1264203832917d21b7437c839716a2129c45142f98bba0a842e280fd02960be422b815d14ae1d8c4bc85f512fe17342f086fd0dae1bec2dd86570a5a0ca4131895d0e4a12143d842f981fa0be42e28c4314ae1ed217cc14b01fa1e3c35f87f90b8a17340a585e10e0e19ac17c87ab94ae1eca3c7c8c10ff51dee22b85c50b9a052c3bd86dc8f03115c2e285cd0296195c3bdc329084225742d688728d130b5434447638b8a295c2b48c430f691d0640787288e4f173421d86f90dba1e3c35f46f9888e21da35fc5f50ad225fa33bc0b30b9a178437e85bb0966195c1948a0f128a0fec4b687b309021ec2173c329128908c62418740845b355c6148d1281fb08c407e822d0bea17340a585e10dfa0b9c33b87630ad61ef469a87268cef08b40a580fd04620b9c22b86770b5a100c35f8bce85cf177415086f90f7a11043bd82e709161c9a3bdc45f0a822d3a37cc6770b6231946ab8b628cef115c68945bf878612b41f28284882b34a41ce43fd87fa290a118c231045a052c2fa85cd0bc21bf43e186770dba15a43de84150b7d19de35a872715e21ef204bc2c7012d08c607e822d046114b62fa84b309aa1fa42cb426d88ae108420285c91826035437c853d121508c60a584570b9a178437e85f50b761f0c2b486dd0e4e18c4194848512ba1efa07ec0fd045a052c424826d0a5a08c4173c5cd0bbe1bec35d87030ca21bf435a87bb0f7a0b9c5d2452d84da052c2e688490bbe1c0c32887bb069a149c4a987c484db052c2e685f50e4e1f043e1848904d903f61168d67045a17d42e6814b01fa225c2ef86fd0e4e1f0c45287bc81fb052c22d84250cee219c2a783fb080a2e2c29e80fd0f5611a442f426d8ad225ba04bc26d03c22e6409c809685cf0ca443a85270f8908b60ae822c85c70034062422d85c608b42ee805085c71f04116814b0b9a0b8c44b85df0dfa17d42dd85390f7a2174652856b0f021154296877a845b0b8c173814b0b9a225c2ef86fd0dce1b5c2dd884f10aa08b41fe84b314162d144b68329031220b42ad800a85cf0b8c0a587c30b9a17d42b4885d0f790b8e1718c8f10910b8e17187c1029617342ef86fd0d8602cc1a68a0f128a0fec3df848f10d10b8e3e0814b0166216c2fa85cd0ad21b74171832909020b9a4dac5e10dfa1b9c2b484b30dba22b45b6498d8322139a4c3c33d1555218e2f286ff0bea16ec4314961994a01424a9c4b503420d6427b49258a822492497c489186123062e685df0dfa1b9c46047758b761dd443148ef890e1e823d5c2630f5523062b488c090eb0ff42e68874919b0d6421c48c18d8212cc32b88ad83120ca42ad48a58ad234d243ac4b508d20d6427b82790871218e39189b70f410b9e4a287be82930b9c0a4477d859e218a19bc33710e9164e03c877c87f301fc1fc4437888a10da2c7c58f0b25226626189e691130b1c4f9488380d2350a436c4bb12a51c36202870c90d31204460407b8ba201ea42ec4871199207e11489868fb714dc4dc45938c02164a2adcbc70ab62f4a3c7cb250e5d1d3e2d3875e8cfb2cec16cc2d90ada))) (q (ReplayFast.packedGroup 6 0x5fc0b381570e961afc31585e504da1c0a0bfc1570bea15a40b3825702fe17343a5896e84af055c391832b0e3504062b7810082ff18ac49787a082af055c0bf85c518e22e5a0e5c3bb12ae167c2ce847908fe2ba40a289090af505fe0ab8801059609640b78c350f521f8c26a87f50896178437e817f0f72079445384c504ae016438585790b1105fe33d85bd13b6098c0bf87ed12ae167c2ce8d250f0603ac0e582ac89ab1cfc46244af88060eec495810b0652004c25784d4880320ec2de87250e461cb439982630801055e2e8880102ae1fd439b8c350ee613d4244856d12dd055e61a87730ada13d445c896f04d6055c49585770652046c3fe45d182ce1d2c3fa87e30896179437e85d10ee6180429145d18fea112c2e8476f8b7a135e41d863084db0b2c12c84d684ab0d04136415782ae2fec2c48a2d0766095238fc059068a281238ec3bb0f9e22242d88b90890b1c7424084850e3d1c763c584890e391db61dd83c70ed7020c5164727865a1c9a39fc1570e7d09b6229826c8ed312fc67145d1904e275227ac5c50bf228643dc44f189621742261c52509e9061e2618186898b13142784405880a2dda3b3c0330fa51d962fd877e8573318c15c468589721a1209bc235026d1a7e372869e8ec702146ad44d7918a15bc26b458f90de12821b1c58f06c625ba136c95d04d91b2e3b18d4908961b2a3b1c97510151d8603c8a4485f7111c17d475f8b720b423aaca5d0d1229e2130c5b10b5609820f9c977183627440f94749888a111c43840b7801a02dc62541f382820a320c3c269030d07c62ec8b9b03e22dc40f9806f0ebd1d061c984ac8e7f05a42bd473b80f2245a39cc61d06b20c62398c15502ca15ea397c0e902760312395c39308c91ca65da8cda84832a4c57981b5037e2c3c596858304811c9e22689c88df72bf457746cb911e1b2c44646cf8bf62dfa365cc0d0f111b0666483c68d77256c52385628d13297453f81b3150d193625f864c8cf314f42c545d18ba20684292897318190a061318280880310046534275927a09d20d6c1ad02fa05d2211c35913510256211809485b716246428997079600f416d4591997201721dec019077a24c22aac44111210d8e2c88362895f12bc2aa4415882a0f0a32ec393174d19661a083ca828701ac0f7814285e30aec17881438576050c5cc465792b61b2c2af465193361612301c06f197d1726262891109e10b5641e885905aa20722cbc5f71101058654e837716a903f607e816086c716f4668418586c6291c4ad806f03091556669855e8aa7326444d44f7826a2b7a278c3b90ac913b61f28562899b22a424788a0817702ec4fe44b5847228f2248c95b148e244a1d0c5771a760e845594469897a139a0bec17d1252345a208c41114f910e621c84ef09e22d2a21ccb0b09da2c5220ec01106c910665598d170a8d10461bb8b0a85b70b6c2b043db87b6296c53d81b915d90f6e582887915c90f6653d837715f502ee1ec81b901750f6658f8aa3166109ee1888b3915a609ec58843398a0a2482188c86b091e21c217cc37f06ee2c6217bccc505ed0bb61768ac285ef2a541bb8b4885db2a945ac42e780de310213cc32d07b6314a13acd61069a2c8c1e5803507b2355c02e8069077e2ea2136c4291826172446382ec84d71cdc118c4850fd9063e0c7872d09061caa0c7c48b090a1f5a0b7c73709161f8a0b0c73f090a2132080c6d70dce282c63f8160818722c443f84850e91029e1338a3b04d502960808018805702940158824814b05bc052802b04ea172c0a5802b0bea093c2b58761005602940a585e10dfa1ad405385dd0542068c40b85410b8611045338329079628bc078860b0dc6084c2c4892913bd0296052845704da029e053802b0296030c47286fd0dae34cc5a240c3831e030c015814b046209d63ce848b0e4508c62e589b4831f172c0a580a508ae1b74194842112ba101467784ac82df057405240c3829617d41278569014f00ac41040a5814a00ac053818f0056030c3d084890e4504666b08923015e02d447b40c3869a02cc4a2816f0f3d029e052802b0186029c052802b0bea052c2f286fd0dfe1dd40b78119031f23bc3ce4119816604620b7c4810f4104663d186d714160b9c3cf40a7814a00ac0a580a7018718ac3d0844f09021224061873b084a1ce2061cc8f16bd029e30188630c06172c06187a2814b02940c7802b02961e8431585e50e0e19ac38286690df61aec37e86b50f3619dc3ce87230832299c25480a7065228ac17e83d30922149c113807f0f4a18544668bcc814b00ac0c780a508762d7c2a08812814b00ac3d0814b005617d40c78c310ad61d840a5802b0bca1c1433486fd0cb20d346ab822d046202940b78b8e814b029420e872302321b3c3cf4231869a2b8a0c7c02b0bea052c0c78445103615a4127418f805617d40a58c310ad220820bfc6b5099905be0c983d8805700ac40040fd891608c2061c5e10dfa1b9c36b84b30dba22b45a240b98882223204ac895090a1d52015c0fd018600ac21d80b904da057404a40b98876143422388130a8224ea015c0c301fa05fc01580958b9a052c2f086fb0cea1bf435a818f012a02e429383290e6e22ac3f140b98b9a052c2f087030ca21bf42fa80b905f2195c69a40b98fba05bc05c84b509ed063e2e18a570346) (q (ReplayFast.packedGroup 6 0x1145ed806701ee086a012c5fd0bf606341778048800300bc00084e1197900062ff85fb005e320405286070bfa16ac0fb84e706860cf419a811107ba0f7c056821f06be185c01283af0002166c098803e815b17fc2fd8c8107be0f0402982070092127421a83cf00fe089466c859b17561bd4249846d0aa100be2d58607005e087427382170782051a017c4e10796014c0528c8509c216ac0fb83c301fe00bc05683a5022210c421a861100fe0f7c2cd83d102e60f9c3648301054e04bc0e940ff814a03fa017c1d1005e166a07fcc8519b102b649f8a2e814b2dac02d82cf029a219457183c7067a02b4094877d0322064c07f80a507ce335429640ad95c60cf4056833b0a39029608983c901490cee29f852c855304241de428f8a06091c4e0425d85520f6a0f9c4670931041e60d897703d2041c2ae81f30b12097461d41f3876a041e0ad82c512ee07ac1338d3b0a460b7c0838299051d041e4bb81e91836157c2bc81f3020e1b020f9c2df053207ca16ec2470b110b3625b85370baa288c5ee806f048e0d8428a41f18d9a30543ed41d587b20e141b98a78833f021c41741938326064400c419997da0b0a073c2d11ae20b0a058cc0b0a0e12d2051c6490be9015629780550162176405140b189ea00aa051c0550b8a039c2fe8403059a23fc01582dd01ce0154166802b080623fc2d984c10162028a073c0e70b62301405884270652015421d8b8314162002073c1f111fe0154265805703aa135419d80e7188a038c0cc8617033d0cee0f888ff00ae171416ecce306761c341e581270c15039e47f84cb03aa13541d880e70a061624507883113e203c2073c2dd01ce289a1d8cb9d0996075428f857d077e00543bc41d58b8a005c3ab81a503aa0efc5ce857d0a3d07560248c4517d607520f8c0550b8a132c2d685b50762015c5b181a504fa219c0f8427d946209f20f8c3b116c616b42e28c45177a07c40eac197030d015602a85c50592250202ac057097e15dc69d8ab315d20ee4239805516de075429e864c83ab171447f81d480ab12fc2fd88af00a911ce69d83b9097e15dc57485fb08e6226402ac2cf00aa31d2326c5a70c990e8629a83a08cfb24742d987ce83970b1c25c879503ca31a4262888517da09240e5467b8b060702080c58d0b121484080461b88a625aa280c501133510fe30d843e8cbb0f3c34e45f586da3532154c2a90bea19740d98689085e29ba32eca79085e29b22faca5d037e06e453242a98bea10bc56282a914e10dd61c38375153118ae60581bd925216220a1cb17153606f45ab410d828604341934601982e33522fac68915d5174653a837715b91736558837714d117261b28b468a3714f428d45bd9206325c10d42618b4a0982291c9d119da0aea28ec54d0032064c35044bd897a26320bfc453182605fc463839709450e9e1dd8cce84830e9c120440d93b22f5c27141ab835610340c044878af61612240c2df03e707cc2ec8b8688e717645598b6f15e90d762eb85c106ba0a32225c495076621ea1cbc069076a28b21a5c26711910d263f9843d0fc10cae524842085b3243c57487831a4a31840a28c188147030405142ad8fea121c3f1424197fe28b20fcc45f082907562fd8768830b28bc06bc0d7008902de51783ca80ab015405b412180d601b42c0405789ea04840ab802b0bf6132c0c2805b059e295402b8cb2830b00845bc4121824213d4265802b0a42315c1a44121824205740ab41218242055c27a802b065617741508499154228845de4121899607543ea84f500560bac2ee82a1032e0614090844f1a920b5457741858b920eec1e38d3b145e151c0c2412189ea055c01585dd05420ab409084bf1a760ed466f815883ab055c64784f50bba0a8412081f9089615b40ea424189ea0ab437e802b097e15dc29e8ae9069507e62ee84f5054200ac15686fd0dae048417584cb174e0ca40fc8b3b06320b6428e41f98996065c32e83970481048627a82eb09322a8459c883b09ea132c16c8233024207e461843c580620d521a5c4f509960bac33e847280af015c63741df83be0d2a090cc31183a0482195c2c9078a16c419541f98e0e19ac37e867b0a4612043cf87b103f21efa291c7070cd61bf433d87c10f4207e43d944f78bf60b245b383c488e711cc3b744f582b6055a26ac40518b1044e65d8112830b061417b44af96c61b3a245c48b09ee2b02245c12d02622b4a156c5e50bc21734156444b8996281c4c786ca88032f842b081eb00310f161dd868286570eec5748c1f08fa28da178c01719350ab6222881c8557315420a42638e4a122c3d7415388b630a40a941578a5e055a106c2c703ca2e3448084c500b22fb444286030ec5055e1318157005609b4503820d020a178437e867b140e1fb43e384010f520aac3dc426d8bf615dc559858900420814305420d858e079452b86810b420bc20e5c1e505e104161dd81cb174e0f1c01b8053042608342c4894d126204142bd426382ae00ac61a826d0ee6178437e86d70ada098c3cc84ae84db055c61a826c84c7178437e826b04c509b6015876d031e178437e877304c7148c12cc5f70fd9095e291878882af14bc0ab417f8682304c4f688eb064a303c1e2415782fe055c2b485f50fea1cdc61a8bf682ff05fc0ab8c350ad217d436e896f065209ac22b895c82ff) (ReplayFast.packedGroup 6 0xc55b802300ea2c3c0258b0906f6104c61189590c5a001c411404b80ea2c3c03c8003156e008c01c8087062e02b458683cf0096020c317836b070a0e0c3248a7d16260fdc01882f3094e33a458840ad810e18e401c80f50137000c55b8023018d021e03a8b0f00062adc0118b0b06e6021a03ac0e300062adc0118a7d00ea031a040c3890be501d653e8715161201e44e189c506d610441c38639062e2c4c406898b0c5e19241fb84a517ae141427d853b062e119420d80f30b6d00ce2c685a309c9009e6a28c670cb9006e58484a514fa351409886270746192432e8b0d0a7a34a2001c17301aa29f400d80751616000c58489c3138a04441ea850b1629006e0018b090066006c01c89c3138a0204588813f01aa29f40138111155e0f545f18b150dc63064091832b0ecd0206019842d161d01de2178aca8007000c5858075806605e2001c033161e0c5c0018a7d071a03240c18aca8007000c557802780662c3c1c288d90c4e19243108c3900ea026c25283f307aa0f3c58a8b0d00ee0134580400380662c3c00d803917c60f0458683cf010229f403e8385004e1abc3568623085634c40208ae10006321410583ab03860e5405d4081807600e41c68044804f00cc587809b094a01f41c28026806702b4019811d0c1d00ce04d80ad0066114c20f89ae8067026c05680330786117c2f94033824e006c01980ad062e0e240ce8bd701022a7a093c03900362f8c06ec9c3138a1b8a056c0390136006c06e8a7d094a2714585811d08220f4403e8111161202b41f984eb0d5e188c0c888d91a622abc5708be309c208543708546823b117c04d4111813612940cd401b80362abc093811081eb13fc53e40278782070200dc0d5004e2c2408a809b023a05440b18ad902e629f403a801b1626064c07a83d1079e2c2c586838b0be5064e53e8075064503d60968645029e19fc30c846b04420b5c13982a305d22c1a00dc01b070e031a013c02700ea064a013c027161e037408a871514f9009e0b9842f085a2c2c588811d07d2009c08a8ad9025a024c0258629029e03d4233828483a314341a440c791b201d4352409b818e2b2c06c8b0f013610bc585409b81362c441f4827e8383152c586419b9a8a189c324869c8137036404d419381aa29f20c8cb1306ae29f44e28c270c4623640208aaf0006070c0e08691087208f434f418d8932119c53e8d450c3e19b45db8b0d07ca09fa04dcb0f018e02662168aca8103026c04c8317138627140404183885a1bc458841319a8a189c324865d026105e6587842f02e505d61e9814d894e0df20a3c4a709362c42098c5f31619049626680570aa5044e09281119386271430540ff935a162a043c3d1010701e46bb804a81032e4c1b24073819e2b2a026c3d507a62c546798b108073020c588808100d201940338cc901162abc5808039156e0444329804d03ee07ec07f8aff15b204c40c181ed022e0244369404d822218b4032806700d23324557808714fa006c039804c82230194033806919922abc043814d14f900e6032806700d23324557808714fa006c04580810b5216d408989c3138a026401c811102f2278c18781c30336065426584e103ee2c243898d2b06610446043808b13bd00e604580870072277a041c111161201a403389a3160201946648083155d0446034806713462c040328cc9155e021c53e80810b5216d40898073138627140888ad90e2a35a408b81f703fe2adc57080990072278c368830f09962a9a088c06500ce01a46648aaf13462c040438a7d022635a407fc0810b6616a42da8067138607dc0fd82b915fd02060a38111161201a407f806713462c040438a7d01022c3c08988d91ad2187c31381f703fe07ec336864915c22bfc35488bf162a15242ae85131619044603480ff00ce268c5808083810e29f40898d6903ee07fc0fd8ae115fe00f45f784e1137502060438083155e02045858a7d07a2044c039898511b1028e0518626810303fc03489c3138a04440ba8aaf010202140e1417581fe305426d41299a3a2c32088c38f06721bca07fc0691386271458880ff094e2c3c043808b14fa2c040888b0b13760e3c28083670e9e2e4a088cb1102222c34032806700d23324557808714fa022c58083d3025207dc0ff81fb15c22bfc12188bf162a152411486a30ae21ac2094c06500ce01a46648aaf010e29f41e9811300e635dc345411181162c04032806700d23324557808714fa0f4c18a81110d1618a4336848f07510446089807300ce07dc0ff81fb15c22bfc45f85490ae503fe588811301062abc043808b14fa2c0400d80ff161a04a4126876081ff021c53e808b160203fc1e9811300e60fcc35689df18721a2c0fb81fb022105ce0638aca829b044c0a640ff962a03fc0458b00829b188c46c40ff82260fe43578623010e03fa0a3c083155d04a653e801b16020f4c089807300ce1d841f981f703f61aac4ef8aff0d661c3c4c98ad9056e2c1a089c06906d6044c587837b06e62c246458b0a8227044c034812910822c22094c37f010e29f2089c087082101de6b4807703ee07ec570811184862bfa07fc8d914f903de0ba8c5a815b0f4403e83f30d5e309c311835a807f13dc22a402f966a2b3c2198b38804b00042e18711078d00062d58c69014a000443684e509c60d0c6b28607004a)))) (q (q (ReplayFast.packedGroup 6 0x14f439440838b42163a040c4770b7101e600c83bb064216e203ac1ef1796317200cc3c700e601d45de8a2d00ea17f430582b508fe100c20584090b4e0ac40348085009e16342c48019123e07ac6284075878e167c341847f021201cc2e08a2d0786019c0348085009e163403a8d3b03d601e400c40758b1a16242e281ef002e31441aa40738bfa0b1c03a807308fa182c0108081043e085c0298c190b11020603982c70bfa182c03a808104160f1a040c0210b420b1c10d8a6100a61bd42c440798fd6151a03bc28b030101ce03a82c70bfa11dc1d980770c160b1c2d0802110de1a9c5cc898100a601ca03bc075076e0ecc23b82c7002600341378c2510de2e644c088e700a6087c2fe89e9180501d638e85b90bfa0b1c5b3847880e70b1c10d821f07960784678405d88a625940bf404d86ea0582025c14b0db9010613a834d08ae02d4202822d0796017466183c2807333d45f983ac805b344454b40298296093a013c38b17ad008e6858942803b2ad455c81bf14d5005645a88471a722cea001c01514fa001c1b58003156e007403e80410c4e19240028128800f001458680071612005453e8d45004e187c31084a50cda00b45db848f1621001e0018ab7002a29f400e8007062e0d841e683e91622008c0a68b0e8047001c18b8361124e2f5c01180cf000e0fa4588801514fa01f458a83cd09d62b2c09a803900522c0411481370c2a2c1c0e189df04e60b9c42984e1007a08244084039802a29f403e8b15000a2bfc4fe822f0aea28d2014cb15000e0fa4588801514fa01f42758029026e2c1a014c06d060a20ac10282070b7a196c3014015800e01e40718b0f000e00145868003156e2c24014831306f6104c19786930d1e1a54233866d0c6a144c2a4801507222c4c0a58451094a051a00ac0051635001e5858073161e01340658a7d06f2000c55b801d0276001458683d700fa01d4020843d0c4218fc00380c5011a02aa003cb0b00e62c3c0268007002a032c53e837900062adc00e807d0082187c3108c390cda012c5848039027605ac4e189c5018201dc5578037039a0bfc41c4077809a04ec5858005161a000c55b859315b20c0c32f4015961601cc587804d000a2c341eb84a506e6005403ac003156e00744044073819e0132003c04d019e04540398007155d01ce0018b0b161e01cc53e8379156e007408a8005161a0f5c08f8ad9012201f402086210c4e18fc32480a9087a0fca039c0cb009b2c2c565804d085e038c587406187da33aa026ca7d0822000c55b801d000a2c3458583d700fa1892025c005161a351403e80be805b10ac0f98bb68037028c6a2400998421262002c0091612001401c801b14fa01f46a2861f029e008c0168b0b07c60c7c2f9838f1626033c565804b00e2210c61d812b027a2c4456c8381160e0f4c359823503ea0b5c58a855d01f6119c1df404b800a006c0168b0b07c634a42f9838f019e2b2c0048b0914fa3514311806b14fa01f401c804b160e04cc506804d075a142457f404b849203fa016c0091612006c53e8d450c4e192403e80090bea2c22011c003156e023c039401b81c60012004c00500062adc1e08aaf01022c2c003811715b2033c5658433093e2c42002c009000a2c4403b8b0e801300140118b10800b000c55b8075155e2c3c1e08b09000a29f46a286210c660dbc585801b03190016587800500962c2a002c075155e00b402c805b00062adc58783c11612104c014837b085200140048ad901220c7c0308ae101061b6c3a28643072218ec58984d10665020e5848b0f06f6032c565812d01060e4413b8bab1602207c58a408380062adc5708b0f1612104c2148b1309d217c4268888b106a052c0778ba710fd018603a8aaf01ba00b60018075155e0f045848039156e002456c8091005a044c02e402d80062adc587802d14fa3514310863f181100160028075155e000c55b80290105001603a8aaf00c2194c3118641000a020e1e08b08800b00e4421800500062adc0048ad9012201d45578b0f0db604540418d4514f9020e0168c5503ba0edc5f682c080c304fc01c8843000a119c1518003156e002456c8091161e03ec07c8061025a04bc08a8acb160e0b84065816b035229f2002c075155e2c3c0018ab700720f045848843000a2e74585836f0c76189c2178d45159600560658a7c800b15240018ab7161e01d455783c11612104c01482a300122b640488039044207a457f8015015218f433280050132075c583816d02e207dc37a8ae11a2e2f1200ac00900ea2abc08a83b9002a16cc5f68cff005a00d44ef401580d62474120400980ea2abc01c808316220f9423b814500e2002408a82af021e004c0068015013e01744ee88c903ba0b1c37a823b140222da004cb0f00ea2abc0418b1107ca11dc1e08b0906f6000c55b84130052051401c8071010e2b2c04786db0c7a190c332863b085e2c2c1fa832f0012026408f86bc8133152411082a303d2076457f408780ea2abc0418b11023e0272041cb0f004601de065809880eb000c55b807515b2045c003407580ea008c5888b0f01062c2c0038115013a01da041c07500462c4453e800301062b640038115013a03a2041c003156e045c31c809a80eb01d426d8079807213fa03acb0b161e012e065807680472c3c0018ab714fa00740ba400780f2) (q (ReplayFast.packedGroup 6 0xaaa041c80102962d12040c0430bc100261dd8009121d01fe2ea85e7081a0bda03cc4b9107d01de18382f680eb24a407b4073803a21da038c83913a6000a032cc3f06950066384801880c714ec62b403b8a6e183429387db07120c5c1668b02807312e41a3403599f61392012c2510b11007601c85c3003a009401d854109c20f2c363860b00a2000401a404986d20394176403b8b0a11242c6801d0b8601245da81630612321401d83ca8093083c017c00113d1009629f802509c633542c6802f00772fe402483e71a7900be29f858d0116335400e85c30dc20c241078716804b14fc00e85ab0b4a17b42c684490dc2083c4de401d803a14fc2308950803b01c42568167003a01c40aa816502ba10ec07180e5019e115c06c80f113d216142a085210b12092c3ff80390b8600bc52b825311ce084c28b802507c6112c1e5810f065200ec14681ab0b8e018c2f28ca30dfa03f41fe86b5082e2142031c75b00ca21f201dc02b007500be3af8a2c803b01c40b3815502ca057401c84ad0f96117c07180e5019e007451685b901e20b444f4401d8ffe266c01c85c314ae068c28b858300c600ac1398261051a31a445e824713a233041e380a10b0200bc0b6848b079a29cc00e808f017a191c3388c33180e01cc14a850900fe2b6a039ca83163e06fc5734063933622d44ef8a73003a22f412389d11a42023c050858104e6122c1e6887d017a0d645ca8b29151e018c590407182ba05540b384ab00e6059460c8cf3064215041f68071048e170c08c807700ea094203bc219145e10fc1ed407580ee255a039c1670b1205540ae85c300e6255c24a807500ef0014168407582aa239a039c4a319ea0f9401240658b9a174408b8aba8077302c42386fa807300e43988588807300e42fd85c30612340201cc5c3128212e40d182050b06158200cccfd13dd001e036806500d604fc61d847a800b01cc2fe800700ea065c42285c313d21d946b380050b7220cc23c83c30566169c270831b0eb2020a002c00700e601d40cb80050786138439e858c800b01dc2fe800700e601d40cb89e90b8628643b28bd50766277400c85350a7e001463084a104be00ea002c02b17ea0a8445a80390342001200cc0190fb2039a03bc073000e01d40cb876517aa01dc03c89dd0b7101e6039800700ea17f40cb807713d2359c2e18a190eca2f544198495092e0d8419280351ae200640d380e712fa146201ac4e10a6a0f2c01a859080ef103c27083c280eb17f408182c909ee182c2d08696807730fc3a9401982ee01d2003c0190eca006446f87ff00e6001c01d85b9010500ee3ff8477010500e601587a6800f00642e18a19007200ac49287ff0bfa20cc03b82a1116a01e400385b10b4a12ec01d8d1919d2021c00140078ffe170c50c802b106601dc45a82a1124a1394273833d06a233a40408087000e06c44e98198810f06d427940819252160c528800280f300643ff80390b86286401585fd106601dc45a82a113d224940398987064233a4315807909ce0d440cf8bb3005a1ae40cc83c707660a9203cc5c3143200ec26f80b7005901de2e18a191912335401dc6b9175d00e600c88df0ffe01cc041801900760d444c385c314321ffc03983b30b72277401c8061012500e60cc82a50b12022c01c403b8032261c3ff83c309ce0f2c1d985b913ba16940a48cb9187e01c45d788fb0ea500662fe8019011a02441db85b913ba0c9403c803b0102099c3a9828b05ca01dc2db867309fa1612040c0790b720c9404084750b1a12d42888584810302c40de403b80e600ec027c8270ff500ee00c808d012216e4190804f00e60064046803b012216e41db89dd0ea60b941e583b3187e01e450c80810cb2279404340818bfa0064046807301220edc2dc89dd064a01e401d8753009e0f2c04082670a8e0fc4049c82b0b11020613385fd0a8a175c4a4853b0992003c3f387008077013c04c8019011a02442dc83b713ba01e450c80810796024c35c82c3033209bc01d8031064200ac04d82a10e6a2b5c55681171569026e1ca85830a762904062809b04b9024e2c48019011a02442dc83b713ba01e450c80730126155c4c44093809e0f2c04c8019011a02442dc83b713ba01e450c82c3033209bc1a285850796162441880c50125026e255816a8127026c4968ad715de2b9c57b8ac714ee024c03e83d511f1026e150853b0bd2358c0ea87d4809f026400c808d012216e41db89dd00f201cc027809b013a162404282e31471027603c8a190d722d6c161404f8122006404685b9076e277403c83b304ce1d4c61f8cb9009e02140c385d91232163427c8588813701cc00c808d0102024404c85b9076e277403c8a19013602143a88b890b06201c62a83c102d612ac39782a1177617cc1b487d4813701cc00c808d0102315404883c1013216e41db89dd00f228641d985890d72066402780710afe05ac25581f906ca097204cc019011a024409f85b881230f1c00c807301021daa046c3bb129a24142b18b810551020e1e38cb9145902060818bbd00f318242d08b98803302043048019077616e4192807900e60ecc0418237186d020e2fe81ef139e32744d18588810317f45e78019077601cc040860b0b420c9c0f385b910de1b141d982bd130201e41db808302d21684193800f010e07341e5408786aa) (ReplayFast.packedGroup 6 0x252c4d08133179900de2e1804e8053007c2c685890b8601b402f82f10041008e01187d5070a008c3ea801f0b1a16241b9837b11c60e544704023804600a447187d5006e0db44704037804600dc2e185c1066e151c47840378b86171401180370dde007c2e186091196087c02740378b86171400f88d7006e16342c483550a060bc446781b31195008e0148085149617142e084650956006e0238023003e1634025807100fa022c4b4838f0726258c00d895e8117033c01180cd143901c6023802300e1012e0238023003e16242c68501009601c646180cf11d1012e3ea8d51019e0ddc4b14047803e16342c485c3008e0bc4036828f009623b450481b913ad012e219804a80db0fac376404b803e280c47181b91399011e00f85890b1a170c30480210a06274402f8217009e26c421989a6804710ec2e284ad0b820742010c0210046232c0dc8990804706fc5644021803e235c4cc81b5137d007e011802100e2170c0cb806d0046007c014c5f3008e183a00fc02900461f542e185c10b8a022c1c38385149e292c23280210b0612940cb8a53134e012c1ea801f0e75022e011808586ee1f52014c5c303ee065c011802900e302240c2402983ee00a402585c300db013c465404b80461f5402583770c1e2452025c08500461f542e085c506ee0e140258b5d14962e8c0ae84648097008c2f98047863a0f0a014c5c303ee00a404f8237137900a6011804709b6183c01487d517b60ddc46981fd119500a64d381fd13d5008e0118029047608e405485990b422df2011c30b004601a402588da80d3032c1c8839901b5012e0ad830506160dac2e185a10c121714034899d0dca065c601804b17e224340fb8c3d00e22f9408b897a80d3059c182830b004616642d085c10b8a06dc50e872b071e033c50a8a1705220f4403e81b506e2000c2758c0a805300845da402380da022c011804300d2289401480e5015500a65fe8486804700a46a980230652026a011c5c50b86015c44685c50b86015c0e785cb0bc61bf435a80b1055a008a058c5c5055a299c443406985322892014c02900d2315c69486d9078500a60368029029628940728a5e80db1704401406980da01a424340ab8052052c52f40a98042170415085c3032e027e027899c801700a40054099850a12b2048cb69012200842ce865502b1024612981de80ff02cc0e5801480eb113404f404d81021bf42dd84d6807717dc2ac402f8bfa170c0028b848003165401d853f1ade00042ea802e8003013429f803b1ade00042f581f10c01013614f803b003a026424c403b809a0104067804d0a7e00045d8829f0bda026414d803b08ea02c40548041003a20ac03a404d8a7e3374058800119ea14fc01d81a70162000429f803b0a861944054847517e6286c00e807f009a050c1d3831080ff14fc058800111fa00ec2a1865101522fcc50d801d11a2161c4228cab074e227c30e82d504662a24247809080eb01fc13d88148003000400385a50bda03942f54001800e13943b880010dc10056003854d002a01d463e858a802b02cc66682a10056001c2e182eb108e005429c84b7000e02cc1508b3b10fa02e40558387151502e61508b3b0006096c0dd8b26802b0bac4238a13002a176c1388003116a0bac423801516761a6c2778b3c805f220c0d34007805e001c27082150795029612d8d46800f150400385350a7e02ec08c801d08d202f405280b30886092c19482ad017222d42e58ca310bd02e62e787c705fa328c343887d17ce224a052c21903b6162416983c6800f02ec1e580bb003a02cc052833d06a202f405c83c7017e0ecc11f800711cd02fe10883be817302ec05e80b90b1102f62a0853f078e0eec34685670b06081420c40bb8176014c05285350166007401782130b1204840b540bb8002170c342860a8173160c4d240b3859600ba058c53f0b1902b62fb871881570a245ec84e68153168c5ed84e8813b02741b440a38b7630b430940a181021bf42dd82590c61027e22788868103172c040409d81be0bb204dc39f01c60e6a04cccaf0b8214fc2f68d0d14b2169c2d28c89006a21140ca8cab120a001408583b3034d024e22e80408123024444d889d181a1b54325809313962062049c091113615b40c5889d0a5627d43f38881055a09e2048c89d06d614fc66e847510321034211408f821616c42b24055891a2d8407583a50cf900fe0478057008600fc0598c8f0fea1f5402a87fd02360d641948437128a1fb2047c08f0e6d00fe0fb82ad011e15b43fa87370dd217dc2fc87ed007e1ee2047c18b022a055c021856d06c612243fa408782f6085a039c3db06e61d52016c087005901c649b89390c15010614f85f10a8a14fc0208a8117921f543d487fb06b2068427880710ee5012e165830d0406215a020ca810ff900a6020804b185a00a2025c447011e012c048856904aa01ca048c04b011e09543a6408f8aaa023c2208983008215a4014408f81720074025c50d0e92012c21d878e809710ec020814b00961d0c17d86f904ca0ca4214404b88760d342144041811e05740208091011e10ec2e582310eba012c19485be8083024404784470126010412a887681270074061409181221d3404880930876177421f895d0652172c02540938122023c00e86f8812310ec4b2816e811f11143fa408d8a7a))) (q (q (ReplayFast.packedGroup 6 0x11c00780570086002c26585dd00a20eec00280491a76002400680590e3e023c502854713a200f4018834f0bba14342328aa8801317ec053823f1a4a243c16c8009106e2f0c2d2806f00be0a5a028c057001e011c01c800b009f1fb43fa80810dfa1b0c026c055007500e600785fb0016132c2ee826d0072013402982130b1a16242a38c6d0af501362ee84cb0016003c0238057007e0134136810501020f2c1e383b5009e057c2c485850726231c473404f8e0e19ac479824b05fa1f1a026c0210bf600e4082826d1806085410782db079616342bc8547050a1d02024c1e31209011e0058091001d00fe00785fb0092002a007c03f00ae020437e86d70106062437388010ad2002c259804314160ca42ad805b0042003a01fc0570086020437e86d71002282c194800b0796084c080403b8e6e11c43dc400b8ee6002c27a803b0086020437e856d0cde1b5c265804f100225d426e87fd06520f2c1008ab28077002c27a80810dfa1b5c02184cb009e2d12005c00b02ba01da005c00b05a200ec2b4856d00d21e5a01dc00b05a2055c04086fd0dae010c01d8a0b00d2200201dc00b05a2055c04086fd0dce16ec194803f1002016c3f6803b0e4a011c38d403f974e003e135804c801701b4005815701021bf400780050b2e063c12b400f80160144007801f000a00fc0ab80810e0a19a43c687910e9212a4390400f88ae30ac0f584c70f06003a028c075001617fc002807908ae014203cc7ed0bee055c04086fd0b7600fc24283e10c6101d6005815701021bfc03684cb0f0a028c002818e80db002c03b815700da01d42338483014101b60ab80810dfa1ad42658ba1072e00143f687270faa117c04c400b80da002a03bc03f0ee501d600287ec801f115c00740738ee61ea43e381c50ff901c63f685fd00c1006e00d808680bf006c0c0405d8036246a02dc01b12ad014600d88728093006c5cb40398036182a00fc459191e007c22d865900e2315447a8048803f014421282550682054c25e812518e6116c21085ad07f6323c01c865907860e9402d805f00ba015c00f405d80360bac24c87ed0d32211c4598b7516a6134c3718af880b70d041e18659084a116c2108405077e16b45e7821316f500e601b8425068200e4229861b00ba27b41e58097080e1d9a01cc4250fda17dc1a080390d32133402d845b0e86054c210809707f60f0c1d2846f0cce01cc639860480e70d043c981eb0cb22acc155405b80a201fc0094039803610940288057143200ac01c801f803e02542a98b2b1035014600d834108b62e7c3a180af084202d42d385b500a212bc32c83c300b615740f18c550ea219e420a405b80a21d0c1a0845b1566016a038c341173e116c32c808d0a9d014622d83410e86014402dc0d50829014600d834108b61e1c61584210b6a16c42d685a7034a09f4433404986821052019c34b03ca019437a84ec805f0d343ea8ba90be6027200ac0710faa00740248075055a00bc0a58801185a30c42b585dd002a1dca017c0710bba12e401780b3000e01fc27183a105420bac02d865716761ce45a4402f80e200bc29a80330c6e2f54248804903121f5400e80750a42281c2ef87030cc205f43fe87a903420be40e340338faa01c400e804900ea00bc29a8521140e177c37e86b506522a14038802f0a6a12e432b84e102fa1774024801d0faa0eec57483c70e56160c5178072805f01c41d0801b00e21d1c25c85fb0bba012402887d5003a01d432b802f0b1a00cc03b402f940e1d1c194802f0bc61fb437e86b513921f8a024c071011601e429a807d0972248c5ea849109c21f5405b8048811701c403e85dd00a2022c13a8be31665022e015807100f214d45208bfa80f3006c038833f0bba01f40288967108a01e404585b10b5616944f18274811720fc038407d80e2177400a800700f101c602b87fa80db0b24034c01b1281018600d8b7880bf006c45d405b8faa14ac3ea85331169012e17687d4808f26ac430403780362ef2007c00f185500a619687d4801f006c2ff8a570c1621cc398800e804b05dc422810c8043006c52b40138a82249449f8539068612e43bb83ca801f131c009800f115e1004168401f84e6055c3fd401b8096007c070801a803f006c071801f0b1a28740128021142d009600d839507222854011c37b0fa9008600d801f0b1a0dcc03487d48037167c012801b08fe00da00dc01f004600a4023801b0b86182402d84ab073a0f041a28cb30041016e00d801f0b120fb413f40378036007c2c483ed0509009600d803708ee051400f8024806f00dc0368cad078d00de00d8145004600a42ce8599008e146c00f85c30b4218242cf85650096018415d805b006e065c601821b14c6047c0854037803e18244658217006d016e02f8023005216742cc80470a36006c2b2804b00c2051402d806d808e008202dc6090b420aec00f85c30b3e00f40cb8c031966016c0858a6280bf008c014859d0b32011c28d801b0aca012c030836b00fa0e7402f81b9139a271c1e88227179a000c09980d3129d017e0118029073a16742cc80470a36006c2b2804b00c20dac00f8a0313fe27844df83d104562f344fd813301a62552025c01f0b11011e014802306d6007c304858d0b1214f41478c0113a2085c01b88cb1332269c03e8995133a0f4411182870506) (ReplayFast.packedGroup 5 0x1ff2008c01100da06ba008c0490015003e00186fb005a016a005c03b001e014401280110046004c005808917b6011420e8b3e80230044021803c80231ff400882dd002206bc023803c8023000c0d0803d008e1ea2007c0250076014400785890a022d1c0058015033e2d02007c0510076002c0448bdb008a2d0400880150b91002e005807d004e00645a3400b801e008c0058a8c801f2d040078a9280fb004c0428a9280f30a4c146826700d101ce1a9803e801300746b640078012001a031c00900e50016031800480ef002450d407586ba0012037c0090c0501b60048acc80d300245b940658012145a02dc009063101665b2800480af002467a405580121baa029cbc1000901462f88004809f0a74002404d88c60012024c4610009011e2eb800480871754002404180120baa01fc0090f8d00f62f7800480630f2c0188d1a80770bd4002403988ba0012000c005001200043e387fb08ba1f9c30687a900e61ff42e981a100421ee41a98280805f00743fd4009800a002400087fa801300140b3802f055a00e401d8029008210ec01e850f146632c4400800907fe0afa01ec0050052010421d8a670d6e193c3b98029001a27da01dc02f0fc500e66548004806b09944004033995e0012017c093000900ae29d8004804b1834002401f8a8a001200ec001000900660058a8e802b0db43ea401386e61f52007c37f0fa9003629887d480170e143ea40098bfa1fb2003c2c7014a003410640059006001c00285dd133e004a003c013001602cc002800b001e0074003871d009d001e0078015003a1fd4002800b000e153425c8c6901021bf4361804d00121fb2007c015000a002c00981ad0bba1ea43fe81a1000602cc150400b80161fec00c80050972007447286fd0d6a003c31b884b12462ee2007c773001e001400c88e50e0e19ac00f810719261f1a00fc019000a007447286fd0d861fd45a683bb00761fb200cc0150016010c294800f0fed00560098005097e1ffc29a8ab3006a00646554005802619dc015801f000a00bc3f6801501021bf4361803b0fe9001600280130166005401580050026099c4bb82c518360b7c2408c7902820a5c2d28025124500ae0158015800a004c0598015001e2eb449f402b800a004c05980810dfa00bc15685bb100230b43ef8772800b004c00280330056001c04087070cd625c43e3403381da2002002c02b01021bf42dd8033014218c400287b6806700bc01580810dfe16ec15687f5015a007c3f6402f803a004a00fc013003e100c49a834d016e00ba009c00b0ff5003e0098014801b1c240f280650066131435d83b50af20fba005c03f0072)) (q (ReplayFast.packedGroup 4 0x600087a9002600143fe84b1001e1f8c014800d007e282c26c88010312001c03987b90dee002c008c24b19b100260008013000a1ff4258800f0fc600a4006803f00061ea40048a0b09b220040c481bf000e1bdc3dc4009800200143fe800f00061ea400987e300520034265803f0daa19d43258d0f09861ee4008856f001200d2009c0050006018a008c00100421ebc131848300e1003e00f8d530002007c00287f50006013423a87e30f521ff40d0843d0a4a2c72002c04300a600ac021805900020ab400680051002099401487e280171494258807a801317ec41488d5058e0794004806f0b6216cc2d284cf003500265c6882911aa079403b85b30271000e0278033001e004c00480f10006002c00a8011051a01ac032401584d216d4023805f198226ca005c003008e0a4c148824500d10026001800b009a004c0788039008e099c02e82930522012c0048cec8027002c01c804d0006011c0688a2f0026099c149829119da005c1e5801d0789004e001800b01a20134517804700260a442d7807500ce035a009c055001601340c240118006011c00580cf00f1003e067800a800700cc005804d00060044078801d00c200dc0cb8c0113be015c1b3867b001d00460058039009a00745178030801f010400740038066004400187a90342) (ReplayFast.packedGroup 1 0x5e000c004800f000a1ff400687a90342000436a86df0c96198c26180110391))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24774 : (runProg 6 (evenMask 217) (s24774,get4 s24774 0) p24774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h63 h64 h76 h80 h84 h90 h102 h104 h107 h110 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s24774 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5414 u26 26) u63 63) u90 90) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u30 30),Z6500,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u57 (R u43 Z2095 43) 57),(R u62 Z3181 62)⟩,⟨⟨(R u71 Z361 71),(R (R Z5767 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z6814,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u62 Z2351 62),Z3611⟩,⟨⟨Z632,Z6046,Z632,Z632⟩,⟨Z1637,(R Z7578 u28 28),Z1637,Z1637⟩,Z2645,Z3861⟩,⟨⟨(R u65 Z853 65),Z6264,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1834,(R Z2877 u127 127),Z5242⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5498 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R Z6558 u28 28),Z1129,Z1129⟩,(R Z2183 u110 110),Z3352⟩,⟨⟨(R u65 Z431 65),(R (R Z5837 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6859,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2452 u107 107) u127 127),Z3651⟩,⟨⟨Z683,Z6098,Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z7645 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2666,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u20 Z926 20),Z6366,(R u20 Z926 20),(R u20 Z926 20)⟩,(R Z1869 u104 104),(R u121 Z2953 121),(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5577,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1169 71),Z6620,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u43 Z2245 43),Z3415⟩,⟨⟨(R u76 Z522 76),Z5960,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1498,(R Z7178 u28 28),Z1498,Z1498⟩,(R u121 Z2547 121),Z3733⟩,⟨⟨(R u71 Z742 71),Z6148,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1749 102),(R Z7744 u28 28),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u120 Z2704 120),Z4983⟩,⟨⟨(R u20 Z986 20),Z6408,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u102 Z1957 102),(R u126 (R u121 Z2992 121) 126),(R (R Z5345 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5649 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z6702,Z1235,Z1235⟩,(R u76 Z2287 76),Z3512⟩,⟨⟨(R u80 (R u76 Z589 76) 80),Z5998,(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1581,(R Z7491 u28 28),Z1581,Z1581⟩,Z2602,Z3784⟩,⟨⟨(R u80 Z799 80),Z6204,(R u80 Z799 80),(R u80 Z799 80)⟩,(R (R Z1813 u67 67) u107 107),(R Z2767 u118 118),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z1054,Z6450,Z1054,Z1054⟩,(R u7 Z1997 7),(R (R Z3093 u28 28) u64 64),(R (R Z5380 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5426,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,Z6522,Z1107,Z1107⟩,(R u121 Z2126 121),(R u126 Z3206 126)⟩,⟨⟨(R u71 Z366 71),Z5775,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1384,Z6835,Z1384,Z1384⟩,(R u62 Z2364 62),Z3616⟩,⟨⟨Z644,Z6056,Z644,Z644⟩,⟨(R u80 Z1646 80),(R Z7589 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2649,Z3866⟩,⟨⟨Z864,Z6280,Z864,Z864⟩,Z1846,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5509,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z6566 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2188 u110 110),Z3372⟩,⟨⟨(R Z462 u12 12),(R (R Z5852 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),Z6879,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2477 u16 16) u64 64),Z3668⟩,⟨⟨(R Z703 u110 110),Z6106,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1712,(R Z7690 u28 28),Z1712,Z1712⟩,(R u20 Z2675 20),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6376,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z2957 121),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5591,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1175 71),Z6632,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2253,Z3425⟩,⟨⟨(R u76 Z574 76),Z5968,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u126 Z1536 126),Z7216,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2556,Z3754⟩,⟨⟨(R u71 Z749 71),Z6172,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,(R Z7752 u28 28),Z1753,Z1753⟩,Z2719,Z5015⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z6416,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),(R u57 Z3020 57),(R (R Z5353 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5671 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),(R Z6721 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2299,Z3521⟩,⟨⟨(R u76 Z596 76),Z6014,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1600,(R Z7512 u28 28),Z1600,Z1600⟩,(R Z2612 u118 118),Z3805⟩,⟨⟨(R u80 Z804 80),Z6218,(R u80 Z804 80),(R u80 Z804 80)⟩,(R (R Z1817 u67 67) u107 107),(R u62 Z2777 62),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z1064,Z6460,Z1064,Z1064⟩,(R u71 Z2021 71),Z3117,(R (R Z5392 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5442 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z6534 u28 28),Z1114,Z1114⟩,Z2145,Z3322⟩,⟨⟨(R u1 Z392 1),(R (R Z5785 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1390,(R Z6842 u28 28),Z1390,Z1390⟩,(R u43 Z2408 43),Z3633⟩,⟨⟨(R Z650 u69 69),Z6070,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1663 1),(R Z7594 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2657,Z3875⟩,⟨⟨Z897,Z6350,Z897,Z897⟩,Z1854,(R u57 Z2939 57),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5520 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z6580,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u43 Z2202 43),Z3382⟩,⟨⟨Z473,(R (R Z5859 u63 63) u127 127),Z473,Z473⟩,⟨Z1478,(R Z6994 u28 28),Z1478,Z1478⟩,(R u57 Z2509 57),Z3694⟩,⟨⟨(R u7 Z720 7),Z6122,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),(R Z7696 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u20 Z2682 20),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),Z6390,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u102 Z1898 102),(R u121 Z2961 121),(R (R Z5332 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5616 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1206 u56 56),Z6648,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2268 u12 12),Z3443⟩,⟨⟨(R u76 Z581 76),Z5980,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1547 u90 90),(R Z7253 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2576,Z3762⟩,⟨⟨(R u80 Z788 80),Z6184,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u102 Z1757 102),(R Z7766 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2732,Z5034⟩,⟨⟨Z1038,Z6428,Z1038,Z1038⟩,(R u40 (R u7 Z1984 7) 40),(R u57 Z3033 57),(R (R Z5358 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5692 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1282 u90 90),Z6753,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2318,Z3550⟩,⟨⟨Z615,Z6022,Z615,Z615⟩,⟨(R Z1604 u127 127),(R Z7524 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2623,Z3824⟩,⟨⟨(R u1 Z817 1),Z6232,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1822,(R (R Z2849 u56 56) u63 63),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z1073 u69 69),Z6478,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R (R u40 (R Z2051 u38 38) 40) u56 56),(R Z3123 u128 128),(R (R Z5398 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5487 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1125 u118 118),(R Z6544 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2159,Z3328⟩,⟨⟨(R u65 Z421 65),(R (R Z5822 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1426 76),Z6849,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2448 u107 107) u127 127),Z3642⟩,⟨⟨(R (R Z675 u16 16) u30 30),Z6086,(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R u65 Z1692 65),Z7605,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2662,Z3881⟩,⟨⟨(R Z913 u84 84),Z6358,(R Z913 u84 84),(R Z913 u84 84)⟩,Z1864,(R u121 Z2949 121),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z6600,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2213 43),Z3388⟩,⟨⟨(R Z491 u90 90),Z5906,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R Z7118 u28 28),Z1490,Z1490⟩,(R u121 Z2538 121),Z3713⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6132 u28 28),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1741,(R Z7738 u28 28),Z1741,Z1741⟩,Z2695,Z4954⟩,⟨⟨(R u20 Z976 20),Z6398,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u102 Z1903 102),Z2965,(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5637 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1223 120),Z6668,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2282,Z3452⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5988,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1574,(R Z7322 u28 28),Z1574,Z1574⟩,Z2584,Z3778⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z6194 u28 28),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u43 Z1773 43),Z7799,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2741,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R Z1049 u5 5),Z6440,(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u7 Z1992 7),(R u121 Z3059 121),(R (R Z5375 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u40 (R u7 Z338 7) 40),Z5700,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1355,Z6799,Z1355,Z1355⟩,(R Z2342 u110 110),Z3589⟩,⟨⟨(R Z624 u5 5),Z6034,(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z7536,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2640,Z3854⟩,⟨⟨(R u65 Z845 65),Z6252,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1827,(R u120 Z2854 120),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1077,Z6492,Z1077,Z1077⟩,(R (R u40 Z2055 40) u56 56),(R u62 (R u57 Z3131 57) 62),(R (R Z5406 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,Z6506,Z1103,Z1103⟩,(R u121 Z2115 121),(R u62 Z3191 62)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5768,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1372,(R Z6819 u28 28),Z1372,Z1372⟩,(R u62 Z2354 62),Z3613⟩,⟨⟨Z635,Z6048,Z635,Z635⟩,⟨(R u80 Z1638 80),Z7581,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2646,Z3862⟩,⟨⟨(R u65 Z854 65),Z6268,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u40 Z1835 40),(R u120 Z2911 120),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5502 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R Z6560 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2185 u110 110),Z3353⟩,⟨⟨Z436,(R (R Z5842 u63 63) u127 127),Z436,Z436⟩,⟨Z1447,Z6865,Z1447,Z1447⟩,(R (R Z2453 u107 107) u127 127),Z3661⟩,⟨⟨(R u80 Z689 80),Z6100,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1701 65),Z7683,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2668,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),Z6368,(R Z943 u3 3),(R Z943 u3 3)⟩,(R Z1870 u104 104),(R u121 Z2954 121),(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5580 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u71 Z1171 71),Z6622,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u43 Z2247 43),Z3420⟩,⟨⟨(R u76 Z525 76),Z5962,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1499,Z7202,Z1499,Z1499⟩,(R u121 Z2548 121),Z3735⟩,⟨⟨(R u71 Z745 71),Z6154,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1750 102),(R Z7746 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2706,Z4984⟩,⟨⟨(R u20 Z989 20),(R Z6410 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R u126 (R u121 Z2996 121) 126),(R (R Z5346 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5652 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u57 Z1248 57),Z6704,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u76 Z2288 76),Z3515⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z6002,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1582,Z7494,Z1582,Z1582⟩,(R Z2607 u118 118),Z3789⟩,⟨⟨(R u80 Z800 80),Z6206,(R u80 Z800 80),(R u80 Z800 80)⟩,(R Z1814 u67 67),(R Z2769 u118 118),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z1056,Z6452,Z1056,Z1056⟩,(R u71 Z2016 71),(R (R Z3094 u28 28) u64 64),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5427,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1108,Z6524,Z1108,Z1108⟩,(R u121 Z2128 121),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5777,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1385,(R Z6839 u28 28),Z1385,Z1385⟩,(R u62 Z2367 62),Z3619⟩,⟨⟨(R Z646 u69 69),Z6060,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u80 Z1649 80),(R Z7590 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2651,Z3868⟩,⟨⟨(R u20 Z877 20),Z6284,(R u20 Z877 20),(R u20 Z877 20)⟩,Z1847,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z5285⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5513,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),(R Z6568 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2194 43),Z3373⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5855,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1470 u30 30),Z6881,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u80 Z2487 80),Z3689⟩,⟨⟨Z705,Z6114,Z705,Z705⟩,⟨Z1720,(R Z7691 u28 28),Z1720,Z1720⟩,(R u20 Z2676 20),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6378,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z1894 u5 5) u38 38),(R u121 Z2958 121),(R (R Z5327 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5597 u63 63) u127 127),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1182,Z6638,Z1182,Z1182⟩,Z2254,Z3427⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z5974,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u126 Z1541 126),(R Z7217 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2560,Z3756⟩,⟨⟨(R u71 Z751 71),Z6178,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,(R Z7753 u28 28),Z1754,Z1754⟩,Z2722,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1023,Z6418,Z1023,Z1023⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R u57 (R u43 Z3021 43) 57),(R (R Z5355 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5686 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z6738 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2308,Z3522⟩,⟨⟨Z599,Z6016,Z599,Z599⟩,⟨(R Z1601 u127 127),Z7515,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2613,Z3806⟩,⟨⟨(R u80 Z808 80),Z6224,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1818,(R u62 Z2781 62),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z1067,Z6466,Z1067,Z1067⟩,(R u71 Z2022 71),(R Z3118 u128 128),(R (R Z5395 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R Z6536 u28 28),Z1116,Z1116⟩,Z2151,Z3323⟩,⟨⟨(R u1 Z398 1),(R (R Z5788 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1391,(R Z6844 u28 28),Z1391,Z1391⟩,(R Z2425 u63 63),Z3635⟩,⟨⟨(R Z651 u69 69),Z6072,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1666 1),(R Z7595 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2658,Z3876⟩,⟨⟨Z909,Z6352,Z909,Z909⟩,Z1858,(R u57 Z2942 57),Z5301⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5531 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z6586,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u43 Z2207 43),Z3384⟩,⟨⟨(R u76 Z479 76),(R (R Z5862 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1479,Z7032,Z1479,Z1479⟩,(R u57 Z2512 57),Z3696⟩,⟨⟨(R u7 Z722 7),Z6124,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1738 u38 38),Z7728,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u20 Z2686 20),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),Z6392,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u102 Z1899 102),(R u121 Z2962 121),(R (R Z5333 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5631 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u120 Z1212 120),Z6650,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2279,Z3445⟩,⟨⟨(R u76 Z582 76),Z5982,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1553,(R Z7254 u28 28),Z1553,Z1553⟩,Z2579,Z3763⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z6188,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1758,Z7773,Z1758,Z1758⟩,Z2735,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R Z1044 u5 5),Z6434,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u40 (R u7 Z1986 7) 40),(R u57 (R u43 Z3034 43) 57),(R (R Z5361 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,Z5693,Z334,Z334⟩,⟨Z1341,(R Z6754 u28 28),Z1341,Z1341⟩,Z2320,Z3559⟩,⟨⟨(R Z620 u5 5),Z6024,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1605 u127 127),(R Z7527 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2632,Z3830⟩,⟨⟨(R u1 Z823 1),Z6240,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u40 Z1823 40),(R (R Z2850 u56 56) u63 63),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R Z1074 u69 69),Z6480,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u40 (R Z2052 u38 38) 40),Z3124,(R (R Z5401 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),(R Z6548 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2164,Z3337⟩,⟨⟨(R u65 Z422 65),(R (R Z5827 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,Z6853,Z1427,Z1427⟩,(R Z2449 u107 107),Z3644⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z6090,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z7616,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2663,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6360,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z1865 u104 104),(R u121 Z2950 121),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5565 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z6602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2242,Z3390⟩,⟨⟨Z493,Z5930,Z493,Z493⟩,⟨Z1495,(R Z7130 u28 28),Z1495,Z1495⟩,(R u121 Z2541 121),Z3716⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6134,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u102 Z1743 102),(R Z7739 u28 28),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u120 Z2697 120),Z4958⟩,⟨⟨(R u20 Z977 20),Z6400,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u102 Z1905 102),(R u62 (R u57 Z2966 57) 62),(R (R Z5340 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5642 u63 63) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u120 Z1224 120),Z6672,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u76 Z2283 76),Z3456⟩,⟨⟨(R u76 Z586 76),(R Z5990 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1578 u63 63),(R Z7343 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2585,Z3780⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z6196 u28 28),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1788 u3 3),Z7828,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2744,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1050,Z6444,Z1050,Z1050⟩,(R u7 Z1993 7),(R (R Z3069 u107 107) u127 127),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5704 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z6802,Z1358,Z1358⟩,(R Z2344 u110 110),Z3591⟩,⟨⟨(R Z625 u5 5),Z6036,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7548,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,Z2642,Z3858⟩,⟨⟨(R u65 Z847 65),(R Z6254 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u40 Z1829 40),(R u120 Z2855 120),Z5222⟩,⟨⟨Z1079,(R Z6494 u28 28),Z1079,Z1079⟩,Z2083,(R u126 (R u121 Z3155 121) 126),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5423,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,Z6508,Z1104,Z1104⟩,(R u121 Z2117 121),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z363 71),Z5772,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R Z6829 u28 28),Z1373,Z1373⟩,(R u62 Z2358 62),Z3614⟩,⟨⟨Z638,Z6050,Z638,Z638⟩,⟨(R u80 Z1640 80),Z7584,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2647,Z3863⟩,⟨⟨(R u65 Z856 65),Z6272,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u40 Z1836 40),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z5271⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5505 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z6562 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2186,Z3355⟩,⟨⟨Z440,(R (R Z5846 u63 63) u127 127),Z440,Z440⟩,⟨Z1459,Z6866,Z1459,Z1459⟩,Z2454,Z3663⟩,⟨⟨(R u80 Z692 80),Z6102,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u65 Z1703 65),Z7686,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u20 Z2670 20),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z958,Z6370,Z958,Z958⟩,Z1871,(R u121 Z2955 121),(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5583 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),Z6626,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2248 43),Z3422⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5964,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1530 126),Z7204,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2550 121),Z3737⟩,⟨⟨(R u71 Z746 71),Z6160,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1751 102),(R Z7748 u28 28),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u120 Z2709 120),Z4992⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z6412 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),(R u126 (R u121 Z2997 121) 126),(R (R Z5347 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5665,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1256 u26 26),Z6708,(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R Z2289 u107 107),Z3517⟩,⟨⟨(R u80 (R u76 Z591 76) 80),Z6004,(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1590,Z7497,Z1590,Z1590⟩,(R Z2608 u118 118),Z3792⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z6208,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,(R (R Z1815 u67 67) u107 107),(R Z2770 u118 118),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨Z1058,(R Z6454 u28 28),Z1058,Z1058⟩,(R u71 Z2018 71),(R (R Z3097 u28 28) u64 64),(R (R Z5390 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5430 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z6528,Z1110,Z1110⟩,(R Z2131 u107 107),Z3318⟩,⟨⟨Z387,(R (R Z5778 u63 63) u127 127),Z387,Z387⟩,⟨Z1388,(R Z6840 u28 28),Z1388,Z1388⟩,Z2401,Z3620⟩,⟨⟨(R Z647 u69 69),(R Z6062 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1654 u128 128),(R Z7591 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2652,Z3873⟩,⟨⟨Z883,Z6288,Z883,Z883⟩,Z1848,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5514,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),Z6572,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2196 43),Z3375⟩,⟨⟨(R u76 Z467 76),(R (R Z5856 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1472 u30 30),(R Z6949 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3690⟩,⟨⟨(R u7 Z716 7),Z6118,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1726,(R Z7693 u28 28),Z1726,Z1726⟩,Z2680,(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6380,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R (R Z1895 u5 5) u38 38),(R u121 Z2959 121),(R (R Z5328 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5609,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u20 Z1183 20),Z6644,(R u20 Z1183 20),(R u20 Z1183 20)⟩,Z2256,Z3430⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5976,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u126 Z1542 126),(R Z7238 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2566,Z3759⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z6180,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u102 Z1755 102),(R Z7758 u28 28),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2723,Z5029⟩,⟨⟨Z1030,Z6422,Z1030,Z1030⟩,Z1977,(R u57 Z3022 57),(R (R Z5356 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5689,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z6750,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2310,Z3524⟩,⟨⟨Z606,Z6018,Z606,Z606⟩,⟨(R Z1602 u127 127),Z7518,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2619,Z3818⟩,⟨⟨Z811,Z6226,Z811,Z811⟩,(R u40 Z1819 40),(R u62 Z2790 62),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z6468,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2023 71),(R Z3119 u128 128),(R (R (R (R Z5396 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5453 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z6538 u28 28),Z1119,Z1119⟩,Z2154,Z3324⟩,⟨⟨(R u65 Z415 65),Z5817,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,(R Z6846 u28 28),Z1392,Z1392⟩,Z2429,Z3637⟩,⟨⟨Z652,Z6074,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z7596 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2660,Z3877⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6354,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1859,(R u57 Z2945 57),Z5308⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5545,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z6592,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u43 Z2208 43),Z3385⟩,⟨⟨(R u76 Z481 76),(R (R Z5868 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1481,(R Z7085 u28 28),Z1481,Z1481⟩,(R u57 Z2518 57),Z3708⟩,⟨⟨(R u7 Z723 7),Z6128,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1739 102),(R Z7734 u28 28),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u120 Z2693 120),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u20 Z973 20),Z6394,(R u20 Z973 20),(R u20 Z973 20)⟩,(R u102 Z1900 102),(R u121 Z2963 121),(R (R Z5334 u26 26) u90 90)⟩⟩,⟨⟨⟨Z290,Z5632,Z290,Z290⟩,⟨(R u120 Z1217 120),Z6652,(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2280,Z3446⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z5984,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1554,(R Z7255 u28 28),Z1554,Z1554⟩,Z2581,Z3775⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z6190,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1762,Z7780,Z1762,Z1762⟩,Z2738,Z5036⟩,⟨⟨(R Z1046 u5 5),Z6436,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u40 (R u7 Z1987 7) 40),(R u121 Z3046 121),(R (R (R (R Z5362 u26 26) u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5696,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,(R Z6769 u28 28),Z1352,Z1352⟩,Z2332,Z3572⟩,⟨⟨(R Z621 u5 5),Z6026,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1606,(R Z7529 u28 28),Z1606,Z1606⟩,Z2635,Z3833⟩,⟨⟨(R u65 Z840 65),Z6244,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u40 Z1824 40),(R Z2851 u63 63),Z5216⟩,⟨⟨(R Z1075 u69 69),Z6484,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5493 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),(R Z6554 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2166,Z3339⟩,⟨⟨(R u65 Z424 65),(R (R Z5831 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u76 Z1430 76),Z6854,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R (R Z2450 u107 107) u127 127),Z3645⟩,⟨⟨(R u80 Z679 80),Z6092,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1695 65),Z7628,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2664,Z4929⟩,⟨⟨(R Z915 u90 90),(R Z6362 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R Z1866 u104 104),(R u121 Z2951 121),(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5571 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z6604,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2243 43),Z3412⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5954,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1496,(R Z7133 u28 28),Z1496,Z1496⟩,(R u121 Z2542 121),Z3718⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6136,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u102 Z1744 102),(R Z7740 u28 28),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u120 Z2698 120),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u20 Z980 20),Z6404,(R u20 Z980 20),(R u20 Z980 20)⟩,Z1914,(R u62 (R u57 Z2970 57) 62),(R (R Z5342 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5643,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u120 Z1228 120),Z6692,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u76 Z2284 76),Z3496⟩,⟨⟨(R u76 Z587 76),(R Z5992 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1579 u63 63),(R Z7355 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2586,Z3782⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z6200,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1794,Z7830,Z1794,Z1794⟩,Z2761,(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1051,Z6446,Z1051,Z1051⟩,(R u7 Z1995 7),Z3071,(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5707 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1359,(R Z6808 u28 28),Z1359,Z1359⟩,(R Z2345 u110 110),Z3609⟩,⟨⟨Z629,Z6038,Z629,Z629⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z7562,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2643,Z3859⟩,⟨⟨(R u65 Z849 65),(R Z6256 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u40 Z1830 40),(R u120 Z2857 120),Z5227⟩,⟨⟨Z1082,(R Z6496 u28 28),Z1082,Z1082⟩,(R u57 (R u43 Z2086 43) 57),(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5425,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z6512,Z1105,Z1105⟩,(R u121 Z2119 121),(R u126 Z3199 126)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5773 u63 63) u127 127),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,Z6832,Z1375,Z1375⟩,(R u62 Z2360 62),Z3615⟩,⟨⟨Z641,Z6052,Z641,Z641⟩,⟨Z1643,(R Z7588 u28 28),Z1643,Z1643⟩,Z2648,Z3864⟩,⟨⟨Z859,Z6278,Z859,Z859⟩,(R u40 Z1837 40),(R (R u120 (R Z2926 u118 118) 120) u128 128),Z5273⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5508 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z6564 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2187 u110 110),Z3359⟩,⟨⟨Z447,(R (R Z5849 u63 63) u127 127),Z447,Z447⟩,⟨Z1461,Z6867,Z1461,Z1461⟩,(R u40 Z2459 40),Z3665⟩,⟨⟨Z695,Z6104,Z695,Z695⟩,⟨(R u65 Z1704 65),(R Z7688 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2674,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z961,Z6374,Z961,Z961⟩,Z1888,(R u121 Z2956 121),(R (R Z5325 u26 26) u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5586 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1174 71),Z6628,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2250 43),Z3424⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5966,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u126 Z1535 126),(R Z7205 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2551 121),Z3739⟩,⟨⟨(R u71 Z748 71),Z6168,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z7750 u28 28),Z1752,Z1752⟩,(R Z2716 u84 84),Z4998⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6414,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3018,(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5670,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1274 121),Z6712,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2295,Z3519⟩,⟨⟨(R u76 Z592 76),Z6008,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1591,(R Z7502 u28 28),Z1591,Z1591⟩,(R Z2611 u118 118),Z3803⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z6212,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,(R (R Z1816 u67 67) u107 107),Z2771,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z1060,(R Z6456 u28 28),Z1060,Z1060⟩,(R u71 Z2019 71),Z3107,(R (R Z5391 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5431,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1113,Z6532,Z1113,Z1113⟩,Z2136,Z3319⟩,⟨⟨(R u1 Z389 1),(R (R Z5782 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1389,(R Z6841 u28 28),Z1389,Z1389⟩,(R u43 Z2402 43),Z3632⟩,⟨⟨(R Z649 u69 69),Z6068,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1659,(R Z7593 u28 28),Z1659,Z1659⟩,Z2656,Z3874⟩,⟨⟨(R Z889 u26 26),Z6292,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1852,(R u57 Z2938 57),Z5292⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5517,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z6576,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u43 Z2198 43),Z3380⟩,⟨⟨(R u76 Z470 76),Z5858,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1475,(R Z6961 u28 28),Z1475,Z1475⟩,Z2507,Z3691⟩,⟨⟨(R u7 Z719 7),Z6120,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u38 38),(R Z7695 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u20 Z2681 20),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6386,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R Z1897 u5 5),(R u121 Z2960 121),(R (R Z5330 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z286 102),Z5610,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u20 Z1193 20),Z6646,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2259,Z3441⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z5978,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u126 Z1546 126),(R Z7248 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2572,Z3760⟩,⟨⟨(R u80 Z787 80),Z6182,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u102 Z1756 102),(R Z7764 u28 28),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2731,Z5030⟩,⟨⟨Z1032,Z6424,Z1032,Z1032⟩,(R u40 (R u7 Z1981 7) 40),(R u57 (R u43 Z3032 43) 57),(R (R Z5357 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5691,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z6751,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2316,Z3528⟩,⟨⟨Z609,Z6020,Z609,Z609⟩,⟨(R Z1603 u127 127),(R Z7522 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2620,Z3823⟩,⟨⟨(R u1 Z814 1),Z6228,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1820,Z2825,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z1072 u69 69),Z6472,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z2024 u104 104),(R Z3120 u128 128),(R (R Z5397 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5472 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u118 118),(R Z6542 u28 28),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2157,Z3326⟩,⟨⟨(R u65 Z418 65),Z5821,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,(R Z6847 u28 28),Z1393,Z1393⟩,Z2431,Z3641⟩,⟨⟨Z657,Z6076,Z657,Z657⟩,⟨(R u65 Z1689 65),Z7602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2661,Z3878⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6356,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z1860,(R u57 Z2948 57),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5560,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z6596,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u43 Z2210 43),Z3386⟩,⟨⟨Z484,(R (R Z5871 u63 63) u127 127),Z484,Z484⟩,⟨Z1487,(R Z7097 u28 28),Z1487,Z1487⟩,(R u121 Z2535 121),Z3712⟩,⟨⟨(R u7 Z725 7),(R Z6130 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,(R Z7737 u28 28),Z1740,Z1740⟩,Z2694,(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z974 20),Z6396,(R u20 Z974 20),(R u20 Z974 20)⟩,(R u102 Z1902 102),(R u121 Z2964 121),(R (R Z5336 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5634,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1222,Z6664,Z1222,Z1222⟩,(R u76 Z2281 76),Z3447⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5986,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1564,(R Z7310 u28 28),Z1564,Z1564⟩,Z2582,Z3776⟩,⟨⟨(R u80 Z794 80),Z6192,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1765,Z7794,Z1765,Z1765⟩,Z2740,Z5040⟩,⟨⟨(R Z1047 u5 5),Z6438,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u7 Z1990 7),(R u121 Z3048 121),(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5697 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1353,(R Z6796 u28 28),Z1353,Z1353⟩,Z2336,Z3579⟩,⟨⟨(R Z623 u5 5),Z6028,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7530 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2637,Z3835⟩,⟨⟨(R u65 Z843 65),Z6248,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u40 Z1825 40),(R u120 Z2852 120),Z5218⟩,⟨⟨Z1076,Z6488,Z1076,Z1076⟩,(R (R u40 (R Z2054 u38 38) 40) u56 56),(R u62 (R u57 Z3130 57) 62),(R (R Z5403 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),(R Z6556 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2177,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z5834 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1439 76),Z6856,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2451 u127 127),Z3647⟩,⟨⟨(R u80 Z680 80),Z6094,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1698 65),(R Z7633 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2665,Z4930⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6364 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z1867 u104 104),(R u121 Z2952 121),(R (R Z5319 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5576 u63 63) u127 127),Z141,Z141⟩,⟨(R u71 Z1167 71),Z6614,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2244 43),Z3413⟩,⟨⟨(R u76 Z520 76),Z5956,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1497,(R Z7135 u28 28),Z1497,Z1497⟩,(R u121 Z2544 121),Z3729⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6144,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1746,(R Z7741 u28 28),Z1746,Z1746⟩,(R u120 Z2703 120),Z4981⟩,⟨⟨(R u20 Z982 20),Z6406,(R u20 Z982 20),(R u20 Z982 20)⟩,(R Z1923 u69 69),(R u62 (R u57 Z2971 57) 62),(R (R Z5344 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5646 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),Z6694,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u76 Z2286 76),Z3501⟩,⟨⟨(R u76 Z588 76),Z5996,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1580,(R Z7359 u28 28),Z1580,Z1580⟩,Z2589,Z3783⟩,⟨⟨(R u80 Z798 80),Z6202,(R u80 Z798 80),(R u80 Z798 80)⟩,Z1797,(R Z2766 u118 118),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1053,Z6448,Z1053,Z1053⟩,(R u7 Z1996 7),(R Z3092 u64 64),(R (R Z5378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u40 (R u7 Z344 7) 40),Z5762,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1360,Z6811,Z1360,Z1360⟩,(R Z2346 u110 110),Z3610⟩,⟨⟨Z631,Z6040,Z631,Z631⟩,⟨(R u80 Z1635 80),(R Z7568 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2644,Z3860⟩,⟨⟨(R u65 Z851 65),Z6260,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u40 Z1831 40),(R u120 Z2858 120),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z1088,Z6498,Z1088,Z1088⟩,(R u57 Z2089 57),(R u126 (R u121 Z3157 121) 126),(R (R Z5413 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24774 ok24774)
