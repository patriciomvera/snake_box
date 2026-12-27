import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s26382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94563771711499) (lf 57349) (lf 57349)) (node (lf 6778363941) (lf 8486403088396713525292) (lf 6778363941) (lf 6778363941)) (node (lf 14966972615) (lf 7305604284502109274124) (lf 14966972615) (lf 14966972615)) (lf 1108019663920054450)) (node (node (lf 6346382602072256233604) (lf 1026915279751708696) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 9150566945342316298294) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 7969732111551181389844) (lf 66526426882121) (lf 66526426882121)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 8264916049926136627228) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 21072691242) (lf 9150593976835685220424) (lf 21072691242) (lf 21072691242)) (node (lf 105785658228184424395685918) (lf 7453223284083444187168) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473723)) (node (node (lf 4228128799) (lf 12214255656) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 9150612004428334268512) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 828759099868315690) (lf 16577847527) (lf 16577847527)) (lf 3482023))) (node (node (node (lf 1204363) (lf 14227767307) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1035922479141011500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1008921229322158224) (lf 7010501415318493364236) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130791)) (node (node (lf 1433759) (lf 1026930672914726936) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 119859653066816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136903762026697) (lf 7674701299961603538964) (lf 136903762026697) (lf 136903762026697)) (lf 3490073)) (node (node (lf 48930482233367) (lf 7822320292945868685340) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200686117047) (lf 17046683734) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051161) (lf 7969903254934091546656) (lf 53332690051161) (lf 53332690051161)) (lf 3162439)) (node (node (lf 14966579351) (lf 704552) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 134702523744288) (lf 1646665) (lf 1646665)) (node (lf 16711983305) (lf 972885284000301124) (lf 16711983305) (lf 16711983305)) (lf 3391869))) (node (node (node (lf 1351813) (lf 123151745466379) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 105565330604086) (lf 11611234467) (lf 11611234467)) (node (lf 51132995624981) (lf 7969849200743446724620) (lf 51132995624981) (lf 51132995624981)) (lf 1810621)) (node (node (lf 1450129) (lf 1117009263874179096) (lf 1450129) (lf 1450129)) (node (lf 20669825044) (lf 8486511185782886891584) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350219) (lf 7010510428015306260502) (lf 122610379350219) (lf 122610379350219)) (lf 3162407)) (node (node (lf 981871590588432522) (lf 8043735265026314502172) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421881) (lf 1008922871206690900) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890961569) (lf 1071957877390688292) (lf 123709890961569) (lf 123709890961569)) (lf 3391829)) (node (node (lf 123708011454623) (lf 136347495612456) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399365) (lf 134704671424600) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 8191327257303536304202) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 196619))) (node (node (node (lf 1138699) (lf 85767678558232) (lf 1138699) (lf 1138699)) (node (lf 846773498580123812) (lf 126456051843126) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232775721031) (lf 6125039689778361270292) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 12013756563) (lf 1144039658134208536) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 8486457146985404858440) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305051) (lf 7969876227838769135638) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 103914386186381) (lf 9150593952646429409308) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033730115) (lf 1035947767908483158) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520133) (lf 828759099599880230) (lf 59930162520133) (lf 59930162520133)) (lf 3318163)) (node (node (lf 10699552938607316860963) (lf 7822239236948668891180) (lf 10699552938607316860963) (lf 10699552938607316860963)) (node (lf 5436465223) (lf 7305577262904345001996) (lf 5436465223) (lf 5436465223)) (lf 1712305) (lf 1008892084880637959)))) (node (node (node (node (lf 548871) (lf 1026915279751708683) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 119858310889516) (lf 94569074278532) (lf 94569074278532)) (node (lf 53331750412361) (lf 6051252709085342334988) (lf 53331750412361) (lf 53331750412361)) (lf 2023543)) (node (node (lf 253969) (lf 100061329932312) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 8486529194683838267446) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 7231871355800711905300) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 14227783764) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195679) (lf 828759099197227040) (lf 123710025195679) (lf 123710025195679)) (lf 3350935)) (node (node (lf 6375596059) (lf 1026920777309929512) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 9371981942711529554020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 936849889374634032) (lf 15503777959) (lf 15503777959)) (lf 3539315))) (node (node (node (lf 1597587) (lf 14630871130) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 8412697176895033917484) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107619411) (lf 8191093036038052151308) (lf 6107619411) (lf 6107619411)) (lf 16577781943)) (node (node (lf 1187857) (lf 704536) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 136352327729216) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007636) (lf 8191246162823429537812) (lf 136354476007636) (lf 136354476007636)) (lf 3277083)) (node (node (lf 1261056276323049492) (lf 8412616103305648078876) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 140200551833759) (lf 136354072559706) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332689952801) (lf 828753601907441700) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 53328528777241) (lf 15435874344) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852101) (lf 134702523777060) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040878251) (lf 972886383511928902) (lf 16040878251) (lf 16040878251)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 1008926169741606923) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 9371810780636921724982) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544200349672429731908) (lf 7010438369321756573716) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1720444884563640414)) (node (node (lf 14027202705) (lf 125351037157400) (lf 14027202705) (lf 14027202705)) (node (lf 1396180759832092694) (lf 9371981922920320254016) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 120410684874907) (lf 7674638250666331865110) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 15944730714125) (lf 9371900838335818137628) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8412697198885266473044) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013431976714764448) (lf 7969849213937586257956) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359063)) (node (node (lf 123708011454609) (lf 1117012562409111592) (lf 123708011454609) (lf 123708011454609)) (node (lf 14564335817) (lf 1103503968455868496) (lf 14564335817) (lf 14564335817)) (lf 1958063) (lf 125351036649479))) (node (node (node (lf 614411) (lf 1035913683047514136) (lf 614411) (lf 614411)) (node (lf 846773498580074636) (lf 8412670160794827784246) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 7305631310497920057364) (lf 52232641372183) (lf 52232641372183)) (lf 3318163)) (node (node (lf 46730922074131) (lf 900805692213231644) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 1008916274136924232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 6125039693076896153626) (lf 15101304989) (lf 15101304989)) (lf 3375413)) (node (node (lf 103914654638221) (lf 9371981903129110954012) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624729795) (lf 1117015860944044118) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750594596) (lf 909828290939273254) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3440993)) (node (node (lf 15235063971) (lf 7379562415175108132908) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 8191020978444014092300) (lf 6375989323) (lf 6375989323)) (lf 811091) (lf 94560953106443)))) (node (node (node (node (lf 286739) (lf 954868679756480523) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 136350985551916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502259728) (lf 7010483400919983849484) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8121147447)) (node (node (lf 647199) (lf 105558888153112) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865689) (lf 7969786154746709934100) (lf 66526426865689) (lf 66526426865689)) (lf 3277077)) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 126458065109076) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 7969786161343779700768) (lf 140202699612319) (lf 140202699612319)) (lf 3506497)) (node (node (lf 10805829787) (lf 981890277923356712) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1103472078591655956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 7969930285327948841008) (lf 1892581) (lf 1892581)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 8486511174787770613804) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916739) (lf 828755799320117260) (lf 14295916739) (lf 14295916739)) (lf 206716307161176)) (node (node (lf 3288604689) (lf 15435874328) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 981890277923536960) (lf 12953460881) (lf 12953460881)) (node (lf 52233044189211) (lf 828747003898052630) (lf 52233044189211) (lf 52233044189211)) (lf 3490077)) (node (node (lf 85232590831888008332066826) (lf 10469687324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287591070) (lf 136354475212896) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944727638820388896) (lf 7305703376888051138596) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3244363)) (node (node (lf 53330676293657) (lf 1008922871206674472) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512069) (lf 1103500666968145956) (lf 13490512069) (lf 13490512069)) (node (lf 15973761194) (lf 7305793463174249873470) (lf 15973761194) (lf 15973761194)) (lf 3408255))) (node (node (node (lf 188423) (lf 1117015860944044043) (lf 188423) (lf 188423)) (node (lf 59926672416805) (lf 8412616117599299239990) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544200349672429617172) (lf 6125012668180596998164) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 140204310388959)) (node (node (lf 1812127763) (lf 1008926169741606936) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 123158724870216) (lf 105015777091751) (lf 105015777091751)) (node (lf 990912328639266970) (lf 891813891356016662) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457321)) (node (node (lf 10478164982626875818004) (lf 1116978477548617756) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288670369) (lf 9371954912317672259668) (lf 106115288670369) (lf 106115288670369)) (node (lf 1859683) (lf 8191237164420267802660) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 8265006124671624773776) (lf 1144037459110920232) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1486230763019452426) (lf 5903624713299868942348) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 17114718439) (lf 85764591550475))) (node (node (node (lf 1663115) (lf 327704) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1008906378532274230) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 6125057704176870785044) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 5704491029) (lf 1008892084880736284) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 1144024264971305032) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 7305631313796454940698) (lf 53332690034775) (lf 53332690034775)) (lf 3506485)) (node (node (lf 8117288054694580748428) (lf 11543085096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15235375299) (lf 1144039658134208598) (lf 15235375299) (lf 15235375299)) (node (lf 15369543845) (lf 1071957877524906022) (lf 15369543845) (lf 15369543845)) (lf 3391845)) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 7010438364923710062604) (lf 7449862223) (lf 7449862223)) (lf 2007251) (lf 5771689995)))) (node (node (node (node (lf 1138821) (lf 1144019866924613643) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 9150539918246993887276) (lf 56628003282983) (lf 56628003282983)) (node (lf 15101206729) (lf 7969714092754625363980) (lf 15101206729) (lf 15101206729)) (lf 7986798679)) (node (node (lf 1433745) (lf 13422362648) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 8412616123096857378880) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426767385) (lf 936849887495585812) (lf 66526426767385) (lf 66526426767385)) (lf 3277079)) (node (node (lf 12215107735) (lf 8412580074508629049372) (lf 12215107735) (lf 12215107735)) (node (lf 8523358271) (lf 15033172054) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 936849888300892192) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 10671579287) (lf 954873077803057192) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278210) (lf 1103469879702585366) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892553) (lf 936853188446388286) (lf 1892553) (lf 1892553)) (lf 3539321))) (node (node (node (lf 4630683653) (lf 981901273039798283) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 9150611975841031946284) (lf 1400875) (lf 1400875)) (node (lf 981901281160872082) (lf 7969786150348663422988) (lf 981901281160872082) (lf 981901281160872082)) (lf 893021)) (node (node (lf 10805715085) (lf 981901273039798296) (lf 10805715085) (lf 10805715085)) (node (lf 100067571941522) (lf 8265123235300205346880) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765570287955624935450) (lf 7010501420816051503126) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277089)) (node (node (lf 711654513434574986) (lf 126454307012636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356162593) (lf 136354877866086) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179345) (lf 891813892295540772) (lf 123710025179345) (lf 123710025179345)) (lf 3244369)) (node (node (lf 87046201075363972919820304) (lf 119852807929896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14564270279) (lf 1103500667773452336) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 7969885257028256448574) (lf 7315693613) (lf 7315693613)) (lf 85763786211339))) (node (node (node (lf 13422952580) (lf 774704900767711256) (lf 13422952580) (lf 13422952580)) (node (lf 97318390292621) (lf 12214517814) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 7305604288900155785236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204243271902)) (node (node (lf 14161191059) (lf 1035951066443415576) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 139651399532616) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869853) (lf 7231979443291280621590) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 88521223397525) (lf 9150566931048665137180) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194036617376) (lf 9371981933915436531796) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 7969930278730879074340) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 2617548835) (lf 1144050653250650152) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 6493920523659648335884) (lf 14698504387) (lf 14698504387)) (lf 140203773452463) (lf 10470121500))) (node (node (node (lf 9887652990688889487364) (lf 900814488306286616) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 1144014369366655030) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 7231862348601457147924) (lf 48934106603545) (lf 48934106603545)) (lf 3260685)) (node (node (lf 85771907383428) (lf 7379472334386467536924) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513974) (lf 9150566955237920948296) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701911) (lf 828753601236353050) (lf 69825498701911) (lf 69825498701911)) (lf 3522871)) (node (node (lf 8117414157133615890572) (lf 1035922479140667432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953868501719538221060) (lf 9150612001129799385178) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 7969876236634862157862) (lf 61029808136231) (lf 61029808136231)) (lf 3260783)) (node (node (lf 3020234789) (lf 900814489246040108) (lf 3020234789) (lf 3020234789)) (node (lf 16040730831) (lf 6272586616372495335436) (lf 16040730831) (lf 16040730831)) (lf 2023603) (lf 139646432772107))))) (node (node (node (node (node (lf 155653) (lf 981879282806915079) (lf 155653) (lf 155653)) (node (lf 6778298373) (lf 9150485875051465343020) (lf 6778298373) (lf 6778298373)) (node (lf 16040714439) (lf 7453178237092054122508) (lf 16040714439) (lf 16040714439)) (lf 2040053)) (node (node (lf 702640716170477700) (lf 1116987273641295896) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702695) (lf 8412724203990356328502) (lf 11879702695) (lf 11879702695)) (node (lf 48934106505241) (lf 8191093040436098662420) (lf 48934106505241) (lf 48934106505241)) (lf 3244303)) (node (node (lf 116558702747780) (lf 8412490002516081475612) (lf 116558702747780) (lf 116558702747780)) (node (lf 21072691226) (lf 9371954905720602493000) (lf 21072691226) (lf 21072691226)) (node (lf 105785658223678075989245982) (lf 7969732118148251156512) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506491)) (node (node (lf 6375612447) (lf 954863182198259752) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404162) (lf 9371972933313251541088) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911047) (lf 7969786166841337839658) (lf 16040911047) (lf 16040911047)) (lf 3359091))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 1116987273641639980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1695903) (lf 1117002666804314136) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681310224) (lf 123158187999296) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 136904298930377) (lf 7969849205141493235732) (lf 136904298930377) (lf 136904298930377)) (lf 3162395)) (node (node (lf 48930482233365) (lf 900805693153017884) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117039) (lf 123159932829786) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051105) (lf 8191264183819008819232) (lf 53332690051105) (lf 53332690051105)) (lf 3211591)) (node (node (lf 14966841503) (lf 14630469672) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 1103496268653133856) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040009) (lf 999906881764573252) (lf 2040009) (lf 2040009)) (lf 3416479))) (node (node (node (lf 1613957) (lf 125351037157387) (lf 1613957) (lf 1613957)) (node (lf 11745452195) (lf 864791189785149494) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 7674737324360576057356) (lf 46734814781461) (lf 46734814781461)) (lf 16376365244)) (node (node (lf 1712273) (lf 1144030862041055256) (lf 1712273) (lf 1712273)) (node (lf 1499191) (lf 9150593972437638709312) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 7010555464011580047382) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 1026937269984608340) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890896033) (lf 7231979450987862016036) (lf 123709890896033) (lf 123709890896033)) (lf 3424597)) (node (node (lf 106113677893777) (lf 1008926169741606952) (lf 106113677893777) (lf 106113677893777)) (node (lf 14564270277) (lf 134705074077790) (lf 14564270277) (lf 14564270277)) (lf 1958119) (lf 116553869885451))) (node (node (node (lf 106507) (lf 981870486713761816) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 136351656640566) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775720983) (lf 828750302298767380) (lf 52232775720983) (lf 52232775720983)) (lf 3187075)) (node (node (lf 14161240211) (lf 1144040757645852696) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 9150539933640156676168) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832853205) (lf 7969885235038023893014) (lf 14832853205) (lf 14832853205)) (lf 3244337)) (node (node (lf 121506572230797) (lf 9371954881531346681884) (lf 121506572230797) (lf 121506572230797)) (node (lf 5033746499) (lf 1117012562409111638) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 855785095410728998) (lf 55531981545509) (lf 55531981545509)) (lf 3342687)) (node (node (lf 11208532131) (lf 819749695953223724) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 7453151215494289850380) (lf 6376005711) (lf 6376005711)) (lf 15973613744) (lf 1008892084880637963)))) (node (node (node (node (lf 155659) (lf 1116987273641295883) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 123156845821996) (lf 125355869642914) (lf 125355869642914)) (node (lf 12396644407632502259728) (lf 6125039685380314759180) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 8523817079)) (node (node (lf 385041) (lf 1026920777309929496) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 9150611981338590085174) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332377) (lf 7674593213570546450452) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 84023517438318590189256710) (lf 819740899860201500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 119860995244116) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862863) (lf 7231916398394055458848) (lf 140202833862863) (lf 140202833862863)) (lf 3375425)) (node (node (lf 4228112407) (lf 1035927976698888232) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276495052932) (lf 1103463281961631756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526599) (lf 972878686393663536) (lf 131407143526599) (lf 131407143526599)) (lf 3252619))) (node (node (node (lf 1597603) (lf 15033171979) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 8486484153190006341676) (lf 126456052375714) (lf 126456052375714)) (node (lf 6107586627) (lf 8781388846397831544844) (lf 6107586627) (lf 6107586627)) (lf 2039929)) (node (node (lf 2214731789) (lf 14630469656) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 139650862661696) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354006204616) (lf 7969930269934786052116) (lf 136354006204616) (lf 136354006204616)) (lf 3326235)) (node (node (lf 1269787) (lf 8486403079600620503068) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 139652607492186) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332287299617) (lf 828755800930730020) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 35736342732817) (lf 16643981352) (lf 35736342732817) (lf 35736342732817)) (node (lf 114912455614661) (lf 1103489671851704356) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040681643) (lf 972891881070067792) (lf 16040681643) (lf 16040681643)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 1117012562409111563) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429731860) (lf 7969669061156398088212) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1720444884563640382)) (node (node (lf 1204243) (lf 126450683002904) (lf 1204243) (lf 1204243)) (node (lf 1396180759362191382) (lf 116561655005256) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253867210) (lf 7969786155846221561878) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326247)) (node (node (lf 18143888187405) (lf 981870486714236956) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 9150566961834990714964) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 7305793448880598712356) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408215)) (node (node (lf 864779649745649808) (lf 1026943867054456872) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1712329) (lf 1103503968992739416) (lf 1712329) (lf 1712329)) (lf 17114718439) (lf 125351036649483))) (node (node (node (lf 1155211) (lf 1116978477548142616) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9150539923744552026166) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 7674566191972782178324) (lf 65426780905495) (lf 65426780905495)) (lf 3449251)) (node (node (lf 1946361877) (lf 10469310492) (lf 1946361877) (lf 1946361877)) (node (lf 9076626847213796245654) (lf 1026930672914841672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 828750302701420570) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 121506840682637) (lf 9372062967922403770396) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161600707) (lf 1144037459110920278) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 936849888703545382) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490145)) (node (node (lf 11476983971) (lf 105564659515436) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 8781316788803793485836) (lf 7449731147) (lf 7449731147)) (lf 203417570787410) (lf 105557411561483)))) (node (node (node (node (lf 548883) (lf 105558888153099) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 139649520484396) (lf 125355869642884) (lf 125355869642884)) (node (lf 1513262256791027728) (lf 7231844329804901122060) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 8523800679)) (node (node (lf 81605370723245044590002182) (lf 981890277923356696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 900825484362317888) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 855785094202769428) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 100066162565266) (lf 7379562406379015110684) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362592311) (lf 136353669906516) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621479630) (lf 855785095008075808) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3522881)) (node (node (lf 10805829783) (lf 1008911876090232872) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 134702523645972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999717) (lf 8191327243009885143088) (lf 16711999717) (lf 16711999717)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 17046683655) (lf 2483134469) (lf 2483134469)) (node (lf 162730472685604) (lf 9150593961442522431532) (lf 162730472685604) (lf 162730472685604)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (lf 25233924184)) (node (node (lf 5436088337) (lf 16643981336) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 1008911876090413120) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909840411) (lf 6051252714582900473878) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 87421711769747) (lf 119857237147676) (lf 87421711769747) (lf 87421711769747)) (node (lf 9371810785588483047582) (lf 139653010145376) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212121) (lf 7969786163542802956324) (lf 123710025212121) (lf 123710025212121)) (lf 3342667)) (node (node (lf 53330676293649) (lf 1026937269984591912) (lf 53330676293649) (lf 53330676293649)) (node (lf 119311039013063) (lf 134702523793446) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973564586) (lf 7674728344649111994430) (lf 15973564586) (lf 15973564586)) (lf 3441023))) (node (node (node (lf 319495) (lf 1144037459110920203) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 8486403093894271664182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237781) (lf 828747003763834900) (lf 121510599237781) (lf 121510599237781)) (lf 140204310388927)) (node (node (lf 10134659219) (lf 1026940568519524376) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 125357748158536) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810525) (lf 936849887629803542) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 10478164982626875817996) (lf 8265123215508996046876) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869299194305118384) (lf 8486529211176512684116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6913040483) (lf 7674737337554715590692) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 1008911880453079184) (lf 1035953265466703912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12175256455500754599946) (lf 6051198665889813790732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16040911055) (lf 774704900767711243))) (node (node (node (lf 1155085) (lf 116553870016536) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 1026920777310191670) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 6493992585651732906004) (lf 53332287348821) (lf 53332287348821)) (lf 3178765)) (node (node (lf 83418980732527781374738436) (lf 1026906483658653724) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12886417590) (lf 8265123239698251857992) (lf 12886417590) (lf 12886417590)) (node (lf 53332690034767) (lf 7674566195271317061658) (lf 53332690034767) (lf 53332690034767)) (lf 3522869)) (node (node (lf 8117414157133615939732) (lf 94563771711528) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8338874188302428700867) (lf 1144040757645852758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 7305766428382346068006) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424613)) (node (node (lf 15235113123) (lf 9371810775139363586092) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 7969669056758351577100) (lf 14027448523) (lf 14027448523)) (lf 2007219) (lf 123151745089547)))) (node (node (node (node (lf 1204357) (lf 13422362631) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 9371900847131911159852) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085524113) (lf 6125057699778824273932) (lf 123709085524113) (lf 123709085524113)) (lf 7986798647)) (node (node (lf 1695889) (lf 954873077803057176) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 9150485886046581620800) (lf 35737416605713) (lf 35737416605713)) (node (lf 103971162662587912732344344) (lf 972878684514615316) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293463)) (node (node (lf 100066162565266) (lf 8486367050803601473564) (lf 100066162565266) (lf 100066162565266)) (node (lf 69823350956087) (lf 15301640278) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 972878685319921696) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227973)) (node (node (lf 12819095707) (lf 1008916274136809512) (lf 12819095707) (lf 12819095707)) (node (lf 126457260597442) (lf 1103472078725873686) (lf 126457260597442) (lf 126457260597442)) (node (lf 16711999689) (lf 972881985465417790) (lf 16711999689) (lf 16711999689)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 1117009263874179083) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 9371972904725949218860) (lf 3154485291) (lf 3154485291)) (node (lf 1744981) (lf 855785093665898508) (lf 1744981) (lf 1744981)) (lf 25502253148)) (node (node (lf 11879456909) (lf 1008922871206674456) (lf 11879456909) (lf 11879456909)) (node (lf 2523172) (lf 8412697187890150195264) (lf 2523172) (lf 2523172)) (node (lf 12765561280206010400794) (lf 7969732112650693017622) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326241)) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 139653412798566) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179297) (lf 936849888569327652) (lf 123710025179297) (lf 123710025179297)) (lf 3260753)) (node (node (lf 87046201075363972919787536) (lf 123151745466408) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646791) (lf 134703329247300) (lf 1646791) (lf 1646791)) (node (lf 1957999) (lf 7969930293024530235454) (lf 1957999) (lf 1957999)) (lf 2684551179))) (node (node (node (lf 13422952580) (lf 819740897712504856) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059301) (lf 119858981978166) (lf 103915460059301) (lf 103915460059301)) (node (lf 9002984002601856041108) (lf 7674539170375017906196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204243271870)) (node (node (lf 10403111059) (lf 1117015860944044056) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 954873077937373256) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 7305766419586253045782) (lf 6510321749) (lf 6510321749)) (lf 3309867)) (node (node (lf 88521223397517) (lf 9371927859933582409756) (lf 88521223397517) (lf 88521223397517)) (node (lf 869298094524989600) (lf 9372062998708729348180) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1859779) (lf 8191291207615796346916) (lf 1859779) (lf 1859779)) (lf 3211615)) (node (node (lf 2885984291) (lf 7084369473998944649260) (lf 2885984291) (lf 2885984291)) (node (lf 981897982089117834) (lf 828743704692031500) (lf 981897982089117834) (lf 981897982089117834)) (lf 1958097) (lf 954848888546885643))) (node (node (node (lf 9887652997286160605194) (lf 11543085080) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4228243495) (lf 8265123229802647207990) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348809) (lf 7305649324896429572116) (lf 53332287348809) (lf 53332287348809)) (lf 3293453)) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 9371927884122838220872) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 7453250302382673575962) (lf 69825364451415) (lf 69825364451415)) (lf 3359035)) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 9371972930014716657754) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911075) (lf 7969885243834116915238) (lf 16040911075) (lf 16040911075)) (lf 3285391)) (node (node (lf 55528357437477) (lf 8043681230626878980140) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893198023) (lf 828747003226963980) (lf 13893198023) (lf 13893198023)) (lf 1859795) (lf 864785690750451723))))) (node (node (node (node (node (lf 548869) (lf 981879282806915083) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 116559775957036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040845519) (lf 7674539165976971395084) (lf 16040845519) (lf 16040845519)) (lf 2007269)) (node (node (lf 774698310208405636) (lf 1144008871808172056) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819243183) (lf 8486511180285328752694) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882073) (lf 828753600833699860) (lf 66526426882073) (lf 66526426882073)) (lf 3260687)) (node (node (lf 1237015) (lf 7084369465202851627036) (lf 1237015) (lf 1237015)) (node (lf 172627486654490) (lf 9150611991234194735176) (lf 172627486654490) (lf 172627486654490)) (node (lf 123710025195727) (lf 8191093047033168429088) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)) (node (node (lf 2080595991) (lf 981884780365135912) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 9150621011627589025888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911015) (lf 972878685991010346) (lf 16040911015) (lf 16040911015)) (lf 3391859))) (node (node (node (lf 1597579) (lf 704523) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1144008871808516140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 7453223273088327909388) (lf 5839167571) (lf 5839167571)) (lf 17114783975)) (node (node (lf 1695919) (lf 1144024264971190296) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (node (lf 1117015867454554312) (lf 7969876226739257507860) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195163)) (node (node (lf 10330573015638421454868) (lf 8043681221830785957916) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 140200686117023) (lf 125358956118106) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 7969930276531855818784) (lf 53332690018385) (lf 53332690018385)) (lf 3227975)) (node (node (lf 1318945) (lf 15033172008) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 1103500666699710496) (lf 48933166964805) (lf 48933166964805)) (node (lf 136354878750920) (lf 1071964475802632260) (lf 136354878750920) (lf 136354878750920)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 136347495612427) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 8412580088802280210486) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 7969930265536739541004) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 11879587985) (lf 119852807929880) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8486529200181396406336) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 7231916392896497319958) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 18143888236565) (lf 8486457122796149047324) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 1117009263874195540) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709622460577) (lf 7305766427282834440228) (lf 123709622460577) (lf 123709622460577)) (lf 3490133)) (node (node (lf 123705863938193) (lf 1026940568519524392) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564270277) (lf 1103500669115629636) (lf 14564270277) (lf 14564270277)) (lf 2089199) (lf 119852807421963))) (node (node (node (lf 221195) (lf 1008892084880637976) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 139650191573046) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48934106488855) (lf 7010483405318030360596) (lf 48934106488855) (lf 48934106488855)) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 774704900767809564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9371900862525073948744) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 8191327228716233981974) (lf 14832853149) (lf 14832853149)) (lf 3260721)) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 1144034160575987798) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 882806693175001126) (lf 59930162274341) (lf 59930162274341)) (lf 3375457)) (node (node (lf 11476967587) (lf 8412535047308448284716) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 7674512144379207122956) (lf 7449747535) (lf 7449747535)) (lf 974947) (lf 1116978477548142603)))) (node (node (node (node (lf 286731) (lf 1144008871808172043) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 125355869110316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1513254010252492816) (lf 6493974566855176880140) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121147495)) (node (node (lf 647185) (lf 900825483422728216) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 9371972910223507357750) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 7969741118750436147220) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 84023517546404981246148614) (lf 8043600157037493141532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 123159530176596) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 7305703374689027883040) (lf 140202833862815) (lf 140202833862815)) (lf 3408193)) (node (node (lf 6375596055) (lf 1116992771199516712) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 1103472078054785036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 135805726941383) (lf 999900284157935664) (lf 135805726941383) (lf 135805726941383)) (lf 3375481))) (node (node (node (lf 873787397950750852) (lf 15301959780) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 9150566939844758159404) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107586579) (lf 828753600296828940) (lf 6107586579) (lf 6107586579)) (lf 206716307161176)) (node (node (lf 3288473613) (lf 15033171992) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 954868679890862144) (lf 12953460909) (lf 12953460909)) (node (lf 136354476007624) (lf 8191327227616722354196) (lf 136354476007624) (lf 136354476007624)) (lf 3375389)) (node (node (lf 6107144219) (lf 9150485866255372320796) (lf 6107144219) (lf 6107144219)) (node (lf 1144019871287656622) (lf 125359358771296) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517712) (lf 7969759141945038684196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162443)) (node (node (lf 53328528777233) (lf 17046683688) (lf 53328528777233) (lf 53328528777233)) (node (lf 119310502125765) (lf 1103490771363348516) (lf 119310502125765) (lf 119310502125765)) (node (lf 15235375275) (lf 999913478834339920) (lf 15235375275) (lf 15235375275)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1144034160575987723) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 900819986804178998) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544182333624451366932) (lf 8191029990041315360788) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1720444884563509310)) (node (node (lf 1543675923) (lf 136347495612440) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091763) (lf 13422477384) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867162) (lf 855785094336987158) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375401)) (node (node (lf 51129505521685) (lf 1008892084881113116) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557171361) (lf 8412724220483030745172) (lf 106115557171361) (lf 106115557171361)) (node (lf 1013431976446263456) (lf 7674728330355460833316) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178841)) (node (node (lf 1008894837821505680) (lf 1035951066443415592) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777865) (lf 5534689831825006821388) (lf 1777865) (lf 1777865)) (lf 17114718415) (lf 136347495104523))) (node (node (node (lf 1269899) (lf 1144000075715018776) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 9371900852629469298742) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 7969714097152671875092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3514795)) (node (node (lf 46731190542357) (lf 954848888546983964) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1035937872303800392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008927827197329564) (lf 7010483408616565243930) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3424565)) (node (node (lf 121506572181645) (lf 819749693805658152) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235342531) (lf 1035953265466703958) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 972878685722574886) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3514795)) (node (node (lf 12013854883) (lf 8043645201829859950636) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 6493929530858903093260) (lf 6375989319) (lf 6375989319)) (lf 2023669) (lf 109955994943499)))) (node (node (node (node (lf 548899) (lf 981890277923356683) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8043735273822407524396) (lf 1368103) (lf 1368103)) (node (lf 14027448521) (lf 7305631306099873546252) (lf 14027448521) (lf 14027448521)) (lf 8523800663)) (node (node (lf 1187979) (lf 1026926274868150296) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8043681241621995257920) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 882806691967041556) (lf 53332287234073) (lf 53332287234073)) (lf 3211543)) (node (node (lf 10604437650) (lf 105563585773596) (lf 10604437650) (lf 10604437650)) (node (lf 4362592303) (lf 139652204838996) (lf 4362592303) (lf 4362592303)) (node (lf 1008928926708908190) (lf 882806692772347936) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3547567)) (node (node (lf 12819112095) (lf 1026926274868150312) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1103489670777962516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023753) (lf 882809992917844030) (lf 15504023753) (lf 15504023753)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 17046683659) (lf 4630618117) (lf 4630618117)) (node (lf 162730942472230) (lf 9371954890327439704108) (lf 162730942472230) (lf 162730942472230)) (node (lf 14698569923) (lf 7969759128750899150860) (lf 14698569923) (lf 14698569923)) (lf 16711884985)) (node (node (lf 5436219409) (lf 17046683672) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1026926274868330560) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625001034) (lf 6125039690877872898070) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211553)) (node (node (lf 120407194837147) (lf 123155772080156) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019320927797406) (lf 136354743648356) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 123710025212113) (lf 855785095276511268) (lf 123710025212113) (lf 123710025212113)) (lf 3178833)) (node (node (lf 87045020344130017658339344) (lf 1117009263874179112) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14027399367) (lf 134702523826218) (lf 14027399367) (lf 14027399367)) (node (lf 15168258218) (lf 7969876249829001691198) (lf 15168258218) (lf 15168258218)) (lf 3539327))) (node (node (node (lf 581639) (lf 1117018059967332363) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 9150485880549023481910) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 7010456383720266088468) (lf 119311307415701) (lf 119311307415701)) (lf 140204310257855)) (node (node (lf 10403094675) (lf 1144034160575987736) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 126457259802696) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 972878684648833046) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 10478164980977407000588) (lf 8412697168098940895260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118368) (lf 9150611997831264501844) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876195) (lf 7969885242734605287460) (lf 1876195) (lf 1876195)) (lf 3440987)) (node (node (lf 1008911880453062800) (lf 1117018059967332392) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893198019) (lf 6124985642184786214924) (lf 13893198019) (lf 13893198019)) (lf 17114718415) (lf 864776894657298443))) (node (node (node (lf 80999653353768227677749252) (lf 119852807553048) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 1035927976699150390) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 828752501322055700) (lf 48934106603593) (lf 48934106603593)) (lf 3195149)) (node (node (lf 117108525670547) (lf 1035913683047612444) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 8412697192288196706376) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701915) (lf 7969714100451206758426) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 981879282806915112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 8412724223781565628506) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7674701309857208188966) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 14027448519) (lf 6051225687487578062860) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 125351036780555)))) (node (node (node (node (lf 1335429) (lf 109960491614280) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 981879282807259180) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027399313) (lf 6272631652368769122316) (lf 14027399313) (lf 14027399313)) (lf 7986667575)) (node (node (lf 1302667) (lf 109956934729752) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 116561118134336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622493385) (lf 7231979442191768993812) (lf 123709622493385) (lf 123709622493385)) (lf 3326231)) (node (node (lf 18143619768341) (lf 9150449837458353291292) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341879) (lf 15435874390) (lf 8523341879) (lf 8523341879)) (node (lf 1144036915530023070) (lf 1071957877122252832) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260741)) (node (node (lf 14966579355) (lf 1026930672914726952) (lf 14966579355) (lf 14966579355)) (node (lf 126457663258823) (lf 134702523662358) (lf 126457663258823) (lf 126457663258823)) (node (lf 2040037) (lf 891820490707484740) (lf 2040037) (lf 2040037)) (lf 3219847))) (node (node (node (lf 1155205) (lf 1144030862041055243) (lf 1155205) (lf 1155205)) (node (lf 10994466657705893576714) (lf 9371981911925203976236) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933972369429) (lf 936849886958714892) (lf 48933972369429) (lf 48933972369429)) (lf 2007261)) (node (node (lf 14026940557) (lf 1026937269984591896) (lf 14026940557) (lf 14026940557)) (node (lf 2523156) (lf 8486484164185122619456) (lf 2523156) (lf 2523156)) (node (lf 12765570287405265141786) (lf 8191093041535610290198) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3359011)) (node (node (lf 981871590655615114) (lf 139648446742556) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 175926223028256) (lf 139654620758136) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 972878685588357156) (lf 123710025113761) (lf 123710025113761)) (lf 3293521)) (node (node (lf 106113677910173) (lf 125351037157416) (lf 106113677910173) (lf 106113677910173)) (node (lf 119311039013061) (lf 134703463465030) (lf 119311039013061) (lf 119311039013061)) (node (lf 1648378493358686254) (lf 8191327250706466537534) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 94560952975371))) (node (node (node (lf 1638532) (lf 900805692213133336) (lf 1638532) (lf 1638532)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 7969687075554907602964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204243140798)) (node (node (lf 12013723795) (lf 1144037459110920216) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8265096218100487585864) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 7674701301061115166742) (lf 6510321693) (lf 6510321693)) (lf 3457325)) (node (node (lf 121506840682651) (lf 8412724189696705167388) (lf 121506840682651) (lf 121506840682651)) (node (lf 1597507) (lf 1008926169741606998) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 8191327236412815376420) (lf 1859747) (lf 1859747)) (lf 3244383)) (node (node (lf 2886000675) (lf 7379517379178834346028) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7010429357724455305228) (lf 1695823) (lf 1695823)) (lf 1958065) (lf 85767678558219))) (node (node (node (lf 95118293082253) (lf 954857684640038936) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468967) (lf 8412697182392592056374) (lf 7449468967) (lf 7449468967)) (node (lf 66526963769431) (lf 7453223277486374420500) (lf 66526963769431) (lf 66526963769431)) (lf 3326221)) (node (node (lf 116558702747794) (lf 7822194192156302082076) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644571321) (lf 8412724213885960978504) (lf 16644571321) (lf 16644571321)) (node (lf 105784551419033653416149022) (lf 999900282681540634) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803)) (node (node (lf 2214846491) (lf 1144008871808172072) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 9150621008329054142554) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007367) (lf 7969930279830390702118) (lf 15504007367) (lf 15504007367)) (lf 3309935)) (node (node (lf 6778331173) (lf 8265042159511796252716) (lf 6778331173) (lf 6778331173)) (node (lf 14966972619) (lf 7010456379322219577356) (lf 14966972619) (lf 14966972619)) (lf 1859763) (lf 11543863340))))) (node (node (node (node (node (lf 155655) (lf 1008900880973791243) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 11543429164) (lf 125905692565637) (lf 125905692565637)) (node (lf 1712209) (lf 7969687071156861091852) (lf 1712209) (lf 1712209)) (lf 2007253)) (node (node (lf 774704907278172292) (lf 900819985864507416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 9150593966940080570422) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 7010510426915794632724) (lf 53332287332425) (lf 53332287332425)) (lf 3293455)) (node (node (lf 47832447000599) (lf 7379517370382741323804) (lf 47832447000599) (lf 47832447000599)) (node (lf 21072527386) (lf 9371981927318366765128) (lf 21072527386) (lf 21072527386)) (node (lf 140202833862875) (lf 828753601639006240) (lf 140202833862875) (lf 140202833862875)) (lf 3309887)) (node (node (lf 4228112411) (lf 1008906378532012072) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 9371981940512506298464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 891813893100847152) (lf 16577781959) (lf 16577781959)) (lf 3424627))) (node (node (node (lf 1335443) (lf 14630469643) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 8265123224305089069100) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107603027) (lf 7969732107153134878732) (lf 6107603027) (lf 6107603027)) (lf 17114783927)) (node (node (lf 927837191354318986) (lf 14227767320) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702701) (lf 126456722931776) (lf 11879702701) (lf 11879702701)) (node (lf 123159866671304) (lf 7969885233938512265236) (lf 123159866671304) (lf 123159866671304)) (lf 3244315)) (node (node (lf 1261056275853262868) (lf 8265042150715703230492) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551833775) (lf 126458467762266) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 8191327234213792120864) (lf 53332690018337) (lf 53332690018337)) (lf 3260743)) (node (node (lf 35736342732825) (lf 15301640232) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852103) (lf 1103503965234642976) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040878283) (lf 936857586492899398) (lf 16040878283) (lf 16040878283)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 139646433148939) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8486367065097252634678) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 6051207677487115059220) (lf 51132995510293) (lf 51132995510293)) (lf 69826438225983)) (node (node (lf 14027071633) (lf 123151745466392) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759832092710) (lf 9371972915721065496640) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 122610245001371) (lf 7305703369191469744150) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 1144030862041071700) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714764496) (lf 7674701308757696561188) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539285)) (node (node (lf 123708011454621) (lf 1035947767908483112) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646789) (lf 1103500669920936016) (lf 1646789) (lf 1646789)) (lf 1958095) (lf 123151744958475))) (node (node (node (lf 352267) (lf 1026906483658555416) (lf 352267) (lf 352267)) (node (lf 846771849111306380) (lf 8043735279319965663286) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232641470535) (lf 7231844334202947633172) (lf 52232641470535) (lf 52232641470535)) (lf 3227907)) (node (node (lf 1220629) (lf 864776894657396764) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 981894675970048072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 6051252716781923729434) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 103914654638229) (lf 9371972895929856196636) (lf 103914654638229) (lf 103914654638229)) (node (lf 13624713411) (lf 1026943867054456918) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 891813892429758502) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3408225)) (node (node (lf 12013838499) (lf 9371765739143089799212) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 7969660049559096819724) (lf 5302214727) (lf 5302214727)) (lf 974931) (lf 1144000075715018763)))) (node (node (node (node (lf 548875) (lf 12885426187) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 126455380754476) (lf 125355399856260) (lf 125355399856260)) (node (lf 1513262256791076880) (lf 828750301761896460) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8121147479)) (node (node (lf 385035) (lf 12885426200) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 9371981917422762115126) (lf 12819226791) (lf 12819226791)) (node (lf 48933972287513) (lf 7010555462912068419604) (lf 48933972287513) (lf 48933972287513)) (lf 3227925)) (node (node (lf 84023517546408279848181766) (lf 8264961085922410414108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565801250972) (lf 125358553464916) (lf 105565801250972) (lf 105565801250972)) (node (lf 140202699612367) (lf 7674638256163890004000) (lf 140202699612367) (lf 140202699612367)) (lf 3440961)) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 134702523580428) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 7969849220534656024624) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408249))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 8412724198492798189612) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14698586323) (lf 7010510422517748121612) (lf 14698586323) (lf 14698586323)) (lf 25233924214)) (node (node (lf 5435957261) (lf 15301640216) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 8265096213702441074752) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 6125012669280108625942) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 6107160603) (lf 116558702215196) (lf 6107160603) (lf 6107160603)) (node (lf 1144019871287656606) (lf 126458870415456) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517664) (lf 828759099465662500) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3195211)) (node (node (lf 53330676293661) (lf 116554004594728) (lf 53330676293661) (lf 53330676293661)) (node (lf 13490512069) (lf 1103496268921569316) (lf 13490512069) (lf 13490512069)) (node (lf 15973761226) (lf 999917876880851032) (lf 15973761226) (lf 15973761226)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1026943867054456839) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8043681236124437119030) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200348022960848916) (lf 6051225691885624573972) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1720444884026638398)) (node (node (lf 1812111379) (lf 139646433148952) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253801626) (lf 882806692101259286) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408169)) (node (node (lf 10477894764999764770828) (lf 1026906483659030556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115557105825) (lf 9150593983432754987092) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013430876934635680) (lf 7969876235535350530084) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227993)) (node (node (lf 1008911880453079196) (lf 1117015860944044072) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663051) (lf 5682263784414951669772) (lf 1663051) (lf 1663051)) (lf 17114718383) (lf 139646432641035))) (node (node (node (lf 1400971) (lf 94560953106456) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 981884780365398070) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 8191075026037589147668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3547567)) (node (node (lf 5704458261) (lf 981870486713860124) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 1117002666804428872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)) (lf 3473717)) (node (node (lf 6936696433977169445004) (lf 864785690750451752) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14161633475) (lf 1117018059967332438) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 999900283486847014) (lf 15369789605) (lf 15369789605)) (lf 3375461)) (node (node (lf 15235080355) (lf 8412580083304722071596) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 828744804203675660) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 116553870016523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 8412670155297269645356) (lf 56627600613411) (lf 56627600613411)) (node (lf 15101206735) (lf 7674566187574735667212) (lf 15101206735) (lf 15101206735)) (lf 8523800631)) (node (node (lf 1302673) (lf 1116998268757737496) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 8265042170506912530496) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769369) (lf 891813891221798932) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 12215050386) (lf 864776896133988380) (lf 12215050386) (lf 12215050386)) (node (lf 4362592287) (lf 14630469718) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621479582) (lf 891813892027105312) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3178821)) (node (node (lf 14966595743) (lf 13422362664) (lf 14966595743) (lf 14966595743)) (node (lf 113263121064130) (lf 1103500665894404116) (lf 113263121064130) (lf 113263121064130)) (node (lf 2040039) (lf 891817192172601406) (lf 2040039) (lf 2040039)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 116554004594699) (lf 2483200005) (lf 2483200005)) (node (lf 162730942472228) (lf 8486529189186280128556) (lf 162730942472228) (lf 162730942472228)) (node (lf 14698569875) (lf 828759097855049740) (lf 14698569875) (lf 14698569875)) (lf 1121531563521802424)) (node (node (lf 1187981) (lf 116554004594712) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 1035933474257289280) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625000986) (lf 828752501456273430) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3244321)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 139653278580836) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 882806693040783396) (lf 123710025212065) (lf 123710025212065)) (lf 3211601)) (node (node (lf 87046200935750735069642768) (lf 1144030862041055272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564270279) (lf 134702523875376) (lf 14564270279) (lf 14564270279)) (node (lf 130857051963562) (lf 7674737351848366751806) (lf 130857051963562) (lf 130857051963562)) (lf 85771235328007))) (node (node (node (lf 1179780) (lf 85764591550488) (lf 1179780) (lf 1179780)) (node (lf 103915728511147) (lf 116560447045686) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406084) (lf 7231817312605183361044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140203773386943)) (node (node (lf 12013707411) (lf 1026943867054456856) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869909) (lf 999900282413105174) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 10478164982626875768844) (lf 8486484144393913319452) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 869299194305052832) (lf 9371972926716181774420) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892579) (lf 8191246171619522560036) (lf 1892579) (lf 1892579)) (lf 3490139)) (node (node (lf 1335331) (lf 1144039658134208552) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 6272559594774731063308) (lf 14698537163) (lf 14698537163)) (lf 140203773452495) (lf 10469212171))) (node (node (node (lf 9887580933094851559428) (lf 125351036780568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243499) (lf 1116992771199778870) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 7010501419716539875348) (lf 66526426882133) (lf 66526426882133)) (lf 3244301)) (node (node (lf 117108525670533) (lf 1144000075715117084) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 8486484168583169130568) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001999) (lf 7969732114849716273178) (lf 53332690001999) (lf 53332690001999)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 1008900880973791272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 8486529214475047567450) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 7969849215037097885734) (lf 56631493189671) (lf 56631493189671)) (lf 3506533)) (node (node (lf 6778298403) (lf 7822320301741961707564) (lf 6778298403) (lf 6778298403)) (node (lf 14966989007) (lf 6125012663782550487052) (lf 14966989007) (lf 14966989007)) (lf 2023635) (lf 136347495235595)))) (node (node (node (node (lf 1597573) (lf 1117002668079775816) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1026915279752052780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206673) (lf 828752500785184780) (lf 15101206673) (lf 15101206673)) (lf 17114800375)) (node (node (lf 1433739) (lf 1008916274136809496) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 12885606464) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 7305766418486741418004) (lf 136904298930389) (lf 136904298930389)) (lf 3408153)) (node (node (lf 48929945346069) (lf 109961632350236) (lf 48929945346069) (lf 48929945346069)) (node (lf 96114251527134608588390430) (lf 16643981398) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 7969885240535582031904) (lf 1843297) (lf 1843297)) (lf 3342661)) (node (node (lf 12819095703) (lf 14227767336) (lf 12819095703) (lf 12819095703)) (node (lf 126457663250626) (lf 1103472079396962336) (lf 126457663250626) (lf 126457663250626)) (node (lf 1876169) (lf 936856486981271620) (lf 1876169) (lf 1876169)) (lf 3375485))) (node (node (node (lf 1220741) (lf 119856096297046) (lf 1220741) (lf 1220741)) (node (lf 11745468587) (lf 7379562420672666271798) (lf 11745468587) (lf 11745468587)) (node (lf 51132995625029) (lf 972878683977744396) (lf 51132995625029) (lf 51132995625029)) (lf 2007229)) (node (node (lf 1319057) (lf 1035944469373550616) (lf 1319057) (lf 1319057)) (node (lf 20669825044) (lf 8412724209487914467392) (lf 20669825044) (lf 20669825044)) (node (lf 122610379350227) (lf 828753600967917590) (lf 122610379350227) (lf 122610379350227)) (lf 3227941)) (node (node (lf 981870491076804746) (lf 954848888681562140) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 175926222913568) (lf 981901273039814740) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890961617) (lf 999900283352629284) (lf 123709890961617) (lf 123709890961617)) (lf 3342673)) (node (node (lf 123705863954589) (lf 126450683002920) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027399365) (lf 134704134553680) (lf 14027399365) (lf 14027399365)) (node (lf 13503584176538181550126) (lf 7969930299621600002122) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 105557411430411))) (node (node (node (lf 1638544) (lf 10469212184) (lf 1638544) (lf 1638544)) (node (lf 103915460010125) (lf 125356540198966) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834291348) (lf 6051252713483388846100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 140203706269886)) (node (node (lf 14161207443) (lf 1035953265466703896) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 8412670170690432434248) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 7969849206241004863510) (lf 6241820701) (lf 6241820701)) (lf 3178801)) (node (node (lf 103914386186389) (lf 8486511165991677591580) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1026940568519524438) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 828755801064947750) (lf 1876069) (lf 1876069)) (lf 3277151)) (node (node (lf 6644097059) (lf 100067101294636) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 7231790286609372577804) (lf 5436465227) (lf 5436465227)) (lf 16040730801) (lf 981870486713761803))) (node (node (node (lf 95118293049477) (lf 981879282806915096) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 8486484158687564480566) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348761) (lf 7674584206371291693076) (lf 53332287348761) (lf 53332287348761)) (lf 3162383)) (node (node (lf 116558232961156) (lf 774704903586414620) (lf 116558232961156) (lf 116558232961156)) (node (lf 4228210715) (lf 8486511190180933402696) (lf 4228210715) (lf 4228210715)) (node (lf 105785658228184424664121374) (lf 828752502127362080) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440955)) (node (node (lf 2214846487) (lf 900819985864507432) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 8486529217773582450784) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 8191327237512327004198) (lf 15504007335) (lf 15504007335)) (lf 3342703)) (node (node (lf 3020201989) (lf 8412616112101741101100) (lf 3020201989) (lf 3020201989)) (node (lf 16040714443) (lf 7231817308207136849932) (lf 16040714443) (lf 16040714443)) (lf 1728691) (lf 954857684640038923))))))
set_option maxRecDepth 524288 in
private def p26382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca27a0c193014d37ae0618dea9e7f078c1074f3d812e026c28e4edb803a3b6a79dc04100b51a161fb85e281271a140494f39808237b279bc0d302293cd60208e109d4302ac7504f338776016a798c0c91e5f0fdc05341138226006c6f64f2d8036045273ac03d1ce91a463bd86909e570ce40da4f298b0a08a2793c0671d613bce77981ba9e4b0d8c1e942238446024a735c2751cd53c8e0648f1c9e431cd42084f1f8e461cbe3ce872e9e3b01bc14080a69e370abc0534e8981263a240854f198506029a78ac18700ca3c5278bc4050a393c56068867f858a3ac2331c0930cc619fa789c0bd04d11a263448092813b025c04e80829bc714a46f14f118cfe024a109c21304413c3e31a82f68f0b1e8c3c285ea9e1b0ab41ab4f0b86720a8a743c5290821088e74382229cfb1a5c3534665802e024c73e86649e13034c783c1a102291c6e3c5871a9e0b07941324f0383260452395c7090e553c067668eff9ca20aea74fce9f01251a0634080929bc7024c2088de30cfd3bf605d82b29d07078c7414efb833e044a77cc4f117053bde18c833a9deb1ec437ec7a30df93bce34b86b68db31dec36c4ef18b22083a777c03f1bd93bb601f8e109dd70af437987150f323b32774c63505f93b9e39f87090cf93b961b283968db71b6c3b0867a9dc71e443874ee18086017276fc3cd00bd3b763c78ecc9db70a0c1134ed98c5e3b5e31d878f0f461e8276ac6ef0da31e043684ed3812e3a4a768c0d3022d3b3e0d081189c37386c2974ecd8c1618ba3a9c7a30ea539763088e5c9d97006c02b4ec98c2218ba3c8c7930f211a1e34380929d8f10642a747418f461d02385c7a30dfa0c0a37dc33b0e161bea762c61509f21932761c19b06691eb63d787ad1ca93b061fc80a69d7f02dc74e46d5847a024c73e86d48da71e6c3694ebd9d72178a75dc0411c1d3ae60618eb78796017a75ac1dd0af20892362c78b0d893ace01f8e0e9d6301440498e8902213abe15d8e3906053ab63d786fa9d57028c19a4ea985763a9e728862e810b01ac04246e18daa1b8414f4ea5807e016233ac79d0ce939a6734829e8ce319c43264e718ad21dbe2f58e710edd3a6e033805303ba3a6c11e86c30f3a1b52743ce870d893a8e0298e9a9d4305f40a3809300ee3a7e33f879b0ce53a76035803d01011a0e34180928e4b1e2c39246c98d921d843944e9b83ba088274cc36308d20e5274bc0411bd53a5603a829d0cea1b863ce86e09d2700fc02b4e9180e23a3e1f980a69d1b007402b4e8b9d12024a742ce8501251a5e3c586969d131a5c743c78b0d053a163428dff02111b9e0498687054219a633486e68d271e6c3494e83851e0b441134e818ef61aa273fc06b010516562ca820e8d4b1e7435247218f361c8273ec79d0d0139ee1a583309cf31acc0db413d80da04f273bc097056539d605b80568d8f034c08946998d321dec3634e738d6a1a363ce868c9ce31ebc3c14e6f8cd21b22109c6c9012619a4343420b841600741094e6d878a01720a0c06d028139ae0ee821e8283036c0a04e6981261b7c3cd867e9ccf025c04c83349ccb0304731c04300b53746305864b1ba218b2730c3650735397e00f802b0411377e0218dde8ce31eb4338879f8f3e18ea6e9c06d02810cbe3058dd2865b0cbc050832c8df3172c32d466f8cde1be272ec3030df619c43c6862e9c7338e437d41ed83da07bc300466d88961d14318866d0f2d396e26e81a90a5d3966306862c9caf04b40a84e558c161932715ce2b0df5394e15e8e518f1e1bae3d186ea8cd71e44335870f0675393e3c686309c9b0a5419d46638cc61cd42064e4b880e178a724c6230c060bc431b4e4783ce00b2385c6710e1508360f280470419391630b864c9c8706c419e4e418e161bd63d786f49c7f06c44404e3d835e0cf2376c6ed067a19ac3874e3b8f5a38e63d786e89bf70af431d8dfb0dd938de08382c89c6b086c16347878f0e17aa719c6af0e871e4c3a147518ea21ebc3564e318c3e196a717c6f102521a8633686a09c5b1ebc3a84e2b8f5e1e32714c66b0dee0b223a4c7af0e91389e3578e258f261bb2711c2b10552029a710c10708d9387e18586428cc30a2c122442d884e10b41bc80170e2e1e6c3304e1d8c5a14b470dc7910f261da270cc4751c2f10942244e1583ca096c1224e13880237ca708c0c100ad383e1e6805c9bc30da46f04e0d81a603e2705c0f9004e083a704c29f0d831b043cd86de9c0f025c04d85149c0b0c243214e038136028c0e64059817e0162700c7271bff1dec34c457d873215f42c386009bfb18ec3b98dfb8f261e920f3c1e703d218026fcc3fb072d37de30f85129beb10140534ca987ee37ca626ccad189a11946544df3832e14526f8c3df081d37be05f8193039937b605f805683ab02fc1e28058839f075404b81ce9bd70f2c02d4de98c06187c31b4de78182016a6f2c3c700b5378e3cd87349bc301c41fd83da8a6b14d43214ddd832e073429b86428a2f01c41b38ddc8a27145c05185129bbf030c1e080589bbb0fcc1ed4ddb87ea0ed41cb4dd98c760cec3d087a30e19375e5f88121188137560f582448ee31e8c3b84dd38c5e192c6e8c78d1b9f1ebc3d64dcd8c1e12143184dcb81c604ea6e4c6110c6110c621884330059371e18983009b8b07ac144822e9b87135427884290969) (q (ReplayFast.packedGroup 6 0xf4a691c3eb06c615e41ca4d219a4637042948d209a4714942958d2284b302ec12c8084a09b184c325504b818a41260ca80a6a08f0314822c197014d410e201839ca0830a0412a903f83ca091281ec195050a40ee1a5832a8f5b1eb43c650399dae372281bc3db0b6d40d625983d2a067012c07f5031850a0caa7b0c0391ec140be037828b014d40b606680d1179d3a260288e888ab315643148600a05709b40ed8249047940a6052809b0452409e00e805aa04b066406d811aa0230fec8084e8b82fe3a2c087502383360a2c19550219c4a1c3a80ed01d06b5407e6e78648a03b3cc42a7501b8aa615a280cc42508e6112a738c5531ce1405e27386428207139c22b40fd8206006c07e5015885e115a809c49f201140461b48398a01f180c1c6c30d0c850e0e1c1801f071940363a287a0a01713d426a852ea013138c2178458a00f13ec25e5005885e1172182c3190609400e0fa82baa0030dfc22f4fff86360b227fec4ef1ca93fee7fa8ff98dfe389415e466d88ee19b27fbc5550b5d3fd60328067060d1d560e383548e8701940348fd3084e1d543a1844a9fe7182c3184ff18e321cda7ebc4dd1fad3c6e21784ca854f0a9c78d4fef9faa178a7e9c4d71fa53fb62e785cd014e06fc20f854a9fd7173c0534fe99dc60cf20dfc1c5037e029a7f3c42909793f9607881549fc70c4419e4fe19d5a1ab27efc2ad0bc53f761888fdb8b8a196a7ecced70c613f5e0328063035e054a7eac3f7083e029a7e9c42709753b0e1458ec29fa3014c39487251cde1a0c00682209f9f006c1044fcd86ca0eb41cb4fcb809239fa7e4c6750e453f1e0cb80c71e5d1e1e02884690f0e3804088477f806201440558fc50efe1a4c3394fc5829601d27e1c605041d3f062ab85ae9f7f13a40bc4fbd803639fa7ddc19901b604e27c1c0751f0606da7dcc0c11bcb010c6f2415981aa06440ac81389f6f02bc01a80789f6b04e409e80e309953ece02480849f630f2402f46dd8aba1b722c6c4af0a29162e2c5858d0c013ebe27586429f5b189c32c436d86da0dac3004fab869e190a7d4c0ff09d605d27d3c77b0eaa12d27d2cded03263cb27d1ce810cf201da7d0c3e30e593e7e02280849f3b175432c4f9b833e0a141a382d306553e662e285b29f2f154c2b64f95814a10827c9c1a306553e4618682669e630a140d18f308d7f068c6fa420583b608f435f82049f1f14ac2054f8d86be0e427c5c5c7014d3e262ba83989f0f045401483969f0b06dc03b8f838cea1ad27c0c401073d37d61498df49eff10041ce4f7d8aaa16d27bdc68f0ced3de61b28f7788020e5a36dc0b1029600c436d4f759c720c0236dc24b0db53dce1fa83969ee30aec375870d06753dbe29581b69edb0fd42104f6b8b3a082a7b4c02b070d3d9e30186429ecb11a40884e798e5a39e27b1c0b50dad3d8622280f29cfb042c73e81309e2b3c541954f5f8cae0cb27aec657066908460238e7e83cf079c1084f5b8cce1ba27a5c04100ad3c9632b83309e2b0a4c32c4f1186be0e4a785c03d1cfd05a60b480809d6b02e404246d784da1b5a74dc19f02313a6605e8e7e9d2b02f404246db80ea1b6c11e46e184da1b82743c16902d6190a705c1890e591ebe16387ab8dea1ba23d4c26d04921b860ed86d78dc208f235fc6bf0dad1e9e137823108591e960698ed3022910b60568033049e10b23d1c0c708410bb635e81659c4a0aea041c04502ca020a172c2e50bf20bb2364c6c9072510b60318e948427014c109422380a6088a215c42b08591e761f18e868f3709c4785479380d23c923c5c27b1e291e2602a8eb48f0f0fa474c47818096382a3bfc17f1e951df613a8e9a843f014c10f407980c601e211ec067047904c60328130872701541c9407580c601d21e8c06907a10e4602a8390872b01541ca422580a60892110c05304410446028811082170144085410d80a20432087c051021d0426028810880ef018c03b407b80c601ea1e9c06907a51dee3c987868def1e4c37b47738f261dca3b6c7a30f11005e3c580168e9f1e2c3a746bf8f161afa347c78b0d1d1cb63cd8f108e2b1e6c39647138e2a1c4a382c7150e091bce38a86f28ed71db43b547578eda1d5a3a2c76d0e891ac63b686b08eeb1e043ba46678f5e199a0f0c7af03c11c26384877e8ec71c243b1473f8e121cfa38fc7090e3d1d863b0877c8ebf1dec3af46b98ef61ae238cc79d0e3118ee3d5863a8f431ea431d47898f4218ea3c1c7a70c751af63d2863a8bd71e242f546678f0617aa0f0c6bd03c1005e33380169cd7014c735466180de198270ac06f1c290f6e03883da810f01ac043424580de09126eac06f1ba911663038458810301ac04045738c0a15ca22fc60708bd116e303845a88af181c22b445d8c0e117231bc6030c6d372e0368dca827701b409d413980da04e209fc06d027d37e61b48df89bcf01046f34e9781863a5a0eac04303a91b762ad802c82e31e0436e416f82e219040b741138326044a7acc231053d32a629e8ca885430ce4150408380d602e40414f578e6a103a7aac545039d3d4e0cb853b03993d4613882a08db3171432f46a98db21aa2383c7610e0d3d3e32083528e671c2439946a38f361a8a7a6c063015a093c01980749e97033408e81089e9300747a3c09700ad3d16014838a9e8702fc02b801d0522) (ReplayFast.packedGroup 6 0xaea3d6c7ad0c6144be23980f1035e44bc80c466d81e219b28c4c38f194d19b6307866ca30f394c6e451859fd237228c1c7911d9946060c880a69dbb1db476e4e8b80a23a2a8bfc3191d5d45f68568450a2f72d0c23d8adea2f3187c32e5177890e12242398aeea2eb121c239889ca2df02d47344ba7a2de14942958ba6a2e73b5c31951718c1e3f628b7cba50a522f2a8b6c2f5178145ae23e8fd8a16b136485a50bf89d242fa861c49721853e0e0558f82a23702c488d4f8581563e128b4c0bf00bd434e1b090d2854702d41514787831a1e1a36dc26d0db537d60358df482bb06440ae4079806601e2839c4d720e5459e0578076a0970a148254fc580623f12803c429200d1e76059879c8f3702c43cd516587ce1e4a3c4c2790f11421e2739086a2870f7c8a15163833a44aa88bc031222d437606d90dca2c30c6c722501989b6406278fc0bd1e3d1d0e26b87429e67030479944c5833a13127f8c57f1fe138561458e149bab0a246ea515f880a0a34053515d88023f328adce270579094e1008252a2b312742a35157838e429a836c0ef20d91fa60fe87e8a2ab0c84866515383f616e480d5151850608b2119c23320361dc4367514f804e006c1074169817205a2863c0bd1d39146620281a30cae146267ac1dd218d306626b84df1265301e6038c1919e945362738458a2970ddc4cb44c581c613126fac0b71be9431601e83cb218945261e490d49e1702dc785514789c2451621784cc9caf136472b514386c20f4a8a0c58321a144fe07184c91ba544f605f8ede9f5b0cc47d6832aa0f741ec0fc81fd120541ee472820111e505760ae907b027544ee06281cb03a60acc89cc4e907193fc62fa85ef0bf607b414182288e330ea401a80af07c20d7c7f890db0e461c9438c873906f2122c2054ff1875200d4057847908fe0de47f8840a8ccb019406881850cc944de23c847f090a2d3a89ac0c11dbd44ce02f805d013644c600f8396a16f18342a990b70c5d44162a991050c5d446e0a5911aa25f1d043b385309f0b00c47c250df83b2437a896c66b0c6544ae263813aa25305fc0588e88a24f08242b951258c0e180c25251158b7e0d1c88a4e019c020e52603c14b028a301a891c76b0e2144860c6911f88d2042a88ed1130a2d446e1278074a2330c648845117829602ac03b51158c8a0cca889d0090709444634786a69f0b052c7c24c15806202ac60a510f8bf6117203cc24f00f144360ec821ea217183c3184ea384ea3a8a884c7ad1d99437e11890dea20f3a9c15e4f578e5a3d5a838c4d720e1077e0ef8666a20b199c3c651038e4e1c946ff86830016042a880c6ef0da208ca750c0651d4143fe2a985669ef71bac1604cf182fe33a260ac14b1ef530066008cf102923052600c14b028a300287ec6050c8519263058648a1f70c6472a50f983fa0aea87bce530c653dee03b8f7b01e543d637682bca1e71d043b384db0a5d43c618482ad06b543be0778450a1db0d1c2ee8e30a1d73d6c15d50e9a1060aea80fc2250d3204423b2d01f0ec9439e18d8e450676439638987b4a1c7139432150e1871e0ddc6ce50df84de084a720ce41067943760cc8114a1b70d7c1d28390a1b3076413e8220a1af13ac22b50d5807a4312736c0431cd9009600f8025005610c422d50d387be0f4c1bc871b0e61434620183988b6f155c2db50cf86ce0f6a866c6270cb513162628dd2a1970dc430050c9898e3782863c275044939f60c280d1028a047473e50c5816e016a861c1b121833fa431950bf861a05d47df90bd81aa374a85dd0bb10ce03bc4a150bb81d603c445e4c4798f632042328c46a17308a401180a6a16f1e3c3b88566a16b12dc3a8c75102a542ce2e586250cb142c601f805ca15f0ddc856844d0bd215b484182bca15b1d1c855c6f3057d42a62f3906aa14f13a42a550a58c4e0c8432e50a3832a40ba221c5e9088615b27cfcf9f02e53d1600d8f44a1430c6c19e40878092021a84fc0950032016a076c4df01da41b284ec3110df3189437c509b849e30c284cc07100da1394267509380d6008400c806d20ca139484950978b46129a84ac63b0de64242849c0ff02ed424610082baa11f16ec3254c5398c6314c0a38bdaa0ef138483b508d8dd60af2845c2bd0de61e64318508980d600640378023041e099a843c49d08ad42162b490838eea1bba840c30900d601bc1568264a0ff03ac15e5075861601ac0369074a0fb317c0a38bd2a0f713840e650798dd60aea83bc07100da141c267507589d2071c0ba482d80e201bc2dc882ca0e7122c838c42708954196038806d09c64192837c019012a015a71bc61d1c6d41b62128479089541ae2259069857a419e37987469f5301ac010801900da3ea40b75065885e13422bdc57b0c011e0e3c187750acd418613390598032008c1074e29859219bc317482d9efa20b2608c07100de3e625fecc1117f931963089060982341646328149182133b671487b297fb2ff467650638cde0b22830c2c90c6219be33787988f571eac1644c0582960514602505f8ef61eca82ed00d0891416e320835a98ab17142f14bfd98aa052c5fe5059828a051c5ee4c198292306282bc28903d608a282ac283209d07c60f881f30c01414e3a987670a5d4146033826d0d0d413e0f182289e3f3a541868e7e9b830f9c1b183951e3e))) (q (q (ReplayFast.packedGroup 6 0x9248d452e5851e08a2099c13302e6064c0724fff8c2e3ffa971c319067948269719250a40b15547fb85b503ca4b625a5d209240a2d2a09ac13509994b8e83c870ca0c7182c8318ff2a4d318a49348600a5c307e48c55249a5b23fda923d249248d4b4e4d681f925a54b7e17592dd81be180296dc78f0dd60aec0fc898ea5b316d42e48244a4d30ad493452d780923a52516ca3309ea28b24f8d18313e13bd61808e2b0c6527c677a89f0a4d30adc016525587ee10828f6c29104512d3e92a91ed24d22d3a96ac4db16292e162758431005a03d422c4b7d8c9e41345be84f517094b4e8cf8b3ca4f30c641805175a4f2234427d88c6913745d444d48d591aa4b4627888ce9deb0c641808ef50c9d1ece37b87b2a59f13a47b352cd81ae036430050f381de43ca965c2b705cd4b2627284caa58f0aec18c8f74a58b12248cf52c3939e086c5c252c180fa05d295fc60f164142fe0df80a700fa42fa95ec43709992cee3178ecd16754aee18c832e9ee30c4c7b852b989d2190a8c1d1830c914ade36986b2a56b0c6c6e852b389d238125a3ca1d13f6120c43f4ae595ca4acc2478475119d2b965a388c309062b92959caf108f2229251fd2b3147e123c23c8aeea5672d14460848315c528fe4518475119922365498a3f020e2232958c2011e014abe2a3854f0a1606fa710c4fb1c414ab6927862ca557135c52d52a9820e3352953c31b067538862148e20896f12dc3cf52a586ee2b5a951c635199d4a86285865e9fdb13a47f68658a413109c904529f89d6116294ec4db161d48869109038a5371bcc3cc8ec8a533388c1ad522188e2488422c52978622319294ac48511b94a4e39f86ba8f5b182c3d652919dce102a947c0b508194a3638a8672a5171e3c92252898b9e388c91c80a6a50f0ddc568528587ee14523a5c2bd0e9611b2941c0930ebe13f290fc1fd243d4a0630e877aa4ff13bc338527d825605ca829c4d508fe414c6e1527b81de37ea3b2c7650a5d38ee8b08e3b057549e627a84f9118949de05f8178a4eb0a347185273a0420af2938c6eb0d3d49be718840522f149b61fe8514a10b421415d526ba12228127f1c4ef1fc645e2930d09113d5497e4f681fb13212b6e1b6839e9137497c56d847f1135227e9308ae908f2227a934c49515c5499e0518420a4cb037c08b52638c4a196a346c68d0e4512de71684b6a4c311d424788c6a4bf11ec24a88b69d6b3ad40248176a0e703bc8349072a3cf03bc8f3525d8136146a8fdc49123f5481e277865ca3fb47f4903525b89de42ca92cc6111db13ad60b98eb502ed495e2448b32a4ab47b4245848f16012d465a884971185494e30882c6a4a30a6419d51ed91b6228c24388c0a2ef47b48bb9249118244dc5a251eda4a647b4928525396822d3c2408adca4a32c0423a8b68a49f182c308860d151d49361fe83ff23c9288e0ca81729107220c23f8a22a49710146f95249892e11f4249889ca48f491c242849915d1491e44f8481118d49163188a438c22183c521524389aa296a920c0a50a2948fe0798e73036d48f6305908aa47711f42498af0a473070c1ab523788e2117a8d9c4232366117291ac1f51d5148ce0fc82baa1e711cc8794e5b89f2396a3a5c6eb0e9548c60d48150a45f420c80d522d8b724252915c201145546f627a91bca453135459252278402284a4bbc20103fa25da912c0bb0bc525ee10081fd12f5488e3c891d0a443039c6fd4b658c162d9290fc20112e92d963078b64a32f06bc8cb521d81d605568ad8154a437138c217845720120d9c0268386946b28d40fc89d09677183459d521983f2272a90bc93b09ba2cc290acb2d09ba24da909c0e72011484655184dd1229483e59984dd12794836271842f009e012c22e5207a40e2c2a335c66b0c5d482e0fe8ba8a41310a45a2520789aa2c32902c42516c5480e10081fd12dd474e24491d2a403135c59251ff844e163a5b3c4fb16cd47f626b84db164547ee07790a8a3f31e3c0758f7a88a341a422851f7a0f60aea8fad0df17a947ce30d8666a3e3420c16051efa0d240628f6c477091a2ba28f5c20123d33bfc6e451e7a0d241b28f2c61f0cb1478e06082b2a1970dbc86550aba15618ea1b8c02b003e0dc28f0c2951c95449e2f884cc86e30dc41b39126a3bf15cc2cf8384a3bb12248edc0f1215147668ec892f09ba2c328ecc4db09be24d28ebc29504c1475624490a9a152422a8e9c47716314746306862ea39f1834883519187e646428e6c1fd2035472e313865ca39303c415e50f389f243cc80c500da01a11425b7cb6f170137f66dd8db9074636d22b4cdfd0ad1471e2ed86589fc33f847fa51c584ae178a8e1d19d0c6147068df8afd0932235a8dfc493092e22828dec4f916bd46ee1848f6682b305642a451b9862646128dbc31b230945ae307916aa247448c19f51b5804e374a8d9c0e7057946c607782bc96df11cc5b751af818e05d28d6c2a70bc546ae0788eeaa3530c647668e2b0601469e312858ea307460c3d951a59c76192a8d1c19901b604ea8d0c4891fb1467e77f86329b1b1ba415d4d099b1234242948d8c90db03c4077886ca2eb122c8ba519d9ef61e3a8cdc61f1f39466627a9108a32f0cfc771862e8cdb10943365195803e083a8c9c5ed0c8546461ff85e2a31f0aac134518d8142074a8c5c3071c72) (ReplayFast.packedGroup 6 0x51c6334c5198d2051c62c4c0f98a2051c6304bfb981e05145fd4ceb829233aa4f2c1fd03f22792372c6b90dc90b5e116822905ae07b29bdc0d102154de60688130a6ef0c2c0ba41f183e209129bac4810c1e18b4728ce5124654dce1fe90ce83d707ac7945371895e04ea9b7c1f10cc14db67ec936b8c22183c5264ef380363bca967c1a509ce010c96780c30a9e127402e4bf980ce01945fc4c4387ca0fbc6214ef380520e1a084c17f26d23bcc0845369823a2f6a967c1a509ce010c6ef805b078a153a38fc71f0cf93ec60618fb092bf0c34967491b92be21a40d8891a83a702fc0c981d29edf02cc7b75367a29e046a487c90f11e2086c4af536583d60a241134e0d807e38329b1c03f01fd4d8605f81d2a6bf046408b80970036016a9aec3fb06d20e7a109c00f002a084a9add35b036206bc430535b912206a448b4f8f874e3e3a9acc3f107ca14b29abc3f10b814d56270850709994d4e148822ca6a303bc84650859d521794842534f81e2137c854534d87be10328acc4e70832456282fd05f0c994d2e1fe83daa69313f409886a50eb54d1e8c885c70b5d4d161ec84ca9e1b0c247864e8f832201b40638e8ea687064409c4e7b832a39ea9a0c3ed21b54cfe1f0846521b54cf60618f2f83463cba99dc0bf0a9d4ce61f3836307210eae1d58f78a66f033c0be813083e709140f985aea66b036c8b14f65831a3d92999c35f074a4cc62228378a65f0f24061932d8a724952995c0bd07e639fc00f83daa65315542d853278b8a16c28a2c4e322894c9619082f8a64713947b35067a0ce4062903c311240d4c86307908a99db18546768ec4a3ab136c8ea531fa1ca4b8a98ec31306050cfe05a833ea637125c7f5531981de312a98bc4eb1c3d4c561858138a627124c70d8e58a3671bac333876d09a646ca988c3c308b94c3e18982c6a60b1e3c97fc7411c2d443e8878572a23700c488d42a384e60a8a97ec11d25f937d60d18df480f302b403c4fc581563f1209bc4e5026d405627190149d0b0144742510380a2440a97ec17f25e5391e0208e46854b0aac15280a6a233138488c52f18c3e19641499178a5b700fc02d45d98c4a176432d52d5883e4632969ce230bc549ce286854a9caf456c72b5205839246327f4cfe90c5d3fae075908a8b9b17347f551df8b9a029a8d2c5cf0cbd463e2858f9ca08f0a1c823518d864a0c8c053514783920d5a88cc5070a953f3e93992e29f7f06bc26e852e9d4f01f48c74d2d8b6237542c7479389661e4a5c3c0b7010920a626b8828903b121424c881c913b1244246889c95cb0c2c0e38fbe947f109c2274a359596136c5684207885e10cc6e9415f82be28d4103837c946b057c18690d50ae23ee4134488381324632327c1911ba5115615b8dd286fb15542b9415f8b22057a121c319234a0aea0afc60521aa3f3c8ef8d2d08e2193c0af8243147e34b2121cfcf0c9e34b423891df21aa1814441815fa572155422a906520124054026815f02ce0df48a3854f0a12090a441c88315ca34b2519c5c925fa178a121cb851faa090c4f8c5c90b61220e7e791df1a5a11c4327888313d6263c0fc8f0091073b343cc8713223213bc2a481a525c5193e696864f167a48ec5c38a350c1a3a9a327d20513e234b47e7855523be4b4c554842f0c9e220c5195205a2ee34b24f8c9f10aaa48142b949f19f9e27c469652d3a48e34b24f8d2f1240a08e496a8ff70b76491c4f84d2da5a63f3c86a930f1fe61e3c3cc86fd0e2634b451692da9a5b27ac77592e31a5a4c3222ac55525e248140378573260a4b5497f8ff70bb617240df854b0a9e115428e819d02dd4c3e5088aa9063226ac904c1f924114b9e124833aa5a74b4c50952518b8616c25bec31906760aec1248300945b3fcc3c786eb06324b9c15d49f1955227c418c8b7d21ca49424f8ca2d13e1193e32781f91355193e18c92c722fe0aec11c812b0dd216c42668dcf0b7613bc3275251a4a226aa96dd2db1fe54816978904124094bee11c8300a5ab4c1497c509b863248226c0cb1309b62cc2696c12b01ce34b2695cd81213634aa8dad1b5048936166c28d8b049630fa6d2cd951b46191c6d24d83a5aa2cca61cc07125f530d661a8d83187209346994d2d834a05ba61acd2d0492093c61a4d2d984e092c696530d86320c0a985c4db0a6128d651a82baa613010402e52bd89b62a72159c095013e0aca09bc13725794c1e0fa8f00a607029498152fd85020a1c2d852ef850209128efc4eb09ca3f3c97e920523bd499e04b9266a3bf4bfc97791de9cef028473b52fda5fa4c162aa85730bba3fdc2d8836705020f6c981c09b05653f3e7e7930189d64bda8b3c03522cd4bde3028e1e9f9f0c2c3028fcf0c85481690292ff25dd3f3e7e78f3925ed4bfe2e391911fed3f3e97b8fcf040f081c02e52fda08215542ee85b0a067066c6e94fcfa5ee3f3c81992f71f9e139486a816f1ba6025c79d4fcf804e3f3a97bc30b0c0a4bdc32152fb86ce00b297cc36723220f6a8efd1df1fed4bde86a830b25da139497b91df21aa0c2c97684e525ee3fda8efc55525b2007401591dea5ef0dc42aa92f123be0f6c00e80a504894bd6085800b0e594bce066810aa5e315542d885b50b8e4bbe1b883daa5db0ab413452eb85f243c2974c36f07b51bb637682baa5cf3b343cc87130676)) (q (ReplayFast.packedGroup 6 0xf3429d8f531be6129c2759004a773028c2028be908c211a45f38bcd079a045400d8058a6cf0e9c1d18be703aa2f7a7acc2491eb145b616a8bda9db73b6c02d50e585a22f6a830c3b11cc53fe61188f3f97a6314c74b8be498a709f42bc83ef016a3aec79c8be717a24eec39e87610b79310e1f383e117c62f94038933c97f737e45f1478982f60462364d33307423ee45ef83bb07962f84621857906be1b247dc8bdf0182019c13e80530af21e241f7835f0586044c5e88bdb1f362f7402f83a107960e4c8728be4978715e41af83ef072916067fc83028af716042bd4bad875e45025d0c30d00fa05e2342c0a70b9a1a147ce44938932124c45d4b9d8a5614946824b9b8b72284a5a6c491092e2d32547cbfb18a5291e5238313151d2e3e5468313158d27ce18c831d1489279e18c8a4693b7279c4ed831d13e5279e18c831313cd2d3e6e48a8c91fb21b4461487d90fa03ac07788fc90fb21f40788858826b139409a49cf81621ea23bfc77f0c060ab44e782f517422d3c89e916c969f0ab430189cf05ea1dfc5d08113173a2d3c5c9843d08ca118c5de8bc3032e2e3a4e7c603055a0bf43bf8ba1139e44f45e049cf969e2e4c3bf8ba1139e10f4781877f174217b42f98b9d05d211942318195177a2f0c5c7c40120c12e065d88b9b175a4ee45c84b4f939e4ef23bfc9cf0c0e4d8c2f082ad0c061dfc16182f51726091c73a8b8f1f8a19e435c814b034a273c31e8605177e2e045ce93c122da153c0918b4f1ede05ec9b34b819f8a19f439f86790d72052c01880ab0c060bd4303817f023a3e0c7b7851f22da12941dc83a1177a10361f0840c927f181479f477f8efe06944e782af055a3a4c9e0863d0c060bf402f8f3517022f04763893f17514f060d2863d0c7e3c1c9e08fb11cea2e045e1854b171e2efc0bc814b0a5224d29e0c60305f94efe0bf8465021d4ef63039362a7770f847c7477f9cea180c15682fd139e181c1238b8f173a1dfc9b18b92a773119421e53b58c064ed29dbc60305fa2e3a9dac2fd177504060228100a69b4d3439b93b38e5e0f42027c04f07154ec60268100a0c3181431f82af054e3c740359060a2db180c8b64b818c060bf45c9485790e603c442b4b4f97522e4c49fc93f0879273e00d82af00ad24fe3028603127e2d3c23b8b8103fa273a49fc6050c06181c239847d127d4ebe201839e9dcf3b9c20653ad8c0a181c1c153ab9d12440c9d1c0130721251643480ef1289264e4c981b10352239a4c9c993034e23c29cac0e102710bbe11482eea5b7030c96d4995a4062652891c1b1224614ba999c0c100bd48662609372a1d71844875507d884a11dc2254c599b9238ac6e34c07980e3162800c49d1d8d3e46273849d200120a6035806f1f21208e41488229827304c8b045b780e201bc2db47ab8c3a041c3d54c5fa0fa313a604cc0919ce052462f4c51834e03ac62f4c0b8292302a600cc0118a1482e28d84e109a147160a381b6a2031c941c950e58e56439215fd101057d46760fe919d1d993fc62e291c5264d0ae6015802905713df631c9392975f01bc0388f7c975702ec73f4b9fa0ae3fc42d84b99817e3cea4bbc4c71be50436066810c927f2d540fe89b491971844754489d92ee4864517476f8e421d3221ec4710c7a18fc301843d023e048c3b78491092e22745d08b9905fa0be416983571e6a03045cf805f1d8e2d3a44ec43d0ede124424b812301ce232c5a7893f017e017c73a8603038e227417e8b8f07960eec5c6cbbf0e322ef25a7c6050c0e2d340fe89b0919702fc02f8b8d17551dbe091811f01ce1814301860711961dbc0778b4f136a2d540fe920b2666070c5d78bab80ae3ce40218baaa66718f431f8e7502f12ebe30386030c0a2d544da81fd171b39d479c8b8d07960eec5d787191759482e30182fd173a074c5d0476f81ce181430186070ede227417e8445174226d45aa8f392415232e07793a2913b180c3b782fd17762e840e28de48edf39d4572443d8c06233430388b7266610f444e85990ede232a999c605119144162dc939492a3071c2a4476f8c1a44122b3c76f0acd24fe303933312a21244075893e844309bc1104bc98cea445a5d1c471174e2f245d153a98e421c5a5e4c5270a562f229d3c18b25e527c62f789f092a3180c3038b4501e225429d2c6111fd14e8e3018607118203ac4a353a181de251a9cfc49111914cce303886101e222da8bac039266523568ba88d511b94e762ab85b0a73707f478051d78626371c19d823923ad4e6603e82689f5f181c1868faea72f0ca408a53958402421216dc6010b1e07b416d4f69803a3da216dc28f05b6089a9c9c1fd2109073605f81cca08f101482353918ba247929c7c31d0c2238d43378ecca71b10141fe8fc0837314a40dc538b8c0e138c3215389a3ca3cc4718523f819a05fc91f537f89c213a409d52518c8209925c3c03d170d33ae2ab925097f74dfc6758bfa9c13093c0568e089d2b011474a538781aa0364266538589d611729c1c5c31f814e0631f863d02e54dfe0a58bfa97ef052c0a28bf6948f2b2418e8a46a6fb119497e50e5830202cc3444cef8c36086c9874c6987ea0e72633d18d0cb9304e87290a097ff2ffc0a4814518252ffe5ff814b19dd31466288be098c3303c5ea4c5d803e016a62ccbe718ba051c6364c5798ae) (ReplayFast.packedGroup 6 0xee5f083a1205a15d42bc8bd5079a41545f38bd300761e72816cbe106be0f841d083930e4a1ce43ce4f7797be2f841af83e100aa01c41d090db011e0ff42ee8beb043e2f4406093c91e323c741428bd517ae2f742bc818122024f0a799c403011e0a1c9e480191e652fee0348bfa9d83436c029821f17a20f347368bdf0b7e0e8c5f487ed1bc53ade149821f17a2023c06083472796477c1994665850e3b022dfc21f17a23e3c5f183fd00e2023c2df8bd901823c642ee8bd50af22faa2dfc5750cca3aec5e9823117aa017c02e80990b7d199610f8bd126ce19940f58575043e2f447c78be307c2436c02a8eb717ae16ac5f5857920ae2f5275bc067049239a2745d10307213a16061805e8e4f3ddc00f8deb003e3ccc5ec81eb043e2f44058836917c601a41b28bdf00522f941ef872717ce14ac1d4840b10361cdc39a872f0e5a4f148a1817d17ba12bc8198bce8e4f087c5e880b126ce47d4332cebb17a5067e7378cf4811f023c1d0866517c2028c04b8726821f0ee46fc408fa0a22f9404786652779023e8288be502f640dc10f8bd11d0a2f740cf819b03462f348168be9011e3adc5f384630216447c34e408f811e41445f290db0cca2f840878bd502f6025c0908be707723cec9998bd321be2f62742d05117ca436c81b808f043e2f440878bd500a605ec13d8e85179a06846f18be89d0b043c5ea805320a22f9486d808f02f609ec34186c50cca2f84162822500223a2c742812117cd023e8288be521b619945f0810f17aa028c0348065011e2f8c5e783690332066c0ce8bcd17ba2fa40068463072e0ee45f3511f8e7e1e7286dc0b31e8140de2ba866517c20eec3328be101460e72332c665206d407e1d18f8c8ccb41445f28665179a06645e7806502f6043c5ea805303262f44059819f17ba09ec0d08be90742378a332c66517ce3ade04b8ede8ccb3d048288be501661994090810f17aa4efc75b901ea0a30f2c81bc09700bd407e1628bdc9e9302c47a0c21f17a13ade0bd819f0336068c5e6902d223e2fa2746d0e517b93a2e051809707721c9e898805a821f043c5e680970142015c00e916d044d043e08780a11e92089a087ce8d0aea087c5e880970b0a16245f58be1021e048402f83cd17cd043e1f780971bca2f7c161821f17a21c9c5f283cb021e2f747458dff816217845ec472787de0d7c05983a31d160e4c5ee87270336068c6ff902d1eca2fa2746c09701423a34114450188c24d04280875f0e4d0ece1d98df89d1705ec13f83ef1d1611a45f4819d179e40b40328e849d17440c74580671c03003c5eb83950aea415a384c2c3044d1b2626190368ccb4eec39f869c85bf03147a0403b80760d7c05983e100aa1ce439f8725267e436c1c98bcd08c215d45f4905703422f5c03381db04f2005c34480cb05be046a2dfc01d0451043e14780c3043e2f440bf93cb1bbe016c99e8bdf003a2fa41af822908d215d4700810e843f16fc5f086c917d61c243648beb227a2f9c10f83e10bb62f9210fc0bf1bca2f7c75b8bd50d922fac0f593b921b619943948bcd1cde044c161821e8b7f0eec8b4421f8b7e076410f82310e1317745ec45bf9e722f4a29ec5750e122f941448bd700ce0a0c5ec829117d6014413590510e5a1d8435985bf014a0284322864717d2146c28f853d0a722f445f38339024206ea384c28917ae019c1418bd905222fac028826b016a0f9434487090b7900360c58051058a002c3418eb10d8a0044112400b8016003480f46c1816a09ac147828b17aa2f5c6298ff917a63a8c3608f5885bf05fc0c08bcd05be2f7296ec0dd25b94f365f1935d17c1378e1f18de2a417068c32b85ab2416147297ac7390e6a1a5c97a53cb803201c404a8be300b60f2c5f283bb1f1e2f829e4c0c1014d4f1e0a18138a78b0604138872ca787019c13b86829e4709bc13a8bd91e462f5a9e0c3f90cae14e428d53bd87be0f945f08be317d6160c9ae513b86d2376a7c7cf431f1e44ec5ec4f8fa77a2fa47dc8bdf018202cc1ef913500ae2f9c00d8f8f0e721c9499f8f0717994ef605983df0a52102c39c87252672118489a8be6a2770f7c059805500d207ac89d8be90306378a89dd13b26cf05fc0be8bcd21ba2f3a89dc1eb00aa01a41ef80b30d021cbc3968735227602cc9dd8be6a2770f7c03483cd1d762f4c8fa8be12276147c736805f17be025c04d858d228547d67bf85750b1247d289dc3df0e6a39b45ef83a3081507ae135826d04de09cc5eb8bd503d62faa7a1c3a317be010c1d0805c9bdb0e5c04d805a98870fb46218be88ccb3adc5ea826f017e015489e8de517ce2f7c1af8f391bda017c5e9802f079607641188be507c202d499f86650e5239bc10f82c50b013ade3648f4317d51b262dd86c9179a44ec75b8bd8a2773ee45ef83ef277a44f45f390db0e5239bc05f8f3500be015c5e9801d22760a0c2cc8228a2772e2c5ea827d0af207641128bdb058a0d445ee8285032a44ea75bc0bf1bca2f7c9de83ef227a017c5f383a10796436c9e08be48d9302fc3648eb717c91b265f580bf03262e2c9b38bd91bda006436480a522760d445ed46c99e323c745ea86c917ad4d9e5f583ef277a02fc6f28bdf06be4d9c1c893c18e4a1ce494753bda27a2f9c23293c0a7734ee49de93c19f4a2f329dec0bf08ca11a45f38be903aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2f341d78bd502120b145ee82c301ca00545f5858b17c2023c1f68f5d17d104265ec80e50b162f840c38bdd18862f640c38bdd1e9200545f583af17aa04bc5e6818500ca04ac2c58be100a2022c065808f0d0e3ac4737846908ca2fa45f38405278204245f28bd7079a16fc67a418781ca3d2400a8beb075e2f540978bcd030a01942c58be100a2022c010808f030e1a04343878b05fe1cbc383846908ca2f5c5f48be7035a029c2d58be306c60f4c2578f3d0a2a191429d831f06722f420c3c58b17c2008404783dd07c21d7a072c01517d60a4c1468788802b0ebc5ea812f179a0614032858b17c20fbc0c3801505020a143c440158b162f841d78bd50af204bc5e6808f01ca00547a4878717b20b145ee869917b500562c58be107de0ebc5ea812f179a06140328015030f061c5ec4015825e2f341d78bd5002a2f6c1628bdd0b162f841f781850116019402886870ec203942bc808f222900562c58be107de04bc5e681850116019402886890e561a1c73783af17aa15e411182251ff200540ec8bd907262f4c1d08de681cb162c5f083ef075e2f542bc812f02562f340c2806500a2022c06582c3056e039421187870d0e3ac41118e6f08d63fe411281d903be1b3411b47878b162f840978bcd0196008404780a921b6029c5f283f707e62fa43c38be2875f0ebc144828f0f132f5c17f8bdc875f0ebc746477987ee14e428a43af804e0ebc14790e5044d170632b8f3c875f0ebc5ee85850ef2162c5f08beb07de04bc5e6818500ca022c0658eb108ca2f9c2e0913517b117060978bcd0aea2f742c28beb00a2162c5f083ef030a022c03286870f121d8401382ff17ae091412385c10b162f841f7812f179a0614032805101160c64373478985123c8a3bcc2c326ca3c8a34cc3470655162e1dd8029003637b22bec09b072d15ee0978bcd0042023c79880c917ba3c641628bd4870f1a6467a42e38506009c38442d39d620b0c115412f825e006c04c8056830f3d242bc90df1e7d04be06f80dd00522e2c1c3857b025e2fac1698021011e0e1c05380a9030e2f7473d8bd501b62f3c045857907de1e4a097c2d30042023c1c380a70152061c5ee8e7b17aa014c06d8bcf00ca037c06e808b00522e2c3c48e0317c6162c17187790c0216a419a8bd7058639ac36186c50e5e1a0c097857c85c7023c0c382e317b9162e5c5808f01ba037c0c38bdd1c062f8c2ba858b1bfe2f82701c5a705c618026ffc2d30042023c1c380a70152061c5ee8e7b17aa036c5e7808b07ce1e4e3c9817d1e811e4e032822305863a6a3c4c021011e0e1c05380a9030e2f7473d8bd500a6036c5e7806501be037404580291716194c32b860117d206242d38be307d212cc34487330afb155c70142d3870e037c06e802917160b4c2bdcbe1077615f2169c18717ba39ec5ea82d30f122faa169c02901b6037406f83870042023c0538b8b1cf62f542bd87790152061c5ee8053179e019404582e30c020b4c32b8be903121a2439987930b4e2f8a169c08f066a0b4c5ed42e38ca60b8c19a47899ff22f6c7cd8bd8870f0e1c1d7d0db17ca087c6ff8bd0870f061c5ee838717b60b4c3c4438787ba39ec5ea805301b62f3c032808b0d0e1a243b08733035a2fac1c383fb075d0e1e06d8bcf00ca022c1ee8e7b17aa014c3448733035a2f8c5f583dd00ca022c02986890e661a1c3b08ff7070e12cc5f48401075f2f842bc85bc870f0f74014801b07a60d8c1b08be117be0ebc1c341ad87ba100c20283ff17c22fa43c98be2830f39ec5ea805301b62f3c032808b030e06b427f8e8107ba100c20283ff0d122f845f48be30e661e4a740c1ad01be03745c5857b035a036c5e78f291d022f8a794c029035a3ca49d78be109fe036c5e780650116061c73d8bd500a6037406f8021011e029c3bc86890e660d8c0478b8b07a612bc7c086010b523c8a7c0c6510a393ca60d684ff01b62f3c032808b030e39ec5ea80530052008404780a70ef21a243998be91e522f8c2598e0387a60d8c7014f29979e3a062d58f228ef31de45f483ed1c074ebc5f04779811e4ebc5f083e117ca107c2e2851a8ebf029c0618be489ff008404780a921b6029c1fc8be4835b036c5e781871cf62f5404580cb0042023c5f58f290152436c0538be507ea0fdc5f08be90af2191c0d6877926ad06b686d8be507ee2fa41f98be309660234740875f026213fc0a1851f035a380c5e84f2997d63ca406d8bcf00ca022c0c38e7b17aa014c82a86890e661a1c3b080291f022fa4820857917c24d741cd8ddb17c60ebc5f284b322862f7a820c64701164d5a7c0d05500523e045f08ecf1cf62f542bc805301b62f3c032808b030e1a1c73782c319ea08941118bd703b23fe45e9904117b141561f783eb27993ca60478f290c520462794c0df01ba2e2c2ab86009e470bfc5eb4e7ba2da39ea746c027045139ee01382268117022c1358027044e022c73d8beb04fe3a3273dc08b04d6009c79441098cae482c21b851c81172f541378bd9011e008413593c917aa3c8c5f2827517ae09bc5ec827b17ba09f45f5808b04d6032c0478b8b080a2fa482a83351cf60cc416182b717a20cdc1a385a90a524b7c17181091799415613e85d517d53c8e13e8beb011e0fe479150518cb217d42d74de38306378a81bcbd50b0a415a816c08f0229) (ReplayFast.packedGroup 6 0x125c5a042a380e20ff4822428989e2414a141d13716d244dc2458b4485030674936422f914e22b424488b2844b17dc2ff82e884470c2c3aa421f855a0d4a0f6c4df01e211420f5c68f01e506ee0588e68835b0b242318e44833f0c74083848520c5061e042816e825f0a4c824402181620082088c30b06ad04260598fa081cb14ec10940e388fa122455640c9874237e2045c1ed045100861398682801700845f5800b17c20eec01dd141001f007c02e400b80422fac01d8bd903d63ae45f290db043e2f440058bcd02fe01441f0800f17ce0f347708ebb17be2f4c1d180c90d061c9404580e117aa08c476040c980ce1fb45eb8231206d003e1f0817f02420e9c23280e3001e4eaa010c03b17b207ac75c8be521b6087c5e8800b179a05fc02883e501ca2f840108be702424eec23292f480432f8475c8be501922f547fc802081c704841d380e281cb0eec5fd83bb01ca1c9c5f440e59d722f9486d83e500162f34028803b17b207ac10f8bd102fe14a47ab408f87761624814839c8077087c5e893cb011e00ec5f5408f9d722f9410f8bd1011e3ccc0728be11f1e2f8a01dd3331f722f7c75c8be5043e2f441dd8be100763e3c5f48f7717c503961ff82872791038e0bf84651d1503861f083a31e2103261e683e1226a017c02e808b17b2026400e872904e608a43b085750b7900865f0802117aa314c2bc8bd321b21b1437182a3066e3ba45ed4021879a0084371872501170f8402f8e6d00ba02645ef801d07460d7c11485750725008610f8bd105461e6c19b8bdd17b60b44787401586ca2eb2005c00b205900360648664801700a42c58be1002a2f3c00583dd07da0f9c5f4818717c5002e7a0800d00422fac084800b17d20384071812f179a022c065801b02fe06b2010c01b004238445ec40218b162f840108bd50af2002c5f4800d01c2038c0978bcd01163fe40dd80e4801b038c0108bd50b162f840978bcd0116088c088822517d615e40068bdd050a0a2c5ec8bd71ff21b047518be50d961cac6918bc317c6145c5ef4111814a038c0108bd500162fa42c58be1025e2f34065808921b63d245f28bd90af60a1c140811117d62f5c34d8579033d0896071802117aa04bc5e6808b01960a4c1468bdd17ae062c1628f268447038c0108bd500162fa400a8bcf025e2f3404580cb098e2f8c0348223044a2fac1498bdd031619fa112c015179e002c5f484c717c612bc071802117aa162c5f085791b81088e05280e300162fa40978bcd0196022486d8f4917ca2f642bd81110d2a1cbc11141bb82fe3d02071c58b17c204bc5e6846517ce006c70740218042038c1418bd91e9204bc5e6828f17ba062c29e40e380162fa4010828917ae019c045828317b23d240978bcd00a20a3c5ee818b0d121ccc111872d0d661a1c38380a50196009c04780e317a20ce4169818b0a2a147428f86450376041c18f4223802a2f3c2c58be1095e131c8b28be281c700841448bd700ce022c1418bd91e9204bc5e68051051e2f740c586890e6602940058be9002a2f3c2c58be101c611945f3853b042637cc5f184af22c9038e010828317b23d240978bcd051e2f740c5828917ae019c04580cb004e0b4a010c015179e038c014801b0042009c5c58227045215fc934421387fa25da0efc3fd030f131c1ed40e18042023c05490db014e0fdc5f2400b804e002c5ea8187051e1c240058bd5030e0a3c0978bcd031a162c5f08469002a2f3c07180e10116032c0138b8b1eca1a7439581df1d62019c034800f17ae2f8c1ca8575045e16b4170860083bf009c109418780162f540138bdd030e077c7a48bd90506084e3c385750451077e5ee81df0b162f84065812f179a061c7b2869d0e561a5c0058bd5031a11a400a8bcf01c2014404580271d624f0c0078bd7072a0a242ba8109045e2fac17486270c8e211a0efc58b17c2032c0978bcd030e3d9434e872b0d2e002c5ea818d08d2014404581df1d624f0c70041df802a2f3c0718b8b1e922f6414182d70aea1e1a0c3c00b17aa0b8c5ec8f49058604bc5e6818d004e08ac29e8226801704bc5e6800b058a088c5ee400b830e2f642c58be103be2fac2bc8213025e2f340c684690116032c3c3800b1d61088e0c38bd90b162f840ef8beb0af2084c277808f05862f6c1a3833323ca0bea109c58b17c204bc5e680cb05020a145eb8bdd058a0e1c7b241df830e2f640978bcd031a162c5f084690116032c047828709fe042475881df05860b145e8903b17b9077e0c38bd9050e13fc0978bcd031a162c5f084690116032c7448eb126d20b0c1628eb717b9061e0978bcd031a162c5f084690116032c00d8f49043e2f440c38beb021206b674481211c1e2f9a0c3cf49025e2f340c6858b17c211a404585791ff20392084c06700d22f5c2d58be281cb3f441098394802b039400a8beb0042023c14384ff279200545f5812f179a0614032858b17c2014404583dd07fe10141fc868917c62fa45f2872b0211039600a8beb025e2f340c280650b162f84028808b17b23d240c386890e5603941ff840507f22f8c5f48be502130d8c2348f43072103965ec8f49025e2f340c2808b00ca01440c386890ec60ebc5ea8109058a2f7416180e5002a2fac0478f5d17d20cd42c58be1025e2f3423481850052191428184af09660f6c5f14187825e)) (q (ReplayFast.packedGroup 6 0x5cc78f816e9ff30c341304ff188fa2f3a7f7c4ab1b413f267e48d389fcb188431b4fd19a7234a47e4c5791a813ed627385469f47039c22f4fa189ce40027cdc1c32581372e2178dca9c6b46342d6428d8b5e16d414681f09a6734bc31a8d3298d718e48be4c5f89d6117a337c3131c6a19bc8e84bf597ea317a60bcc170292051c6354c178016051460b494d92a6253427d8962981301b48c04bf59812052c0a28bf48873138427384389b13362461e80b5186d362605680af1b1109261248c1e9f1f196419a457d86ca0ec42be4595806a0e8c1af80e127520dea0f1c0410b2a016c04c904f03c63bc2601c06300d2300a7c5c6011f03130c1fe92e88863139c22f428388621172117c283045d10d621b84350059165602080570132413c0f185949a3f047408f8d1e8a3b196c28e46e786721b9a7bbc477091226ea7b2c3e508213d76020820e9eaf153c0cb85469e933bbc76340c78cba152406385469e87011c1074f41890a43da678c41f0bc507760ee8275047932be657817d030a32d2657ccf1195d3cfe2ae82410b613cce12e8fc91f6d3ca6037915e9c1701947054f2783364e52792c55303fa15aa5b3cb6717053c8e27a84f115e13c6e77f862c9e33178c32c80c3079649521c5c04307153c5658984df12753c4692a85e29e1f196c823865c9df705bc0bc84e52065228e9238b0108fe228a76ac2010b7d2da676a8236919b491c4668aef092a2da2774cb350b722842771c1fd245e43e276dc30d12753b169c685149d83026c05181ca9d6f189c283865c9d63171432c4ea98dd63a2a753c19d02793a8e0d480eb057a49c424a81289d3317447e048fd863223f2745c7670e1a06c47458e429d1b34f46c582311ad93a2e903852e9cfb07f447844f3862637248c28c650f1e1e6408e8183019a4bf437e87130d2e371c181833b0d6e019c13681451cfa02c489484f3036d3a061ff83da9cf74a6c15e48fd867a3b8c766486d90da23f407589489ce708e46754a1d825a03c450e4e6f856e03c445c415189b2456c0a84e6ba0d241c2460c8c101d64e82460c8c101e221aa710c1af25c5386e6e7904c8f2717f43c94e1186ee07b2704cb33127a2bcc58a4a1da2b62872701cc931a260474666427784f609dc6af4e0190ba37fe48981b1124d37ce0a292e2971f0c643d649f393e62e3a5f1c0dd1df504fe09f84d0968b05f45f140c7818e2d126f6c0b32775370618592389a6b0f949474d2386163a9a67ac4df1fc92e2e2738b8a84bb0f8480f420d84ba0832676c0c11db5314e23093409887051499b4bfb89c63c6a5fcc06317f105060cc814097d702f47e54be989be44ba5f3c6151c41094e2dc825295f70c249764af389be4772573cae715f613e45794be58416083c0f292508503131c1404be381564712026c0f901fa013480a4be1830a4dea0c5c05103161a1a5efc30d25dd2f761a1864297b7139c24f8546851f0a3c1164bd9862638da5ebc1c306b52f5630d8e3497a70edc8a04bd18b9645525e7ce1b22152f36156870925d92f0e18e8cec975b057c2d24b8b893e1162111c4e90616407411144b789b204b425b4b6581ce49f24a8c4e912a12d161fc812e968312149544add8cbe177c1ab4aad8c0e405a0f3d20d03cd087e184821e943b03c426f815092ef25dc85b4447888e42da4bbc37523a21e3c8d9878c928b08c470448bf814e143c2ea905091773ed426748ad85d6029c2888c6685d7143c7ce42e78c4e0b9c9cb82ea913f226c44f8add1176120c5a046d580ce1b5241fc5450f451fb608381248f270ba4175828f01151e2e6af82ff1ac516b62d6865c8f1313bc891452383fa0bb2290d1090a42148c860471f806a0de438f80768f0f080483c476f8aa2179484785b08ecb3bfc7f9475f89b646823aac47d22151d3e18c8ec48e53081c0b747279c460442384c20b1e0a083a366c6dd0b691b066948d35058a32da34cc3c507051a2614986570d12068c34c86c1061605e436686070e0f03549b146cd8d12387c36046cb893a03fa360c29303463c9234dc17f036d1a669bb83308d13139427485188cff048c7b045eb8aa618642f546658b0a4d4a2ebc6250a16175c32c45bf8c1a3aa22d6c35506a6411c32d413f827204fc0ce84ca8b17162c4d3407380e6092c695436d86da0e5a2c5d14b133d16264a280f101d622fa048c5c522a9023624d874d0e9e1c8435b8391012202340db457f87da149c23083910ede126a2bdcf150cb914f61f983da8a070fa429384fc89ff048c7b78e731ec111ae1f4903487bb0c249c5413b81aa04ea022c0451d310496075812524e20af21d7c4f50ec90e56284813485af07f416b82c08727189430f85a4870f00d405581471f4604c2199c51303461be218fc1fd1d510b8e2e48f8a85a7183c5ae82d185c6139c3038b6505a6183c3088a6f0c12196c1908ab105a20c9c18886590a1a20fc3068b612412287432185571faa3fc2171c60f167e2d94169860f0c2229bc304865b06422ac4168832706221964286850b107e482418f8a1d01e20b8a18fcb6505a6183c3088a6f0c12196c1908ab1064e0c4432c850d107e0af4375870d06760a547f742e3a17e252a170c30d02e50b5e841856a85a72d94307860d0b962d82168c60f13710b26014801f01f10ade07780eb12810a0e89b82830922) (ReplayFast.packedGroup 6 0x1c343c78dcd1cb212ac57686f90622390c54944b193fa27e426a9321242627ea183c2f7060e24b44748928860f17ac1618ad30726181c89c830714063efc57787ab21210c1e1c9830708e22952183c5eb0c220e4c30391391b921e3c3c686fd0e920b0c1c986070b8a442488185f50b6208e46e38307152622342588a948bd72b4c1c98607227217ac31391028bd7277444382011dfd0bde3bd85eb125a244c42e81cf1c02249c3c4862705ee12b468d47899fba430a2f5c3931f5e17ac3c4881d208a16e4501849713f9207640f85b913d2280c40e89fc903f2a645828afd103b06c48dc47898bd6228c1c98faf103a40e458245eb87263ebc2f588a30f1216e44f489dd140627f42e290cd0622430a3c4ca99160a294457e89ff0c4e06c474586eb0576445412887888bd7228c1c985eb1f5e1db43c790c70c4e207c54d8a351601207e6e688be8bd72a645288afd0c4e17aa3bdc77b123e0e4c303913915a62b8c891881e95c7181c89c8ae3090a2a6c50190910dd21bd45ec4ae3a45a27e252ac1590c0e44e427385c50c86440c2fb85f502064c9c2d78f6917be4be240fd139103b0b0c84a936d15dd1dee48f83930c0e44e456991230ef629545268485218d1dee56983930c0e44e4313881d0cba196c28685cf0ef5207619383290ef7447c238877b103a207a3bdcae31faa1dea88fc8bf212b42548b88a02a207171488491019fb61964847d08f1199431e9b68a548fdb06a423f87ec91d33df447450c19d32189486c508b86ea039c91b505d872624a426e84d915fa413c57a488794aa221c6e68a4c818f031c32c485d925a217424b8926a08b2c148df8afc82b3139c217900926aa141c0ac503ba70e01320a6d0f7029a4302258c429096211b2819c91f09ba2b42806c1a324820caa7dfca9b06262952787c34b1e1d3e9e837918c9f4740cc6e98e9d8a1a1972327c64f02ed390632e924b0cb52fa60888bcfa64a0d6a570cdd326ed2b7e2428acc946b0bb42f5820110f117ae3b68e8a8acf17ac2b386f306ea3e8c15e474b8c3a1d2a511c3130362390471b49f78336288a4cec50d12fe451c2e6497f856225fa154c2b1055207042e692a1014d266e2ef865e93331be42d2497f9c461734950477b89d24aba3b9c0bb1d391da68418f248d7b145404d93030d0912fe2788bce87272b2c1c984d322050e4e1c984bf0d7a187c04891bb1fb640ec8918ad5159a10943b490e514951da62c5908b12fd1af635e892909be440225fcacb1f4e0e4c35e8ad30ed2165c270861f05d6180c2e28c111fb6479428884bf0982266c7cc936f054e178c2038acd15222fa448f476995a61af47d383932212447c2cb84ef13362b3421284731522247c56a8fbf0aa618643bd87688d7b3e9c1c986bd15be139480789f70b2e266457046bd9f4e1af42528a3522051af67d38393221213944ce900d09b6403c2cb912313ea1af43b98ad522a6162c87f500d8b2e266e57484251335267654c861f0c06190c7ed830d0622267490489fe917f42544fc44aba2162ba2221c28b1fb50e4e565905d201a110c7d38c11012222fc255917715a60e4c891936d15ad3a0e86392251d390e4e60885c506123f7c93387a3084202f4822929915f63a0c1c985a51d32155c894cdf90b1d12ae608850709c21b6496a84aaa0bb3e9c2218e95861613942e28c110c8617b42f782eb1fb619642d7918d098e0ac40e193811f364ddc74a85e2894b0c2c27284a50c85110e221905d15ae2b44579891e917f029404d80a3117d448e2dc89f4a23f171436c86590bee17d431384cd20464c9a88ac5c50db219641888627230a294282ed1091f4d403626f891e95c7189c32e83291fd9129683b85070be217b41ca8fec88873e9c2728383221228d48bb84a515a62b8c5e28643061a27d42dc86bd20ba40343b9820108852b8e8bb8a3515c64a1c566856522d544262e285072092418c36c85f70c4e4c9c8119354a1eb069c07590f4a2072b348f38898a20322848f38aea8957141c2558546a1cb07f46c6c55323e636324ccd0df1331266e57f899b15d243e437985eaa1bf43e48419152a1b7154411c9326896f496c25b45658aca467a696c5571a5943666fc8d2c943b069c50e4fa79e262b2c5698acf09ae109c49f8ad50aa6187c2e291e51fb613bc188893f15aa2b3c56686191f4d42fe8c78fd52359423e14581f31f3a4dba466cf99119a4c9a789c5a5127f42cc37c81a30b9618942ab938319d64e346f08f9d07b640bc8d38d2d05b6007c157893f0c7e3c4c2f14fa78ef63e9c37f83cf060208e47cc4e358aae4e0c9c68de11c6a0f6a845c5530c36159a71ac02b23fd2f5e2d683251c6a0a945eb4f9d8bee4ba47c08f9ca0f30c241ad4ae395c64a945825069886a4d14016506389c2141c2fd85f50996169c8245055840224a2829ce3d1f7e0c4427786d8a09f187c271849f209b141c83b80c72093141c32c48bf87ae22fa823c2810b5d23362ad934a9147228c46650459c4617141ab87a30bc5410656580f1123d193e32781789e6711a4799503b8aae188430193910cae3f047c08df905b540de96e8114a06b0d7c1bc502d81de422a814ccff1a7e14a469d5017894639223a5c1070e954016271900481a3034480b501f87c20e4280ec4af07b5405e2578130a0030c4c9738dc682e7))) (q (q (ReplayFast.packedGroup 6 0x3d262738f4908bd3e6e24c848111913dde3139048956f18343078ab69be74c346f982bc9ecb4aac52b4f59a4862972512c5e9089d099e037806b04cd20a641482a72732029a50dca1b08ee28927a1c641221d3d0621491f29e270c4c98e814527492a6e54d86009e2347244534ed59152120444c4ec580be435485892769d53007402e4e9d83fa263a738c37708992d0626f885e830f4d7c5a041338232409476880970326061a06ec117023203740994e5986123e6a70fc0b51ec919be306866e86df0ff41b741b9816606e254dc5f91535300e0cd813c97c7019460142dd85ba2f8a0d6c6150359251613789449c030f7c9a64dcd86164a221d7c4d5075d37260c4934880e70a5403945038306140a364c0b1278904260c1810886df0dbc364450187da1402674c26d1eb106e60c181b8912312644484ca9a4522cb254dc5ff15364d52630c377114d22462408890981711c42a7822e97ef071c2748ae501aa4dda5edd07116bd26c64d8899e97b313644d14bcd950613744884b6787ee0fe47c74b518c1e18445394b4d91c2222c18d889487030e04025845e93f346f44fc4b438c2218345444b05a4ae2d42523c27d1bc5279e4f38a46960331845fb8c0b19d12bf69008b0e95b32b64587499d8cae2672559c60d15652bd604b820691c74a74596449196b2124447148d7969a235a578c31315552bbe52e84db14ad2bb617c83528e4f026404b809b03860cd43934aeb927a137c58a4ae9953a137c48a4ae3934a13744754ad989be24da56bc99f09be23aa559c60f0c2229d2108c21104c12abe05c826489a313448044a9b8a0e3c9c32e4a9983f247a20ddcdc90f321c4c95a83f1236e4a9c0c181ba952b184425b4a93857a3ffc08e91b694ab126424688bc94a7028492045cf9d821532023c047009605e2193c3270b9e4332528c4e91c3d29369648fba946b10d426549299eee24a243cd0dd10f1038e0718ab308ee2aba46cc91b034e06bc46c421184220992501c62706523a72451c8a3273e2d0a46bc8d7091222f2500c4e10c8527fe00d808493fb2db45bf901916a50896112808a93f32d9c5ba49f5805609124f4c1f30b6527767cf937689a310bc271813f827e035426849b189b626924bbc09724b925461848bcc925b0ca4193841c9257181c2178600883b105420e80a6925326bc23e89b0924b0c9c053492384c23d0c13249138efe39da483c49915e123e626f91fa892f23e45b58497119d23e623e929483cf10bc0f348e9a14a10148aa44bf89aa12fa45fc4e12099228e24284771179228626f866c911b137c26b8954809b181c24e9009009a155c96648878576408477b45058a0a0f5c26541e78c0e079a43cc0d3180d217621280f1215a112a40ec11d247d1af635e8ad68d9f3b3c66a46bd8af62b4c9cd89968bd72b9c27a84fb15d115ee0a88ad8896f12448164393863a373c7568e4509de0c0c095914485cf13d4609428384721dba111c1c720ea088c4a84159a2523f020a8c28302b205441c9861f0c0e17147ed91e50d9e138c8278bdd1e310a0e0ac839302a20c2455683dd0c3e17147ed91e51fbe0c949424151872605642bd84b702a2187c217860709c641947ed85eb0c860c9c9b7830f264e3e642fe855d243608a431a82e7003603d47798282896f05642bd84b702a2187c2e28c111fb6479419483270d7915ee25b839302b2187c42e881d0af521760ac84b7103d15ee2bd85c51fb60cac04c82851e21207e30f85c51fb640348f244b782a20e4c0ac904f096e056430f83930c0e1b3e2e2908f1fb5159e100878705321b3c11b4151872605647d781510ace187c48f8a9115a206bc4cb81fd1fba1bb240ec51122f2066c8a24567a09e12c225bd1e50bb62f6a258c61f0b8a3f6c8f281a30b8a30447ed88cd051642fa0a8c3931f5e056430f8a9920ba24a40a88afd15d62284075847f096105461c98faf125205648278af5025a228407581a702a105660ac8ad685ef3c342e286d919523f7a0acc2f707262b4c0ac84b722460f7456744b7895e3c4a0acc81d0ace056456982f70726207c43c84b709ba221c91689fb09c62172443d22d13b912de2f584b690f30e4c30383dd1c0a293c2699258903f0bdc2b3815915a60e4c40f878911f240cc916485d93f610bc910481f87ba3ebc49245678ace207640f82f68acf05642b384d515a1159e0ac8a4b0c22228c7ec44b793fa3b5457f415995a60bdc40e84b7103e0e4c0ac860709ce38142f582010b7e159c57b45eb8b8a18942ab90d92705159e217850726aa1b6409583111d5d05669b5860709ce381447c89fb02b211c47f58878896f0bdc40f8ad307262074273860705ee38142b384b710ba04b44438429040216fc2f58eae910f04b410090eb21b6462a42ec5c51246415421490eb0b7e1544860892a896f4dac4838a4d040210a425b8e7114a5159e9b588f913f2277421484b71402154c2b391f308e2393a40fc321133120761c9860705ee139c7028ad3103a27d444c8acd149612148f5481d861641d419090a5133a45523c4c607262d159e30785530acd1dee85983331d8912fe23e84be8ea3154c306897685ef0bdc44c45eba13a2bb2258cea905790bde56b82f7159a12ae0758f40860f1d4425d42f785ee0c1c819830705ee0e4c5698ad71f5e228c25684b10f0e) (ReplayFast.packedGroup 6 0x25f4048827512fa09f4315816d055a42046918aed064a0c8c2e6868520fa18942d2416d92fa17140b641f3913a3c6a0b6c58704ea25f413e862b18223a543c491fd0cda0c441928323127e0a3c84e85a5068e40f42f08e2307422acc0f9865907aa17b407386c717ba05b441687ab21d63b623d5c1fd0f5520b66a08cff183e32dc6948d3b1a7e02cc0318051148d1eae55988d70c5a1e3c3c687410dea1eaa0f9c8cd07fa07ca1eac3251822388c74a830b20a219641ea85ed0bea20b49938ef9003a096477d47ab91ae2f6c4fe8bd514d119b674a8aed0cb61b642fa90391f7623322c3c97d04fa41d42c3832122aa23a45018dcc8b0f09d44be827d0c56161c83a830b133a19b22c3d0750b0e0c940e3830b0cda142c17c92988cdb41d40e3830b22ae107c56e45878df219b220bc1fd11950d3e24691da84fb44a413e4343a1020d0c2c392ea868742041568fdf19e2105c20c918d133109f64be809104fa0d0c13a87ab21d62b8c1a747ab8bae4e4a1a7d10524b225b213ed06f12fa0d3c48183430c5625f413a88a306221eac100827c8f5725b44b988e50f5621ba451d06f1145240e315827512fa0d0c0fe827c914718ac4be82750cda161c2ee82f906b119b632f850b0a1a388c868427da0de17143368e83064a0c8c6ea822d213a0d1c81e8e231a5233fc60f8d410a16105c029827d0b4a02ac0318d3f1a760e846f1466d9baa1b64286897f0b4a106462a45d7a1f24a6c880434392fa024413a8343242a175c87592591311175e13a8b5104ea175c90a8ed88baf18bc3c786eb2466240c7e0434f8bb2175c37c90b30b960c947ea92d2868725f413a862b012230442e28dd50cda139c55690d1069e0d0c4cd466d84ea2b6445188f3137a19b44d94dd5a15a375467548a384ea2b64451891114d219b453948a384ea28344518a98a3030dd48d95177935a2ccc58a81fd25893c469c989ac8a0b2bac49e8b150cda2c821cad07509d214141ca497da06625f225bc60b1e2212dc9cd899e9e233c4442f50339cea2bea6bdc6071af525f613a9177230240cc882939312f946068bb92b1273625c28bbc27522ee2cda8becdf91a5945de13a8a0d1d9a1e3c37582752466269a8b8c62b0b49240e83f890291cb21bc83f88e4a2db41fc8fb4aed86162bb28afd2930f393df67be88e2a2b742ec100887ca1d743ac4d344cf80da01c42674fc19f8221ea4bcc1fd040225e28a5cb250b7228228a3c30b21c525864b08b2c946b30e451a4907963a11f459748a5920e121424088a4920f241c46751418b3e2b325b5c4250ccd1e4e2fd8792960718ac1174ae1a4762dac58149ff93fe2b824eec1c709d20c2c4ee51379b82017a76ad2cb1e0e0b92570c1c709d22fdc5704b6b89022daa56fced509322b7a2d6c3210c4e16b2897ca4123522992894cf0b15f52b7620b8adca2470304134499b92fe49cc286899a8b0f07042c3511f8bc6153c7ab81c905c509d61be82751dc14456320826884eb0f1c1be420584ea0812887c1f91195440e2cf815ea20316e44ef50eb8b7225c286dc4e10999396e23f8e5a9df300a40138ef90b6214f45198244a1b301f48d7441b883642c2816c32912493e662e2902d1f31431e73a90c6a1a3178c20c85a4a18f3cd413250218ab617148108f98a1830fe41fb865ea15b1714312859902b3155c0ac509d8b8a178c84ac41d0b49195632a8657217d136e26d8a0481d303a400b505da0ba26922ecc3230bb138a63088e28a12324ec26c8b2883273a6c08c81931e192dbe5b78b54a11f17f42fc8f93047e4c9a17bc2f70b8a41f61918325083a3f7a838c5b91635417626a89a288373bbc20d805683df08ac9b281ef264d3efe2e28f990b5e17d42214eb5864a04e2327c64f1f7e3ad27c5c5d1273a42cc931823f20b938ce312855721663e2c74c40ed9c6603b2221c4431f2717147c98fda98af0ffc32c437386e600b25ffc62705d23c1c32e408397fe315c0054045810601142a7505d8a1a0caa82ad1c70a9516ce2d885b30ab60f6a827cecf0cb9413609e819b033a1972822c5110269410e1ea85d50b5d3e4e7c98658a07319449a585ae886b0b8c2d84373886a0dca819cb9b166d40b62608658905b17144168c650bc617d49779326905b319429e882c97b741f45ed5021a6960f6c32f80a31f5940661e3845696db183c3068b6c9f7f01248104c658b8a4402561c31318c925862dc8a0a89a3486c26848979586225c0d8896091b716e44f54897912e2b0c48e4395872a029a435c8db10d537f68088fbf005640626dbcbfb11a9106e20d854e9b670c7418c8a409b6337f46db8db3074e36c26dbc3a5075236da810c64f010a025c6e950198ab63be2806cb0f0b7228121ecd12315a50dce1ec8372905b17d477c47fd905a1ff27e0c5b9115d2b0e0d481a7158533360908ccc91b7236c0d788969f7f0e648689011014a27a277cd2d90b5d2dee77c8b7a99fb063467e4fbb80564bba799c21b10d13c8e01483889b0b3bec1ab4d7d88061962696c5c31a592b768c68adc9af7139c7024d799af635e41d18d7c99ab007c1cd4c3f8b6216cc03886dc9603086c5804587839217321b6c58706d92b9e6c28cd51b5e30fc6d48dab1e6636822f5c5eb15ce3c8c5814f9f9efe410c8f249839306041c4d74eab814a3aaa45fc627117d)) (q (ReplayFast.packedGroup 6 0x28ba492c62706423b548524915879a4062484d31108b1241e6b383ed1add240e64c8c950746325a45fc471044608ba450c4a11c9121be0418c01074620d660b8cf3182e301462d4833a5ca47b471847d98106301c1d28c00882f13d420b42c985920092108caaf04210dc61b8934a8987130c28a47a38b5216ac9244487890e45ea0abce2702ad1d4627386070ea110567ef84150b491d4620c849d1f423eac88f45ad861216b20f0c21703c108963118603044a0b9236ec20103fa21ba1b9c027056a2ffa07ad00501ee03d436e837289b7136c50547278c4e3192385cb9d1ab51b868be93828d9b09042eb466d9efa26c22e9d39d0b6a174c97445e586ee2a72221c5f70bf6110a2ebc4e5026e19b2151c2a318ad17262e48cfd196117260c2818919ad16fe01591948a630af45b283028a1327744ff8dd2865f0834315855f065e05b427b9059055a2bb419183250a11148683e85a48a133a5449f909c866b0c94191918d0d0a17d49a3432f841a157c1978faf09ed0cbe2af820d0616141484482ad0c5605b457683110a120cd439385a50a4216ec19791768a43453c18582ad1fbe3cfc20a820f124601fc02590a31b0914268a7830b21120ab427481c72272011c2f885ef1f8625449a3802b1e7e090403e85c90d9a0e541ed45058abe13de105816c8887110c99344d185f2087a255c7151e4108362af820c882f13e44a54315893a3d22106c20d062a05340fa88cb029a07d48828a5d121229044ef8af314ae181c2df8a6119d608e44fe91a9120508361a1820c866b33ac9c185c3041608fc12a91911fbe16643d192671e1a266c19a43438c220c5e91a814c841b0c540a68a5d12120c5c67593830b86082c1068fdf15e6254452b801f241a14f218bc1f513650c5618a814d03ea232c0a681f5210a440418b8a6119d63e2c11c912e862f05340fa85be862b0534315831519d64e0c2e1820b041a0c2415683431fbe08fc4a88cf11d22007c0e0853d1e1a138450085091d86449a18ac14d03ea42140a681f5119605340fa8a61220247446bd878f0f063dea0a6c275029a24dc58d84ab115d0a0e23e905284af280c31385cd0cb243342858924829b05b4141814d04ae0c5418b93930ea22b8c2f29173114237ec1ba847109c6039c22d89071f3a3a6218bcb33241e45ac59043159d9a3b743c7879924221bac37e8713063237cc290893484af14140b68283029a105c2eb86e104ae138c18a8627062e189c193893f1fb625f4188823906021bfc37e87910e1a474471e8b2e862f2a8449f8fdb025a2a9c18883031c56474218acaab16662cac0d7831684af0534303841702da0c542688627064e30442e286431fb625f432c832904ae381c34244d1882e0534832862704ea0c9c2e28fdb05d60c4419482a7014e178c05e892d04c6134411c84711de90c560b684170c721c2c2dc8b33035e0c545958317897e2c8218ac14d257e06bc41a88330c5e441c8cb878f0f2e1e6407386eb0ed61c4c80490f9067a2c842388317062a3fc429884f722dd1c2e5518aab0c4e17147ed8659062213bc54f860f0eaa3fc4883878f028a1c2a370c16d122a24d449e86270b8a3f6c32c831109de24c431c860f08fa19ac8f08e1c8baf0c3c5cd86270bad14162dc828302da1b84766878f0dd61e6438986fd0c1637cc551931b111d0a0e0a682830a0a139c20b939311d61f643138a4717b222868b985e5211637ea3ecc14d05063c44282c4170b721f640b68505117e18bc3c786eb114122fe30788fb1641228647d907f116914161878aac888f44144f5428382da111c1418ecd096f1e64389878f0dfa1bac6f9444782da441437042839dd603ac447414d829a47644508283029a476420b816d088e382431385c50cb213bc25b8a9d161a06bc7f88b08896f474c8ed44478b72476448a8935127a24bc24486270b8a3f6c319919f0cb20c443c7879703fa07dc277912d0dfa1dac2968f6306010a0e0a691d902da3b742dc8ecd0f321c4c3c786fd0dd61b846f98a9a829b105c0b684b715d20a0c575844709b2137c5858eb7117e0c44238814c888f18e44978c191eee22fc2e884711272111c87b42839d9a1e64389878f0dfa1bac6f98ecd0f1a373c305892f1dd60a0c2208666896f105c13a84b70a0a22862f288a11bf603c476c860f161122864978dfb088a45ca282c5b90fb2228428288fb8c4e280c2e28c1112fd228680688a1140d1f663ec893d11f6189c501899c896f3b343c786eb096d2a6e8d58a9c8dc33b343cc87130f1e1bac48a8ef725c646a49cd82bb01621b82523c607085e418c54d4283a3520c64141499d8b8a25fe19390bf0cb1175e303938b18c9105e4bf899d082e05b431582f503fa4e4c5d485d713fb423c71989b38b7e29824cec97f133a105c532499da73625fa4cdcceb26ca42b24ccc23924f125fe4c0861102da263c317878f0dfa23ac789910692fb40849934783921203c452b45e59db217943c1497381622072481ca65155624f43088313274a39740a29106843b087436b443581420a2c21a48a79682229a472cc611131156e2ad904286df17ec1b748d98b8638d2451c30917ad0c1e26c830690bb02cc6f1482d86c238023d5c33711b11b1e26f885c8cdb133c8344587828639ba1c3c17d070d0f56271903b201109f62fb92c882db) (ReplayFast.packedGroup 6 0x37c248dc0c11ac216ac6af897b123526560608d61016e30b40618d6b017e341c4a2867d0e7e0f840548529081d25ee369902a928b01e448dcebb1a5103560a1814719f2035489548e38abe0542443cf37197d1ece0be817f0f5733e43d1d0dd197d1b8e0fc909a8cdb0804874901a89b719b426d89b103f2136c3d186e313620a643d58aef0c46221c9048fdd1b051eae26d87a30dc626c414c8f708f471e8c26d91d909a64bdc88288e28f47134c8ec830b1ece360226dc4db0cdb1e8c336878e8f47360458186328cdb1bac6c082bb03ea09d433646fb852a1bec18046e3a57a2a8a366c30d04d2098403f86cc89b7136c8ec84d3201d1b1647680eb10e514768178f290a39055e26e80eb20fe06a40ab46c38e8a28922e3c60514a108460778c6b215d05762ce8ad280af15348b4854709c215347da84e90422171c2cf80fd029a19042d188c1017e3c2c02b85dd0036007c134815d07b615546278c8318fa12cc59442118bba151c27486410a9a167c105821103ca3d72344d01d0261193e1d089b28c2f37d4344456f895e144a2aac97b13aa07e451c440d9eea0af2177c617058e1ecc72242d9836243ca16ad31f0e9d0b3e37591c8853b4dcc28b8546844302fc6f242178e261bcc3828df283b32fbc1628c2c81d315542e2859f01d215cc6ef8fb90bc503a674b8de70bc5023e73a840d13f203a40ec8217053a0f3476f805d012e006c167811d011e04545f8408f9cea10344fc80e903b2085c14e83cd00ba006c76f8097022a103407481d9042e39d44fc829d1dbe025c04d83cd00ba006c00f82cf023a023c75c8927016227743d18cdb19ba265488d408f879a023c08a83990f561e8c2ba8220859f39d420689f901d2076410b829d079a017400f801b1dbe026c04b8eb9124e02c414a800b18ee3274650824f1f6e265464f808f073215d44cd81150f550a76161864f05de0b544a2826f0462443436186c50cea1b8c14e8c410246002a10bc1d913f210340208ebb00ae193c04b82d9042e17c42fd9036842f076475d804100ae27e4206864f05b20b3c04b8115004e3f0c300856f229d076675c8927081a085c73a81a521620f341dd89ef03b2246a4f7d0b1079a03a44fc82c31cea27bc1378231221a1b0c36286750dc60a743d28dd6853b02c41278f4d034e0a724f7c3bb079a3ae449380e913f2103473a89ef15822ba46ba8dbb05aa048466e4ae9816201e433e89950e7e37b46da4ac19582375a4f7cd731b720b540908cda83b30bf4786859f041503a657480e90086015c06089ee81d32ba45bd8eed01823cd402f805701d20f2c6dd8123194103a65cd840d13f2193c16a894505de0764029802f1cea0eec074800b193e1c6465140e9880e048c620806301d219dc88b4b9b9b6a048c64e4b7b95d227be4f78d8f02461e946474ae9879a4ccc858805f00ba323c04b801b023a04546614ac185aa30ba4fcc40d042e0be24f7cd8f0242330a206ce75034a30ec05589ef1f6239b46cc8d951d66380c64991170cfa1cfc206805f00ba025c796440d877210346cb4217842e27e44f7c9ef1b36048c3d28c9293f33acc10b89f9034a025c70181150036168c02e49f9842e015c01f8c9302463b7c6cd49ef999a366a10bc597042d277666c811d1939266e0058c8f044231da4a2cd770246321a110c1d9128a08c411042178c6a085a4cac67d0e7e10323d5cc87023a330210bc2170b461eaa383c1790e0e05d24c9d203132a07e44f7491b9a8e35146108d430e3235223d5ce75034a42c44cd864e842f18d410b8e75034a3ae4493854f0a9a13842d190b10c9e468c7bf8bfd1b62247a177cd49024631da10bc21705e2086417747a398ee047465c42ef8c6a2b8c32742198b4642c210bc2f30c46085c01f8e931c1a03e404c802701ae0bba10bc63505e61eac4c98e750c9e0b5475c8927042e328c650800b193a14ac38c83a9193e0eec3d14217824631046bb80530432085c48d4927878e3b8248dc0310296018c0918dbb1b6a459c33b8673021236f407483bb1efd03a638d8db51b6236e481a835f01d11eae48d87ab03522b023d1c9dd124d193e327811d0242328a327cc490246337a219c4eb20124a7c62f84330c9d05660ac85991f5e18a437041598b32056407b805c82b316642af93830b8633ac9b2815909d611747798f69008630e20acc5f702b10dc657489f916e1057e105859f03ca19847b5815f0b8a170c5d6415f8f463dac0f2837109ca082c0af90fd0cbe2f7c62a8b7b24a90dc67b5820b02be3fdc1b8865e8f4713a47b581e50416057c87e856f1c2a0c2c72f92490f46197c884934a96f7026481f499993321dba3b4c76921f12d961008f969683026404b832a8b2b16740a840e181c21c8c33a8fb703f61652206c3a308192bae349872108d20fb49d1912095d327e45bd4ae3822e046400d8f46832f06540cb9178955f2abc6638cc917da1c646624add9aba364c1188d7e955f04846878c0d1a161c646864aada6b6231a555c53b2686436a54dc5df27112a5e703925490b73ccc42d45cf9efe0e7463485ce9377006c7914987930e041c4dd4a479cea448c02f4a4180be030c99d4a2f81323e524ffc28f26a638c24fecdff13bb06a40d38a9693670e741cd809b18b926763118636933743740b7497f873636a249fc9ef1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c1f98071000600040dc80ad1ac2003478e904b1ae2358c32385011aca0d9c28b900926520e2a0dcc46107da015434192830e4a12bc62985171ac906d603183ed00aa000c642807b0002060c055814b1cf206dc13586b71d221a5c0cc8cbf08d24bca0bfc003190a00c403183ed00aa147c03d80cf031205240bf8d6d0a8a341c0558b451f0639e435a824704d61a9409884af047614f44fa8d5e82ff000c64280cf07da01ec2308dc9095e145c6b2814798a61a347b0413b88d21e8a094c0010772017a085c3b91f0d04261e38acc81b305fc34d846501b21aca080c3b11ef103ee6ef8d6481f335c41398d6081b31c8434983910026042a06bc52b0a4a341c7098d6e81ab177c6b0407b80f635ac068c3cb0009032e07e80f901b2115a03dce7500f635940008de4817302bc773807680f730b4000805f079a0eec6b687191acd01e634f8128806700047658e6d1aca33e464281451e0e35bc00283a107920ee46b58907016614a406580099cea30b2002c00100bd000e749800192f600146b780bf1a0e030c6b5852907c60e5c054806308161cdc39a873b0cea1ae400181b900ee000401981091a523cd46b0829700f5000e0048c85017e341c00180970286051c03c4009818635ac0028d6f017e341c29483e3072e02a4018814b252201da001c4af0012034467c8003185a051c3d94003800a000c25780d1228a33e400481430172341c0a28c8501ae0402068c0090286000c04b939480131ecc05b8c2d018635ac0028d6f07c6000c1cb80a90a52060c0048d6305ba32fc0658d6501a213f43ae87630d2e1aec97e81b7190a048407d8d6c81a300146b7809b08d2118c48d8d6681974a448b34009800a35bc0618d6b001206e419c899a801300146b780c31ad60e5c8af4005800a02fc6838003012e02dc61680cb001235940618d6b016e30b40608d61000a000c05f8d0701aa0e5c8b386730cfa1a8c39f8d351ae204ec16e8f270b8232fc0688cf88277030c6b580b7185a00246b291670cf21ae40608d61000a000c05f8d0701aa17f42fc80a9012e2ecc6b183590672245c0da90371daa32fc0838904800b050c0048d65017e341c1cb80c31ad602a406080b71ac230b48b380050cf619f4334873f1a6a35c430b8d6306723d4207dc3c5216100260048e6d1ad9002605b8c2d000602fc68380970012050c065c147272a33e2004c009000602fc68380d5018635ac7b786bb0e7e03ec06583651bda359a07dc0c31ad6002405f8d07000603547b786b50cea02dc61680a900ed03560c0817f1ac60b7465f40cb816e30b400185f90bfe02545d98033006234a464280d71c8d002605f8d07000617f42fc80971766048481b8cbe800b000c2fc85ff01322ecc123824b03e2357a001c0031ada00241cb80c31ad602a404b80b7017e30b4683852b000a359406581430296051c6428cf901aa04ec6b484af07be12ac8a140cb816e30b40618d6b000a35940018d6d017e341c29583970152459c33e873f08250016002857d1acd00160618d6b07c202fc68380b7185a000c6b68009072e025c6f687390e6e1c943978675222e321406580050722119444340cb816e30b405f8d07222e3214054809700ee0edc0a18147095e01e609d8cf8800700241b68d67016e30b403c8d65079a030c6b580c11ac20e5c0018d711a6a1cdc33a8944800701540618d6b07c2032c6b180030b81032e05f8d07018235840318397018635ac05482710302198a001c035018635ac1af83e100aa0e5c25780cb19f2131c6b491430e621c6c00188e306f5032e01a80bf1a0e03046b083970152051c75083870e3e09c406580cf0876358c6428617007e03ea03cc0c11ac202dc61680c31ad60db46b383e1072e02a41f28d291dce01e21f2c3c5016e30b41b68d6700120e5c001857102a1000e05f8d07018635ac1f083970152025c4bb8f3d0a3e12bc20587370d4a1cbc33a83b722ca445c0018d69190a131c06a8f0919f232bc09843b78152025c88b807722ca0f921b6c00901362ecc1db836d1efd00260048d6f018635ac29487b2801335bc0048d67016e30b43d9806300aa030c6b5839710ba14640618d6b07c60e5c0608d6104da357c4ca87390e6e1c9439785ab1ad20d8c99c846b07a611a467c84af028232fa28ccd711336018c02a80c31ad60f8c1cb80a904e6387c39a872d1c1606343d540099ade002428c8d6901823584139826d1ae216ac6af4519818635ac1f189950e6e1cbc33a8519133703046b04519818635ac13882731ac635c405b8c2d0a32450c8b384af0966050c6018cf8932b0e5c0618d6b0152102a004c00912f702dc616491b9f9a35b2004c0090f6702fc6834519802a3592004c063018635ac6b783e30a321c5408480090f660f446b447b3877637e228cc397018635ac0548f20872f030c6b5809b07420e5c6b683a9074e35947728d6687cb321406a8d68872f14641d0803b1ae2030c6b583e50a320e84054809b012e37e46b4839700d200a400f8059018202dc08a8d071ac230b465f894504e601440bf8e9e8a33030c6b580a91ace030405b80bf00aa0f846b08c2d1a0e018c4a286750a3235c413987b30d0114660608d6100aa030c6b583e1017e341c05b8c2d00c6251433986c91ac619f439f8715015226546b7891b1ad2459425785190a3e) (q (ReplayFast.packedGroup 6 0x846b680851aca11146b7807b000201d46b88df50d7e30b40368c15019e33e203ac003190a02146b280391ade068c000807507ee40bc6af81a504f201dc798806d00d633e40b78a8f185a1edc75040779abe000c6428001176635841e58e971a52076c36d8c2d00ee1082042cddf00eb004c61680211ada35ac29580b31ade000c642803100ea359c0428d65011a45d2042c3c7001101d6000806b0d7e35c40d180051ad21004053826b050a358470f873d105a1d846b285bd06ca0ec47c440319ada0e841d483a71aca3de46b34021879a0084004c013001100b63cd86c90dbd00866b783cd00024cb2009c003190a052c009400d8156002686a8c2c800b000c64280050012341c0108c2d0296004c1d98021185a00246838003190a052c009800d000900860048d0700f600b46b580b300620ff40104031800a01d4018800517663c2c5c3830d010a14cc3214085970e091c785803d005a35ac1f080550062002468380b300060a0467c82e100ca05f427285150346358c17f8d5f0b5609646b88d6104fe1b9a018c0091a0e00b46b580b300f600866b781830a52008401881b68043001403a86b3010a01ec0108d650d6e1c946b780091a0e0014001825d02762bac019c033197d02160108d6507420e8c6fc8d6680ef3c2c89c8b86805b0024683800507660032004c00900060014642802d19f20524024cfb1002500b603180050006321403d8049197e03340728d6f031a00b4747826b00ee359c48384691d1202b489a8d6080ef0ecc002402d800a012465f80e51ade000c64280cd0042359403d8d6b005a01d60878d66805b0e8c1f0912108d21a743958f8c804300140018c85004230b4016801302960754683404981b63c0a016c00502fe0fcc1de8172804300141e18049000239fc7d983671f5e0e12002c003000a30b401e8075004235941d880b8804302140a1807506d20fec0168cf9004235bc0c48003190a033c6b6807b1ec21a2c351868880eb0014616803d000239fc0108d6f1ada359c2308003190a00b467c80cf00f6050c0a38d65025e35ac03b8108804300146168b87000a30b401e80751aca001461680011cfe050c0108d0702d602ba010c003190a35b40168cf9019e01ec7b0868f02fa13fc6b5802103420222057c30d1766190a03ac005185a00045d98fb324320e347e5402d800a30b400080751ade00b40a18fbd22c500b60168d6b1ada01d46b783fd098e433c6b28003190a01ec0578cbf019a3d843458721267e06d2057c075015e35ba046c71b0e7237b203ac02d1ad600146168d6d00f6149403a808502b6341c0c180b3036e1aec39f80770f3902160028f0b185901d60028031185900b60028c2d005a00c60a18f0a805b01d42648005185a00c401681351e1500b60008005185a3a440168e7f003604e2016c075000a30b40188d6f1ada01c40ad81371a0e060c042826b007a2e1c0168247047e075c79f8d5f047a4adc0c740858a4e000c642807b06ba0d9c1b48d651ace11141d28461011901d60028c2d006235bc1f98d6d0006321403d932b219e37841ed815b1aca359c1ae8d07088a0e942bf4031898e06740ef80291ba500166b68003190a00c40028d070156052c03a80131ade021467c84c70a2e359422280af197e207428f8280815f131c0a04085800a341c03a8d6f000632140a580131ada02240d080210d1e06e2010c6b70041001600283691bb600141fd8d6d000632146b580130286052467c8191197e02148648d6e810b02bc1f184630109001600283a10796359c6b68003190a01ec6b58013015e050c0a48cf9032232fc12782131ade14940f5424f80f6147c0f58d6f098e458c014934a83d70f845758f208323064499a8def01b64dfc2a34075800632146b6807b0156060c0a58527002606dc09786b71aca1c946298074819334a41278d610bc2004a05cc3672226378203bc3a70192359a009cd6b015e000c642803100f601dc6b680b91aca0ea422291670e3e19dc00981ea817302e4125c00120c102e603b8d6d1ad6000c64280311ace0e9c1f080b884770f8412540779ad602bc0018c85006208ec6b383b91bf235a41ef80770ce619f438a873f081e0b740ea915d1a0e14a46b742dd8a3e0ee46fc8d691ad601ec6b29143095e0b746b784f111510b767bf84010666145211dcd6b0006321401883e104763594125c3a3017108ee00083c51cc505fe1d68df882e7003441f8d06810b018c0018c8500f60004066818d1d124bcc1358695181219d488b8d06801b359c1f98001176605cc1e4932f084235bc0068c2d007a021489c8f0a82e7359c0d28cf907e6000c00083c9265e10846b7853f02fe30b401e81731cfd06e60018c85028a033c03d8d6d1ec204bc6b2402180023a441f980211ac23c74142878a8043000c64280cf02fa1a9c09884af00023a440c78d71004206d66f08d66804305f4032805507de00820c7c07b050e0a4c6b0804f1ac504be1b3804307824472044c003197e3214067807b1bbe35947b0868b0d264df403ad13b1acd013e0588f2a801b0fcc28f8071000632140008031036a341c2a28191181209ac0068089031e06346b18cbf051604bc82580db1abe3584125804f278e01d2027cd5f1ada000c33b86730e4a1b4c6298d6506ce145c80493292056013c694400d9ada) (ReplayFast.packedGroup 6 0x27c21a4199861a43620a2c0a3028906460028fa2831f0014258418d89ae28fa0c2c18526f105fe01f841a82f7143432a41738bea40e20b5c30b1b09056e2f787928293133c51a4147861a20a20a2c0a516cd00d601a823a828303ac26e9230827b185421283190e9e19c482f87b10ac24bfa09dd333226d04e60758c6e826f0c644cc413581122b4a097c70f1c9904a69618a86821f136c1a78b0c821b0c242cf803082170bc42d6410986520a9a080cba11cb2039c095858081f707d40a640f9993218d465540f386221342002c005221101b6460820d2175001683b8507000a01b40e0920503924694053406da232107c0028fa70a0e1b62002c0050a0e429427080a50136028c079911907e643041fc806d117503ce051809b014a141c27081c711760fcc15185470bee2aac00d83cd00b1001628384e101e6129407c84cb07ae138428380f3094a03e426590770612190c2f6865d000a412445692050b560aac88c80bd04c903e62fb84371d6a1972079c4e126aa17c470240e58a1e0ffc5fd40df96f207f44e440dd9f5e1e1c43d40db880235f206ccde9069245e206bc30b086503561bf84e71f22127402580ca81a3044c74d8356819f0a4485c40c9842e18ea05cc59d220502be2ee865e815b086c4d540aba04e08aa046c50d064e3f52044c089008209d2044c59f00b902162a1853700ae178a040c9e512da08044c4407ba44e275c0fc8a3a801b1b740064077a0f622740d7899280eb3a6c82740719da2499406e406d9f1e14242fb839480a34354383404983660cfc985403d8436000201cc4fb157500ce03780710b6900c69848a46802f06540e640139e6e045406f845a801b22040fc8876801313a40a64007a60a1d52002c50720920a4c32e4003a75e0ae456d40018002092c00083bb000632146b280d11ad6001c6b6844507522b2c6b280051ad203446b580071ada0ea40018c850072111486984af000210c406b8ad0800f04a4000c0071a0e3e946b380071a0e000465f800908d211946b78d6d1ea6050c73a8049185900260028d691ace0d8c1f3800927661a52004c0051ad2359c65f800926720e841b183e7000632140668055000e341c034807b00022ecc979810d22422f849d3817b058635bc67c8d631e7634a401b83d10e62005c0eb81db1abe408c8518ec30cc20d2c1a2850f027a3a1c1344009800a35a41b183e727661c8a003c007001a0022003c007001a35ac29480b3000a35a41f48003190a0e840098d670062359401c836108161ce41dc871b266235b2018c0130762359a009c3a1000a35a41b18007001a35ac29480b307d2102c39c80330e4a407a006c0130792004c00381830006321403d803d0062014461691171f0a19dc33a84f10d2e003497e8d67197e0fd40cc810a80a345240094031800a35a46ef8d6506c2000c642800707d2014461680311ace0204006403180022ecc018405186c2445c94683d280633dcc00f8f6d1cfe3c7c95c400d806200146b4800707d2060c0348055001a1a0201ec0051ad2377c6b28361000e000c6428cf90966310c355873308d5008602880f2802735b46ef8d65000a35a40018c85000e01b467c80750026008401e4075800a35a46ef8d65000e000c642844506c201ec1d083b50afe359a01ecddf1aca001c6b68003190a1114293807b00ea1d3403b83a1007a126a03bcd6d000632140028d69000e377c6b2806d19f20fa41b0801300ee140c3ad80818e5e0f4a03bc19909de00145d98461204a359c1fa8f73073a0dac2ac8a4d08a901d60028d691bbe359400383e906c21c541e9406d819e0514259867f00a344446214033800e000c230813b08d200cc6b6403d876a0f246b384611ad900c62f085db01f100862578140800f00146b4800707ce359c1ef8d6b07d635c41da803a8027000c6428d6d088a01ec65f80cd21aa30546164007804235bc0038013006235aa009c0fb00ea35c40108d6d000e0e841d2803b1acd001e03a8d7100da358c01e8007002609c46b085e1000632146b780751ae200040368d63007a001c00982771e52067467c8145019e068465f8181004235b403d8d6b0a5613fc06c8d650202359a003c0211ada35bc0018c8500a2001c02a8cbf1ace04046b28445010900f605980b100ed004e6b780751ae210140368d63030200846b680051ad201a40018c8500021a1c39686690d66004c616806b007a02240a18145010233e4123819d014e0a1c1508d60811306040028d6900d21cb4359807b009e3dbc03bcd610bbe35aa009c1810006321403d814b0026013c06a407580ee30b40098003190a052c05580751aca01b46b1827f030235bc0028d6900d20eac6b380550d0219d474b80c91f8901de03a8d6500da358c13f80211ada35bc0008bb30202359c02a80771ad60fdc96b8beb07820c3429a842080ef06040028d6900d201ec00080b30a5639e40a18fca80eb00846b68003190a01ec222807500a2001c65f8c15185a01dc042c0051ad20d840018c85007201ec1bc87170e3a1c5434883d301e612bc0a18145234633e203ac0051ad201a40368d63030209fc0018c8500ea01dc61680ab17921a0203bc3a121a901d60108d6d00da358c03a80b3015635ac8628c2c80eb00146b48069030209fc1b08003190a111401c86830e360de2036c003190a))) (q (q (ReplayFast.packedGroup 6 0x1e0c2c490bb043608ca04eccad19ca04746934087a0f600344f287ed113901c623c847f1619011607e8e751dde1c1a014ce751dde3b4c1038174804b3924007807110e2009424189970b36035c2d0847f00520cfc02280871af621c48b686e91352269c2a98f411345021e47889c3139a272c07582bd0852154c7ad404580e2003c43880250906265c23f89a520ca1d42012c029010e01c406885a10f02009404e84e7008a2bea04ec09d010e009407f80e710e2003c72489810fda0af44e186e908521bd43a4874b1c6e2f9c277831122f22742068d0b1010f0094184809d0052034404e8871001e045c04e807110e239240758c4b010e31b40d48987259e10c2043ce4900e221c404e80eb201226140d28e56804b0274038802910e2003c7248219010e046407582e10b2616844c58997004a462208cce49001e00a4038809d0432021c4388117820e03ac6254087a4ca045c0898879010e116a07fc0710c06138c702409d805223aa038c00f1c9200a4038809d10e22b5c83687470de6075c15e40d19c92045c08980d110f1027643881d701fa23b44c181251896069408b811910f2006c04e407190e201c40074029801e21c40148071890606d2014c029260201c206bc6190c3a262a038c0290b2621c40078e49130226a44cf80ef054206ca014c30b10e2003c724802924ca3b44038929f09a6479c4cf402985fe04cc01480d71f5e03fa099c9a7041625c41008cba81ff21c407f9319133d035e2cb89a9067e21c40078e4901ae267c07782a10369035e7d780f701ad00a6724813305fe0c2c1998fa9004e006c0148b851e8a33842d1858a8267045c0c98132867f39244c04133803604ca17fc871001e392417f4105820e04140408d031d2604741704333814a003c724833706920d441998f3920650cce089814310e2082c17f8cbb19be332c138842d1cea2fca17fc10713010bbe2e68e3085c3082c6258c81020e0202007c00f13410afe84190fe801f165c00742919aaa353c1d18d5884970a44105400f8b46003a068c11701a2006c5d5421783fa22ba005c00b042e092c105907b10d2320463d8c790e3231fa125c20b18022fd46038083106a1c6400642178016082c10b8c71190231fc5fa8c7918f61c6442d4217a0f6279410d8c0e83930d346ee400f9c9207244448b1d0c36086c007821704962b3477090b11d0a0afa125c88913fe0c74467400f8392003c4308acd01ce03c412588b6804b0e6c730802484973b8486a805f13663a1422d8097017e372c43741c9959a2c740078e490392092c10d8ee100be26cc5718e85013202fc1168d790246047c65a424b81d6242a0e4cb1d1c92072456693331dc2435402f90b1261226cc5718e85013202fc116824b057e086c1188a71092a320215fcc8b191a0ea464441c9963a003c72481c91216086c15f81f911fe0b76184803083932b3477090d500be42c402e89b31d0a025c0e4801b10de4dfc52042d79dc242c422f400f801e165c58e426583fa0992007c5a3001d04ee73a8f4b04d1003e007813a851f16741c1413b8aea2b341cd82d709d613a444f830b1c924ccc77090d5006204ec02f805d2612030c147801d1af2086c3308c3513c50b5e1858ec4855709a40208be4854700f44de42a1820e0e3c241864f19c63b4465340a5855618dc2fb85a3014a0a84151889e814b168c05290b119350ae62dc922e855737a47248fb904423794733835885474ccc22d84571d4a416a042c6031c0a43c415680848543168c999805f1482072482d422396e62d644b48b07084a137c23a906a82d325a40788b58814b05a40528fe5162203bc45841698c6e039c2fb845908b619040b440a585423f9472482dd014a088c16b89ae844718dc07385f7054505a67dc822106b5029631b80e70bee0a8c052814305ba0a847f28e490572000410d86c4814b3f9472482b9014a05a41508001043623aa0b4c2dd054218dc07385f71fca39241858223253e2c3427c811b0002086c439898308fe0aaa052c2dd054218dc07385f71bd205a4111929f161a26dc461847f014905a616e82a10c6e039c2fb8fe51bd239244a488f708b2086c320800102370a3c8a88352814b3f946f48e49043600046e2828f045a08ac8a880990142029400e802700560d647a783531bca146c1cf8deb023646ec0b48ae685bb0a847f28e4901de21c416bc21b00020ae63328dc5045600740138c3e85571b3c6d742a181ce18dc2fb82a10547249c22d42a19c92295c2ce85a31c9203bc1c188890b3a168c7248a4b14be11d41bb8da0852703c448842919cea01044a8428596e20c6455a42778bc2098a135c089041509960fc8a1e84c312045b8425d89e2256a12cc5cd014e196c14285e2849f065c9b0424b955e3444665811d192108f646f88671602222a11dce3b0636439c11882ee81f342c407c421186ee084210bc7af0579032e065845e8427084c43d40858a820212109c21309ce127c5204213842613a41868ec4842721c444c81fd0abe0e0c63080fd04264c2463c42138b2e226463087690b1107ae0fe82c105ae1b0c37841df9bb20bb431d829503ea1c1497d826083af03bc36241cda1760e841bb81c191ca03ac49741b98b720bb20dac5a3132d06868f881a0836716844cb404f8302013a0d0c5b916c9056e2fa815a813f) (ReplayFast.packedGroup 6 0x46418283190dfa1c3419d92e302c20a6440381b10f7905863f98e430f750466032806702322032099c0dd0ff60194033813282af1bf47fa4133a31607e43f54119a5c21fe207cc0f90b8a479207cc11901f203740998e7517f104ce926861f0c0616ac71881a309864dba08cc0f90c3e037430181190b56479471884c526dd046607c81330502187c301806300ce45e48f292f103360cac89f8c31059a169c30040f981ba180c07c811902aa0374032806900ce33ec14585c513d1055630f8fda8267180c08cc16102c6190a07cc61f0c0601a4031806718662f8c07c91791c6213142d4828c81f3187c031806900ce30cc5f1860326de0a2c0cd84c50b8a3eb206ec0dd1f5e2084413806500d204cc7e940e392be046407c84e901c60554030806500d220047fa8ffb0e06039c3ab9013229a20142fb8fe7200e13bc063880c82ab0194033918b040207e404487f48233127c07180f981f2018c03387bd1fea1c040b8825301121f2a071c06500ce1ffc8c581f90fdd027e071809f0006128c24f81190616071c27480508233046403280630fae03b63e0882501da33d208cc0e3013e000c24f87c30fb603ac7fd410180ca018c67a409f813e202c03180671fea1c040b8825302ad027e0718d7b1076027c3818ff4813f027c3f2806500c61ac467a409f82aa038c95985ef02320c4427481c70616018415693471ff60404073809f13ee029a0abc08910a905563fb880b01c6171c42a81fb00ca019c8c541199fea1bfc7128119101648cc3fb411981c6071c78640e381c604640aa87cd0232038c0aa884b02ae20ec0c981a90f121f920c9c0e3023205544258069051221120abc0ef09161d0a0aac8270f82000c0998157094205520abc0690266370c0018063094e1e240ab87dc830b0c2c2758ec482ab01940348fd31b8620da08cc0e310a21f1c42481550616046426c87e282ab21247b388410852019403484d3097604ce3ac81258e0a3fd208cc06500c648743f141178bba0d62082c4dd0fad038e415883101c6041408b806500c6019c7fa87010e0605c43588253028216743e541179fea1bfc71292330fa10416301914681c7180c8a380e30fa60c249c587db0f7203e68d88e391fe9038e03280e309c646ec3de8fe10281038e26e806500c6055407580f10f850376272900e81b3205440c8005102d01260d8900a800f0cbc02480dd01c6136c06c8a43248a1e3c07c832f153a109400387850ac6158417640f980920cbc55140dd865e012410691051f5e27aa06cc32f00922a7a06bc485020e2b0a024c04901ae03648e8878d0dea1e3c2a9860d041a050c88280dd1f5e277a06ec6fd0626371c98e930f0f0a38a40ee84290d52061206bc0d701b32c6452c8313218622a206bc60f0c5e1e3c024820d02b229845978a2301b901260248b030c661e3c3a084db14ae296470b85650ed9012658186330f1e1e3437a87970ed61e643898049041a0c3437e86eb057607d48eb40498dd6441450589df140a184462c8049261e43e43be40498dfa0c4c9878cef1b8e012410e833a81a30c3427286cd008e175a065c035041d008e00c8022814b0be4451409d9e0a09a201ac02b0069008e0118baf00e100d62ae8034810f083c0f48035848200d2038c20f04cd00d62d88e810b6900a644b886a804f006c0138ef0804b361c6cb83391a2d003e04b8099012a0ac420e8c5480172e4c32140038b2e16740128e7504962bec00780d70006002c0388e4915c6168c02e90b1266645a400d82e102d61622012c00f01ae000c00580711c922b8c73a80250b46036c2ce90b1261245a42ca8afb071e0b8468f8ce2804b167400780d70006002c0388e4915c639d41258afb004a041c65d889d178601ea012ce7504962bec00780d70006002c0388e4915c600944f285a301b632ec858805f22d235544bb84690139002e2d18e49001e2b8c73a800301ae009419b8ee100ba42c49848e852266227c44c801d045635e40058afb0b3a3f0400680d11aaa353c61381430069002e8b48e85266639d407c8c451ab23644692814b0f4d000e001892721ae317c18584eb0051000e0018e752612010479a85a117ca249c06540038016035c012800f1c92000c493808704320f5446a845b0bf649942b98217197a357423280db1aad021e493800300160f54724821908be116c32085fb24ca15cc06b8025001e02947248e751d72036c06c81fd010e0dc41348c4d06a203ac04e847f12b9036662380eb01b2356c6ab8d5d18521c646a840db877644ca06cc94d09f2097203ac5270e15000e49380a5001645e41a3800f1c92187c03a802523ca199430180031cea0f54826834101b209a42d18e752162116c2fd857302a21f6483d885f09062b7465d84691aa9000e06d85830005002e06b8e49022e138c2898a53020a002c4ff82270b363aa2082c0d7022e138c7038f4a8017180c0528117001e035c2718e070392294c2898df709a619047248ecf004a04641ab906f209a3cbc8c684011cea3a4c02f8de50276166c2d0800b020a003411e8bf503722162082c087020a047c0918cb2820b041465d411981ae045c27180a521da144a08bc0d7022e10bc70389271d26117a08bc91505ad03fe18584e91d89035e2d18e850b4629048b4805f26661904270854d06ae170467840d1988e)) (q (ReplayFast.packedGroup 6 0x39604485a4807300e45634095861a139487191930bde411c32c406b81ca025403582b3153639dc98180f882032a6c07cc61f01820962072c06b0c8a487c07280dd01f2157c1058597012a0e847cf8101024a21d424189b8824b049424185671561049644988c505320e3c69841018c8a03741d0859700d6487c07280f91f3e157c10580951a6604940808d54824b01ac2af86450416487c69980dd0742165c07280f91f3e025431a8d3902030e3c4dc8299156103e603580f9020221fc31a864500d602544f6921f0abe082c06e8211142a44f424f8cff0362289a080c64500d603e404a89ed243e157c10580dd074221fc1088a1522d2249c8588c5118be24ca07cc64501ba0e845a340e58b2e02540358abd1456159c4e34095812a065c1928e310bba04ca04ac06b02820254094926f0c06039407c8bdd0c3e487c092855f0416000c0a787890201053e826877309da24cc2298bf481cb025409480f901ca0fdc092814f06b5025607c81250136025494c80c3029f049430f830b209a19142cb80dd07423e7c86a8927216221bc4994141824a187c8c78129012a107c158813301f2416c969865720a904ce001863506b104a67d3906f05dd049689e80028237046c0d481a71571046e44981af11a104660cd819d22f1021607c808480d701ac32280dd07424ccc62a4105a1aa0aaa035c1050c8a03742af80f905e60e84035806f8bb64792035ca97011a01bc035905904ed04166f481050bb638c48f281a30ef1041632280dd07423154157805e8203191406e83a10abe0e0c2cb8f9f162e2c2c8708b2681f318d400140af85e20c8405740f3893e000a071c2c10c721bbc3ba91cc81bb2cac06e80e302a203b62d18b2881cb466c7d3917881c7167c2ce8af881bb18ac06e80e301ca164457b860d01da265c8e8878d0dea0244527821b01e60b1a076c0e30b222bdc30689fb0c5e39444cb40e581ba167c071cb2501220cba06ecacf01ba038c0fa82751649038e15d86f30f32038c169862e81c70aec379879901ba1d540748b5e81bb2a8406e80070c4e0c9c6088fdb12fa0c4449682390df6315206ec2d10c5e1e3c37582bb03ea053420c8c55243e1dfc89c40d9962e22ac8f38b0a815f187c32e837310663b52039cd2b00e6093469740ad8c4e187c17c8062813f143c2888e2280c703a431286270236000430f8063043e0196105816d015a2ce2031c0630bda451c032406796722a2c771898c80cb018c00286250c4e046c000835306aa187c03281291516263453b81fd27160362032c005018a06943138625065e01945398911179a3fc423e934f09de29a432f914501ca0a1c604406386a60d5483782a900c501965bf89cb04362a0a031c06306a613bc05740638c3e019c4d586250c4e187c08d800106aa069410f806300ca086c04f40d994d6031c07788b2818f419c160409f8c3e019c034c62714c5019e1aa81a50c4a189c08d821f0c3e018c032800100ce086c0348f591fe101a61aa81a50c4a189c08d821f0c3e018c03280670002086c52e406786aa1894313821f034a187c03189a520ba3fc2032c61f0c4e189459c832f00ce01944e684bf138d019e54284bf14fd0196312861f16720194518937515fe167c5bf4065897e11f454c8a2a80c7046c0318065167226fc510910f14e901960008067065e01944d0821b14e21354989914080cf29dc01e89c080cb0a8c539406396c229bc01e89b880c3018c03081570f1e18bc307806500ce1fc404f884280c7018c0348060813f07f48c540698b224744417406382ae1e3a030c0e300d201843de806900c20224404813300ca018c0d380eb029e1abc71287e9058101a6418859d00d208040fc87f480d320c404f859700c2082c418806900c6019c41780c7183a309482b8c1b0b5630ac2bc8c230b464042063c06101ba3afa04fc59d1061018606e87d700c2036404f80c71092046440a40c7813e01840328063018e205c40984f1085242d40d487be818f03b4030883100ca01a403180c7108210a418381a70f8d031e26c806500d23f5c0d786ad0d6238b43888fe30971018606c80dd01f2018406387df09ae1f6a063c4d909be20e2030c061106203b430f80f909a6127c06384ef01b220c406e806500d23fd47fd870301ce1d5c5c58423097a04043ef40f9906203b430f80d901ba0184032806901f2139c24f80c709de04943ac84b90fbe3fec080c0eb0f8903e67f080d901ba0194031810101f21f7c67a88388203037404f806500c61f5467a881081f30374032806301f2054c08081a70f8503e63ed87b901de1d0c23c87dc81db03e406e87e7013e206406c884d00ca01a4031884708520c1c0d387ce81b303740768ffb01b21f6c07787b881b3037407c80d901da1f9c7fd80e71fea1bf400287e31062187c80484710f72041474540ed81f220c40a080ed02c2214c80980e71ff505867fd800501d61f1a076c14100ca018c0b0800501da2c320b0c0f900ca018c076883c828303e406c81199fc23f5a06cc4af01ba027c03280d902321f5207cc0e301f2019403381331fae1ab47568304826703743eb41199fea1c0c35881410f7d03e604f880f00ca019c18c83050dfe389406e87d721ea02243e590f90fe6091c41885a30425038e04f880e81bb20c404f80e3026603e406e806500ce) (ReplayFast.packedGroup 6 0x1cc106812f0f1e1bac04f90f9133d027e039820d025e1e3c375807d15e6027c87c88f4813f01cc106862b01d201f40048fdb18220c9c04f83292129027e306820d025e1e6438980231fb63154188829506760c7c473408d821e257203ec591006616640a8804700e6136c03e812f0f1e1dc43a0808d01760ddc04f8448817700cc09787990e261e5c3b5804700e6008c5868a9d20a624ba04fc5e901f615aa046c07d025e1e6438987970ed616640a8808d004600cc0238073161a2a748298942811b00cc2cc8151008e136c85480f10119025607d82ba811b01cc49b407d80e600cc106807d14d22a0c14991d480fb01cc019859902a2011c07d91e880e701cc01180090b8a3f6c32c8f9305162334011803300e6001c07480090b8a3f6c7c9828b19d62d0c31787970ed61e3c3758659034640c462a840713e213bc26d84e511ae0e34296809e80e70024019807300fa3f6c1948c110b8a0c9c27282eb012a029c0cc810880fb00247ed8311064e04bc3c786fd00464bec4be40738066136c0a9803301d200247ed83290622171432c8327025e1e5c3b584db201a17144f483fd004603a42778515098e2584244852d0a5e101c0d28c55052a3bf4896816f11b6039c8f78ab4808f1234249403380e60024046812f0f1e00cc1938a030012463c04484e9061a051c89c90890efe06fc053804700fa1c22046d18f000a008c2e28fdb0cb216cc2868b410a3900ce002803310461ff43b64033864e280c004918f00e613a40028fed037e029c0468c550e4e02ec31f803280e70534039826a815b0534052c1f51dfe04ba039c00500123f6c8c78c110b8a1964286817b119a02648174069a61e40041028c58801301a40048073000a189c3228089014a123423b80dd09ae02b40689105140d034623b8a1f14e641c492c40ad80d200240528477011201cc31385ed227208344a78a7301e239ea052c06900e618242f680a5227205340fa8f1a814b02240348627015a02948f48a5e814b189c039800500d202b48f49101014902b60448069001201cc0028609015a47ec7e08fd8815b2bf426b921e814b0bb48f48f64813b1d2437a8f41020e0b2c2bb846e8013022403980050c3e189c312800916722d2c5358b5521ca26d2004c00900e6189c10684e90bda0e34304862f0f1e1bac93540098c4e01cc00285ed15fa29a4465925903ea4034004838d029901ce0398069004602743138a9d000e03a453485f5264e08e462c409d8c4e01a40038073013a03a40118425015a2ad204ec4db00e601a43138007013a029407480ad8c4e17d4993823918b2297a052c62700464a2c01185ed0dd61d0422580f101d22aec48c84e5071a264c15d409d81d2109c01186090c621e3c3a0875308962cb455284270c4e17d42e285af079e12d46e184f314e501a607480690c3e2cd2034c069013a187c4d5409d8c3e189459c90e5013a1094589409d8c3e2c7a034c61f00d101ce30f822e80e3168c8b440638b0a4552007c00f0c4a17442db8f0f2166176403140678af20002032cd2b00e6092461b400f813a01c407480230b4a024400781ef014a087c774800100ca019a052cc11012240f419a409d86920d340568fda80e317148aa8e3123ca41bc191903d00c73f1c62a40238112027401181bd064a3c3427b4023804613da019c175217a05e2011c09d061600cc0688063064601c42fa91930ca616bc011853d1d220fcc152801f00fa2f946914071812202740688063028a0c2c019862b006a01c405240d1813a03440e1906f032d018e04e803300c6062c08882a50baa156c32d81730cbd018e048862b05f20274185835300c605b2068c09d0316034404d81978b9a3f7a0c9d14f02d9062e185908880e3006403840d1854a027431580d0813b01840a68033013a416417b409f913a0aea031c30906960d4482c80631e1d02768b8809d21661764312803311b102765e89170806703a4019809d03160f7404f865103ce053204fc0330316419404f80e9000a4554197819308e2470480a83bf18a9064e0c580e922aa0cbc5a883dd000a07cc0749155065e02740029215006603a48aa832f16a218b43cb876b0316419404f84ef1c9614b20c5c09d01d200140a681f501220cbc5a888d71e3503461858be8813b0c2c315809d01a2070c5e78dc081a30274185909300661444287862b231a029c1938aec813b0c2c849809f006703a4019818b032613dc0e1809721320c2c152807d013a03420c9c18b21324634633865f0bee41142e6418b87ae09f417540339d6217d4074814d0c5600cc85985c50db24c9c1918521207d060630c8b6a82e324d420b893c82d314448e54109a19a04242f141619f5e05820b2c1690445024e9848d54809f0604138804f0d72024a0b1c3270c4e029c34288e9260505862cf827502af3aa4020820882a73b5c097c12f0c5e183c7668b20825f04bc0a98632825f04bc317860d0c1e18cc766809115c216645b9412f8c66055c923862f0c123f6c1888c110c1a183c2cf8599125a26fc5b68ab718aa07f40b2812e82af18cc766849682a7189c8c780890c5611c42e288fb18223f6c12b8dd519e2412c2d2820b00123b1a030c20b029900b6030802c829f01840dd414180c239e2099c0610315024e030809282530184340412580c239a207cc0610855)))) (q (q (q (ReplayFast.packedGroup 6 0x2a82028cb23010a07d415d86eb0e1a014415d86eb0e1a1bcc3cc86e91b9e04bc02280e916561d94971852721f502160a6808505761bac386805192b206bc71086ed16560c4418980511fb502160a680df12b202140748b2a810b06bc16a8b6280a3189c5404033a73625d2015c02b1652008c595860b062d00ae0158051006500ae028802b05e222842ce80631156021401780eb2162013a042c51302e223bc4aa81fd261234fa031c2f1124a018c05740518056405c0178003093e11c4178859d00a2234c45c8e1110c5014607e82b7009f036c4938eb912050116106834314f900ae022802b165101160a681f51196296a015c003008a127c015802f08e2013c4a58b3f0b3a07b41bb8b5e809f000c022802b08e2013c02888630b3a1b1c4698201042501460278003005600bc238805080db07f410840518b3a0142027c003008a127c238894114ce22e42c3804e80a303bc21291b123ce1bc444687451ce10116001847100da01140288b2b00d602142ce88d2810b2cac03580850b3a29f2042cb2b00d61fb403ec59d12a901b6015802f16ba252c75188c4808b01b402288ab01d624ca022c8ab000611c403e890d020e011415e407d9cb642343b3406d800611c4028c95314f62344075804fa0fe041c022c6f10d42049a015c0030942128c26d80d8802b0c7437f87050f221bdc3da8ff3035a2d7a005ceb9002a002c2f140158c0a18fc00a804104163f0c0f290c6802b013c1e6804500a2039c01580150c06181c460822f0c0639d457282fc80a300ac00586050c7e180c5d885551cea09a2022c63d0c7e181c022800b0c7e39d4134802b0c0a180c03e404fa2d200ac005863d0c0a18fc30186072612435402882691182028403e402b802a00ac05f800b0c0a18fc301813b09ee0bf2023c009143500ae30380090b7600ac277804f2306011c436404f809e18f431f8607261201440a6404f879a011c0508b97005613bc30380090b7618f48c183cb0a9e2c12015c02b008f181c31e863f014500ae01583cb0176180c30384a9014200ac05d8607001216ec005804700da02145dc8ba517962f1c05a83e3174e2c3407780f10fc2258c0278dd0810b181c2228ba3161901b60508607001218143018b97125201b48ce8b04808f181c0238ba3161a0f1c0428b94808f0f1c5e2402b8176181c004863d0c0a00bc02380c3224a2f2c5e3808d174e2f14586804313760e249d8802b172e05240788170811b181c0238605178e2e9c58683770119030e06183f9084102ee31e854b1f62152200ac0150176180c30383cd045e2f0205dc5db017600ec5de40bb977e00bc9d683a3177500562ed863d002a0f3405d8bbd0b062f4c7bf801f00b2152a05dc015079a00bc5df86050c0e0e8c34c8bba802b2efc31e854f1eae2f042a380bf080a3ca45da8015177a0e9c05d802f000216640674015802a0eec5dd80c5875200ba05dc0bf00162edc5df80b50a3e0f841d384110e7a19a47a58ce91751028630380fc810f0a4c534408588ee10f2005d33320de002a036c8d716dd002e31e86050bda17cc31f86030c0e021c05080fd017602141a8834b00da002c17488c10326045205dc0c51226072a050c0870c7a18fc30186071e6a3ee489a83bb07963bbc73a817721ba2e0405080bb06a222fc5e040bb8c060bf49da93b7171a2f02050c6050141021e31e863f0c0e021c051ce750e0d02863bf800c810f181c07e8603010e18f4301860701823b7c75c8c0b172d021e4608f350299021605180a10bda17cc1a8834b05be06f4174806d8c7a181431f86030c0e03f4036407d8aaa2e42036c06d001500be084859715aa02ec2bd810902220414042807d005e2b445678109022207d430183dd228e2b2c82080c7159900be25781090b3a2b4c03e81050b7e04441568309132e07d42a98613103600d404382bb124600bc37786e904721dd43338f2503c203e2082c07d02722a4203ec07d02222a44084859d23760c24156810480fb265c03e81090b3a2b4c08881350c0607f40a291391132247c0d3815181d63f3a0a2c145159a0cdc44c81cf13fa340c23f8ad0828b04243018faf061a438c56885eb0a26226c6ae407d82121674569811103fa01f40a28faf094d0516084807d066e22640e789fd0c6a33fa03ec1090c0644e424f80fd208201f209cc997021216748a785bf027204242ce8ad3022215d4320830d04be096c566839b063207d42a986131d5e43e43b4824302561bb437483750b7606946e78667030230fc32684230096119c22e8c01124104e6084859d15a6154c3098111026a04e47d7895f26462b2c5688acf084e13d418c905e8273247c084859d1ece16fc19b8145010e012c0a88acb09ce22640e785eb0a2627f409c4151959e287444c414589c2138c5689041035e3f3a088c1090b3a0444569899707b2148a09ac595021104464cb810902ba18e4771410f8c6a34da068c8fd034a0342084c0bb0d79034618c85308177157c09a409f81fa34dc0e68c7480fb18d463a4033a12e000a004c07d00e600cc011800901d2027c05d8b0d153a250c5a981af0c1a3f747f440bb81d2008c019809f00e601f405d80d11222259448c866f11e5034657980f1239e2dfa05dc12f0f1e1bac0398094813f01cc019820d025e1e3c375809f161a0aec8e48e7c813f) (ReplayFast.packedGroup 6 0x142c286806b0946427c080806b09464354038804f0a761434037802f093e063c00286351d76036c04f805f2162019404c890301b20df404740d9a1aa46d40b7409f80d618d403584a321aa01c4027853b00de00bc24f818f00ba42c4481801b10fa03640b7404f80d6128c24f828f0b3a01ac03784a3005e127c0c7820b0c6a42c48b4804f214e023e8ad809e80e301ac251849f051d01be037806b924e036c0388003031e01ac1e58deb25b6435400d80d902de176c8f2830f011d036630f819080d7153c274854d000a01ac0c78b870b4642c475380de80d7063c035859d20f501ae06c80dd00d5037e3ec806a81bb0a4406e8d4d074a354a06ec3a70752352a06cc18f1ed5035e0eb885680df14e403740d5814e40bc93a40d384020682005c00b0719022e005808a819f002c39340cd8016451a063c00b18c9030e00590ca817f002c50040bb8016438a05ac00b227102be0058bdc8147002c16d40a180164dba04ec00b03e1024e0058e04811f002c29a408d8016190a042c00b0c0101b66828ce709663402034cc3f0b62034c17e815a80730224019c037005e00cc315806d070600e4246837700d100e6005803700da001c10680392272021201cc037011a3b343c686f50f1e1bac01c80070a3e08340a1831b0c160aec15e82031ffe19ac4b98fe8811b01b400488a50c661e3c58a86eb236222d2042c00914da4ac44f0406d801600dc01c8007041a44e403685b922023f0406b8a0680db002c01b8007041a44e456f863302b21e3c3c68ab300da154c8c090b680db4414507406985f63fba01cc037005e00cc0348891148600e2034c00b006e083489c8006807318b43c786eb24c100de0198037156a00cc01b8a450072225431582fb095a061a01cc033006e2914042802f007200140088ab5112a22440838069158a4a5c37c40698852184404e8e4e807329144f98ab5158e120488587ad0f1a0e4c01c403794be00cc0428343006e01a48e091b91f5e24fa01bc00b0c2200bc01b834322723e6c318878d0dea001400880691102287c2148e37013a0c4437c8a3680d300bc7cd91e90c2218c43cc87130f1e1bf48004037805e01b452f808d14760984308807323d2461c3c7878d0f3200dc0fc86fd0dea1c4c034408d94be01b4017808d063648244388499145902364408499033e48f42798b8e80db00bc046834312222a3425b806d1fe502367d78085806600bc52a800900e61e3437a878f0dd6023404282470126023c5348a931539024e03987990e261e3437a8dcf0f1e1bac44587c9169a22548b082bb24a64a9c1378231029d0216004808d0c1601cc3c786eb010a050c3cc87130f1a373c049888b0f922d3445e8881112a458415d833b1ba246140c1825105360a5c1f8875f0281024e00480730f321c4c3c686f50f1e1bac0478a9d14d23ffc850811d0579023e004807326a21e3a046c009151a238454a8b56810b42ec15e40739fe62d3a036c48114e501664658a8280674c240b6402b919629a200ac08f1a250046008859d164a268c0158015006600bc0fe82bb0dde1dd480d8f2522960ddc7d78b0a806700442cb8b268043125401740158b460046005802b16520044595807302c23ebc00a80210e4e29f2010c011165200ac59580731f5e44145044015802a0084015801116562ca40398faf02b248ac4654021801600ac0088b2b165201cc02c82c30b8a3ebc06e83a10aea37f400a8c650bea0bec99382391b8a057c0008fc900421bfc6e3802b00222cac59480731f5e016492f4021a4462ca200ac02b00222cac594807300b218447d7843b02c2050c55d8a2911960c4c714910703fe39747f4811d019a0082008cb29005619140088033220629f400a8b77271e271200acb2900660164008802b0c8a440c53e8abb063633ac11c8015060100ce0058b29002200ac0039139006644145944011965204bc3cc87130f1a373c3c786fd00b200ac0a1806d010a27b440188fd1dee4aec87d818304e602c41f8927902521b54352801102624c32042cb29025e01b4015864522064ac43c786eb00b228a455d9233008a0aea036cb29025e1e64389878f0dfa1bac015806d1dee0a5493c823920063fe203ececd0f321c4c3c68dcf0f1e1bf498691a911fa43ec77b92bb031209e405883f10da901b655080599652008c595930702d901461bb802e805700ac45540458f321c4c3c786fd25c63bdc4e7927880570144015802f00da021402c814d03ea0354022895523f204ba02cc08500b2021403e806c810b24cc036820d025e1e3c37580eb01f60b02036c02b01da00ba015c02b16521264028851f05a63fac036407d811223e45a4406d91de0144036851f0056256416984990c621e3c375859121f22552036c02b0742039202cc08912a900ae036807d00b201b44a58483005601441d085970b9e255c1c788ef03fa024a036c06d00a20e8402c84e705ad01b607e805900a20e84036848f161501b686a805d00be45a45208c070036025c9bf405980a200ac238849f00b202140d38a9d132201b42ce8aba810b014424f847111de2504036807c80b300ac028849f01fa0adc31a83a118c63b047aa81d500b244c44814051926622ac015811b00a22cac0a8808480d7168c017405180a21674322806b01ba25545ba8ea311a5014602880858056)) (q (ReplayFast.packedGroup 6 0x2be0078063011a437c4f5408d81462a9a033c07d0b3a2a9201ecfd10c6a4cf406e4029801e00a419386270b8a024475889e9061e023426080c68053003c0578c110b8a0334014803d1e3100a60078091064e02bc7588fdb0346171460880a3019a381c28a868503a210045cf80cf018600a417e8d1d00ce345a067c0af1d62003c1938c111fb6068c0668e070d0a168c99940af8c4e003a050c0c3013b3b8c01b409389b62c3c70b90ef119100f6157862705d640b40b482a6801f033401e800f103e00f430f800f019a024c04e83250a2a3ac204ec0030c6a187c0668e311c82045a049c00301363b7a007c03d0c3e0bac2e28c111d623f6c288800f264e16bc06a828b09823e045a080930139003e01e861f1d6214447ed8c1105d617ec05780d501422d04157800f000618d483c40af807a187c75885111fb63e6406780af2061033e01e861f0b8a033478c403d8146030c01b8087019e00f417a80b7010a48cc377877522a603a400340cf83de028e2e586250df242cc2cc93830aae3e046fc80a2819b013c0448007019a02dc47d8f8b0186154c05a8005002201fc03e8071010e10a4940812d06261bfc18140cd800a00440278089000e01fc06780850852021c10080c7009e18946c680c2816f02dc18482ad027502de08682ad0612023405b82aa80df04b40374007800e2cd2035c00700d5032e00388b28053001c01440c3800e2ce205fc0070aa902f600390908167001c78a40ad800e3ba2054c0071181029e0038eda814b001c90b4095800e2c4a043c00714c502160038a1080ff001c58f407d800e2aa2039c007166101c6003893a80d3001c4ec4061800e286202cc0071679012e0038b5a808b001c48e4039800e25aa01bc007135500d600389c08057001c4da4027800e251a004c42f0021001e01c802b006e0c34013862b000e420415680cd02da064c01a80cb124601fc025823f02d6070c0de80a705c61052003c045002200240308059000e2a9418c919880c300dc05a802a80b300dc1238007109e2afc8d48f0103b601f2004c00700122cda022c00700122cdc0038aa500561394022878f025e3b240424045805600dc18686eb0dfa034201cc62b005600248814037801200ac05c8009000e011427b8023966e28343718aa4801300ac013862b0046002402c80370072189c27580e90b8a0c9c75885a513d23e04484809d00d100e601b862700b200ac00484eb004e18ac00e80f701d217141938eb10b4a2424122836f13d100de0048039004600ac2758027088624240738e53006d01660158faf001100ae044802a806f04bc559862e805702b401b802b00460d0c0138007148a29cc4888a89150647443cb87990ed61c4c1414037805600240308007000a139c02c8037093a05341c080ca80b3018447d802b800e01c4015834314e500ae0038071004e2db402c814d03ea01cc23b802a80e705340fa800723d2021c8e1405980e2029403080071af605340fa807308fa0162039c00700e202540394071825e1e3c37580a50c5601c415d40a5815a001c1a18a4512222a3425b8085804e001c8e88a8880c302240304027804e16440038599006d009e3148085004e164467585c3270602d405480b30299009e01382b50aae029467582450b3228bc51940b38b7e095429e85e2814b04bc3ca86d10c520114052821501660a5411a40b3825e1e3c3758ceb01664e0c2e185e32322166421080bd200609a2052d3830b86155c2c785991bf1009e0138629010b16643704027814a155c3148085017e174c05980b5270602340a680c3004e10e205fc0a919d502ce12d830d029902a605a80bf04b60532052c591015202cc0528e7301b102962c88007014a13e458d40a58012164405240b38b2204bc2ab8629010a108c054800909b6001c46b87970ed615d467585c30472036429684071fbe2cdc3cb876b0a5e14b4059878d0e92373c003860b0c92395413f93590b7a0a143b0813308d903660038009025e1e3c37e86eb0c562e0c15d927900e22afa054c5570c520214211812f0f1e1d4c003892b002232a49c1877b079e0dc425a40a5800e2cda04ac78f0dd60252022c089000e269a019d0050021001e06c80331f5e00cc0228007016a0832022c009025e1e3c375804521f226b2022c0a5025e1e3c37582bb273601144c740a5814a05b2019c5050065011e8a28010806703640198c11015100ce8828447006604bc02380ec81534414019812f0f321c4c07686fd0ee200242e28627064e033c0ac842f219a0bac4f4809d062240b49ae9327015215442ae80f506ea15ac4f581fd06761ea418040478dd60aec87c8045142500ce07686eb0abe18ac01980070832166427482fb01be0cb492780e50f0e276c15e80e716761e343cc8dcf0e26011c6cd80f90a96069419e926081f313bc767853b0c9a380c442404788e2011c7fe854681db157c3c787b1025e00cc00384190b3213a406f924f01ca03b4238854723a213bc24889e70c9903b609792ac81cb13a40468419062a12747d091591eae059c804914d053a17ec78b85ae81bf00240028fbf088645641fe90cf210d0366056820c81770b0c6d98af0813f34846df403f89d203fc73a8bf715ca05fc01f86ca811f128c001407183ea05b459a81fd135501be078858080d73b6c05d404f809e) (ReplayFast.packedGroup 6 0xf6002859d1286285c045900e807300244a14021800a168c010403780060cb2019c0750a8d003600285a30019009e00789ac801b00346d591331b4e02747708d9e801b00142ce80271b3e003401b80c6804f0014147800d800600148588c99006e127c01580391b4e249c019800d21aa013461e8d190296009c9c2816f02321ca2013c003155a0244434400d806e00340134039800a37e424f80371efe3e7c6db8dac806f00dc68c80391b5604840918cd30f4a326201cc3cd006e42c402e805f1932006c04b8115017900de002803922d200f42518036807b000c002916911064d840e981950b36089201cceef022645a464c8cd3023e0f346d54037800a36ac4ce803719323b4466981211dde346201bc123023e34640898cd2806b2da416040179dc201aa004c99f000a00d4586859d161e000c00285a3002e00dc54e81a71612159c0758008806f00142ce88bd245a084a004c00503fa0024109403580062c2454e851f035e004404680fd039e129c636800f05aa21b200bc8a7000600140448b09153a069c0758ad715b2168c0fe8009812638bc1604003800a000c31a80050012000c00b8061212d005e0028009002e03f40158003002200c67708fb100be017464a8c990136007c0178399192d00a602881ea802f00140088009000600fc2534009800a000c2508ee1000a000c2508009000a005c0018ebb094242c47a14017800a000c89a86350f1203cc1ad801706a50066077935100f1003600692d111b9003627d800c802700142cb839c801b13d44634007800a168c002859d2162036c0028ee108b613ac16480190006139c0e78087001e15bc75c8f0b00be025c04d8dcb002640740038029041615bc498907b0126311c036811d1975001e002820b0006073c0068bf5000d00ae2cb8004800f001c43240298106301c04e8c008033190401840118b460012003c06d009e027c6ae84b319ed00160448029000a3ebc00840058032001c0428201000a01f400882bb0dd2373c18c917f241204ac01a86150c9a13bc27d80468053001403e8071001e00a402c40278ade36b2002c0270b3200140c28010800b001405b802b0166001a015c591004f022406180b7017e001c2a98011016e02b43c480050ad2001a008c011006e02dc01384db005600e407780ca8073009c26d80371bf5009e013803f0021009e0448011016e02fc03080370171004601b801109b6025493d80ca8023025403e8027006e004437786e90de61dd46e78ead0112001c31d8005016a00640428201026e15b2008c089000e003c87c806900fa022400390f90a3e009c01b8319008a00143b6879f0f4218ec93d870d1d5a1d14986812b002203c401c803c8023113c0c684230bce01d493f8010808b022400382bb040202d4042403d8e261c149718ef7261a49e4058817d04da0a7c37281b6804f01f404a8027006e00f400380510b32028201cc00f16fa00e2013c027011202fc00280a9006e42aa013c005001e00dc022804b0192009a022c00f000a00dc067808f01e20c6405381de806f00dc04480ac806f00dc0a18247001e01140448007012a016418c80a9059e018c7e7840d0e1a07dc0fe81ab0dae3bda031c31905760b3c96386e90f6208e4675876f00c6030a022c0b700f900de05b806f006e002c0224037801e18e40448007012a016403880b500e601fc27c80368017022c005406f816e003c02c809501b201f40398319016a01bc03840d9a0e6032a015c02b05d903560e28ba08013000c31a80f31d0a39d416e91692162017c4939135261201741ac809701360d6c82d801d00361e2498a845d0cc22a3c0048065120241ec2c69028811f023c02540779326227403d808100ee0b9a068ce1b0dd1033e0028dfa818f2394457408f81e200e2030c03f018e018405b803f018e0224054800322b6082c85d80a90706043c02881c080c3023c054402b80c207e401540c781ce031c57281c71f424352063c0f3019603ac0798070817b334c08e8d188173001485540b3a45a0212017c3a3005d02be204802e814b0e9c01740a3891e00ba04ec3a5005d024e241802e81230e3c017408d88f600ba008c4cd0021022e2728010810f138c008407589c20042027c1a500e90136027824e807b003c05c403788e604f200cc00f00b100160388005003201f4014c31921ea032a00cc0bd016600648028e6d2011006600c80290c5202cc05e842f014a134c09f804d1bf235ec696402980e2001405980bd010e0e4c374907f0195006600c80c2800b029405e800500b1006631c8089013a001a007c037001e0c9c01485db1bd638c48f28019267900a601e83370052003c19391e318a900a601b85a300520c34018406b802242c48024037806e03a400380a3018602b43368084806f00a40a1806b0112001c00786271fb63ac4466831104720c0437f8e2521f200da031c18100fd00f601e807d0122003a01ec0290b3a00f4186908900c6042c0074063805200f47d785a3005e019c2f28a9d201e134c0318e19153d018e3a386f31d3a0aea01ec5a3005e187c2ce80a3019a082c007832700c6264c046815506220ca42e28c111d6227a46fe8163015e2afc15d86e90de23ab43a2830104720dbc045803d1fa20dd431a8e072436121c04940af801e018c046859d132602bc4b782b90575))) (q (q (ReplayFast.packedGroup 5 0x3c0098fb1001a39d47368e0f003a007c11580111dbe026404b809b1cce051c1cc8005010234e40178d368007000400a8002802f022473a804104163cd41868708802b00448b440038112004c73a816f00060f3443880131cda00c42c58ccf023a3452001ce6d00da4e1457a805e80030054009802d00da0184015913321aa42c4999805f1cda4c2402e8fb1002e362404c80970136006c00693710b1a003c044822d151e17247338001121e009402980af1a1240a413d82310006091c09240058002086c00986c1004a0b140ec800501c23342016c011002a129c00940158056004c01f8015005a1e0c2c480730066000410d80d6806743546e281e319da0194131887c805b004c01f801501fa01cc01840259b2a00bc6cb401589d2004c03980cd22d24354999805f2612017485880991cce035400e824500ca01dc00a887a80273ae40158089001a0044016804d0bee00940ab803b0066010c0098079010201f418d80370b160e0c6ca8da11d5602941ce8d9c80670044016800d002200940ab803b0086004c044808100fa0994019823a807734f405280c51a72398469b403389de13ec0194037800e3ed422c84570a9e13bc0738375034a304c4b6898b01a62622012c01100563ae40068037004a021a01bc089007600dc016403b80823aa41074037a1aa44545204013802200dc009804d00de021a01bc013006e178400640378056004c012c0c5014a0304732805b19aa3672009c01300de0132009c089002201e40128045135a013401685f70bea01c49a3801300760a6451e80b502ca00dc03f81030106377c006403b80f200945c489ad21f21bbc36881fd046d009603c89ad004a00ec04c8011009a01c4055403b807608b4021c071009900ee03c89ad004b000410d8079135a02240088eb9009a00b40388a79151a012c04881fd0bc600ec02b8d3900ea2e64012402d805a3ae40068927014a0314026807100f236740098eab010900b60158079011200440268071010e362c75e85db007619940068da907c201540178da11bca010c1108ea91cce083c68d8d9b1d1a00b2043c0110bc200340608e6500b6368400f802f12fd02160528d9d080610046d18da50a4a2cca041cd97014a366a03bc08501062992001c00300ed019e0018066810b000c05d40238006008a041c0031b650016951800480ff000c4f3407d8006264a03ccde9000901d60018f5e80e7128c00240718c460012037c621000901b6250800480d7000c54e406980062a9a031c0030661018600181ce80b3000c447404f8c6a0012026c6370009012e0018a48808f000c563404580062b2201fc49f0009) (ReplayFast.packedGroup 4 0x237a007c00700720054006c003005601a2001c00d0006019a000c0011949000e003801d002e003400780890036007c0118013161e2e0c24580028027001c12386130026006458681b100420ebc01e401980324d443b38b2d0092002a011c007003e006c044800f003a00344ae803912ce0b644a7401f800e0224007801d002e003405a90bb12ce004c18c80d10579006e044801a803b001c00e800f0112050c004800d002a238200ec0070286002416780130c261ec418c864a802b006400a4017800e003400b8027001e022451d88e1161e011c03d80ef053200d200bc00d002e02244d340178112005a00dc00d115d005e006864500450036003800d00d6005c0098613003607f4121401b800e00344cf4017801a001c0078b14801b005c00780ef116a004c309801701de00340fe824300b1005e0068017002200a200bc1fd01c5003643880ef0032005c31c801100a243fc3bb87450019006600880a2802f21c400880ef00a2028c228400d80a211340068450802b069c00c40078022000400340138b76004475c93330bc5001e00382d6801b18e4220843f057e0af2000c04f000100169998c728003003c01580110002017c02e8099012e007400d8229022a018c172400195c600ac000400383620062000c0131d66000c00080170112)) (q (ReplayFast.packedGroup 2 0x1dd43a2844d0bd225e42b6400981de028c73540058002000c46f80a301de0014735800a800b000c46f80ef13a600341058a3703f20a648588004800f001c5884001800e003c1c180fd0026002426f80f100a200a44388007001203c405180008027000c0158938801f000c007802b12c9003e001800f0056) (ReplayFast.packedGroup 1 0x44044802b0006001c00188b1000a01440008003014603bc004800b057a114437786f10c72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26382 : (runProg 6 (evenMask 217) (s26382,get4 s26382 0) p26382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h84 h90 h93 h102 h107 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4219 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z882 26),Z5253,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2021 71),Z6925,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z294,(R Z4778 u76 76),Z294,Z294⟩,⟨(R u71 Z1158 71),Z5486,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z7091,Z2250,Z2250⟩,Z3384⟩,⟨⟨(R Z491 u90 90),Z4930,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z5691,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨Z2426,Z7405,Z2426,Z2426⟩,Z3594⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5841,Z1753,Z1753⟩,⟨(R u116 Z2644 116),(R Z7633 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4515 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5280 u107 107),Z940,Z940⟩,⟨(R Z2078 u102 102),Z6950,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z330 71),(R Z4843 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u56 56),(R (R Z5600 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2282,Z7140,Z2282,Z2282⟩,Z3437⟩,⟨⟨Z553,Z4992,Z553,Z553⟩,⟨Z1586,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1586,Z1586⟩,⟨Z2455,Z7475,Z2455,Z2455⟩,Z3642⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z6310 u28 28),Z1818,Z1818⟩,⟨(R u116 Z2706 116),(R Z7744 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4595 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5432 u38 38) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2143,Z7005,Z2143,Z2143⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4866 u76 76),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5633,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,Z7218,Z2323,Z2323⟩,Z3498⟩,⟨⟨(R Z651 u93 93),Z5013,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1633,(R Z5754 u107 107),Z1633,Z1633⟩,⟨Z2493,(R Z7530 u28 28),Z2493,Z2493⟩,Z3708⟩,⟨⟨Z794,(R (R Z5163 u84 84) u107 107),Z794,Z794⟩,⟨(R u68 Z1857 68),(R Z6554 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2851 u53 53),Z7837,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R (R Z4007 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z194,(R (R Z4742 u76 76) u107 107),Z194,Z194⟩,⟨(R Z1124 u118 118),(R (R Z5459 u38 38) u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2194,Z7069,Z2194,Z2194⟩,Z3317⟩,⟨⟨(R u65 Z430 65),(R Z4893 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5667,Z1385,Z1385⟩,⟨(R u126 Z2377 126),Z7268,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨Z686,Z5040,Z686,Z686⟩,⟨(R u1 Z1666 1),(R Z5791 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2566,(R Z7578 u28 28),Z2566,Z2566⟩,Z3756⟩,⟨⟨(R Z833 u25 25),Z5212,(R Z833 u25 25),(R Z833 u25 25)⟩,⟨(R u7 Z1984 7),Z6894,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 (R u116 Z2923 116) 120),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4231,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5260 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2035,Z6932,Z2035,Z2035⟩,Z3018⟩,⟨⟨(R u7 Z304 7),(R (R Z4804 u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z5494,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z7099,Z2254,Z2254⟩,Z3390⟩,⟨⟨Z514,(R (R Z4955 u38 38) u102 102),Z514,Z514⟩,⟨(R u126 Z1541 126),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2431,(R Z7434 u28 28),Z2431,Z2431⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5096 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,Z5856,Z1762,Z1762⟩,⟨(R u116 Z2649 116),(R Z7692 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4524 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5286,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z6956,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z334,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z334,Z334⟩,⟨(R u120 Z1217 120),(R (R Z5606 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7155,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3446⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4996,(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1598,(R (R Z5730 u38 38) u102 102),Z1598,Z1598⟩,⟨Z2463,(R Z7491 u28 28),Z2463,Z2463⟩,Z3649⟩,⟨⟨Z771,(R (R (R Z5143 u38 38) u84 84) u102 102),Z771,Z771⟩,⟨Z1829,(R Z6362 u28 28),Z1829,Z1829⟩,⟨(R u117 Z2758 117),(R Z7750 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4623,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5442,Z1077,Z1077⟩,⟨(R Z2157 u58 58),Z7044,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z4870 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5646,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2339,Z7243,Z2339,Z2339⟩,Z3505⟩,⟨⟨Z657,Z5020,Z657,Z657⟩,⟨Z1638,Z5762,Z1638,Z1638⟩,⟨(R Z2503 u128 128),Z7535,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3716⟩,⟨⟨Z804,(R Z5170 u84 84),Z804,Z804⟩,⟨(R u68 Z1862 68),Z6678,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u117 Z2855 117) 120),(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u118 118),Z5467,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,Z7075,Z2207,Z2207⟩,Z3326⟩,⟨⟨Z444,(R Z4909 u84 84),Z444,Z444⟩,⟨Z1390,(R Z5673 u107 107),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z7294,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3563⟩,⟨⟨Z692,Z5050,Z692,Z692⟩,⟨(R u65 Z1698 65),(R Z5800 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7591 u28 28),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3760⟩,⟨⟨(R u65 Z847 65),Z5235,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6898,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4431,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5266 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2055 u56 56),Z6937,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z315 7),(R (R Z4829 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5587 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2258,Z7124,Z2258,Z2258⟩,Z3417⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨Z1553,(R (R Z5712 u38 38) u102 102),Z1553,Z1553⟩,⟨Z2443,Z7440,Z2443,Z2443⟩,Z3618⟩,⟨⟨(R u71 Z733 71),(R Z5119 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,Z6114,Z1787,Z1787⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7723,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4547 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,Z5293,Z971,Z971⟩,⟨(R u121 Z2117 121),(R Z6972 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1228 120),(R Z5617 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2299,(R Z7178 u28 28),Z2299,Z2299⟩,Z3456⟩,⟨⟨Z621,(R (R (R Z5003 u38 38) u102 102) u107 107),Z621,Z621⟩,⟨(R Z1603 u93 93),(R (R Z5736 u38 38) u102 102),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2480 u64 64),Z7515,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3665⟩,⟨⟨Z777,(R Z5150 u84 84),Z777,Z777⟩,⟨(R u68 Z1848 68),Z6386,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7769,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4667,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1089,Z5448,Z1089,Z1089⟩,⟨(R Z2162 u58 58),Z7055,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3254⟩,⟨⟨(R u1 Z398 1),(R Z4876 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5656 u38 38) u102 102),Z1372,Z1372⟩,⟨(R Z2346 u125 125),(R Z7250 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3512⟩,⟨⟨(R Z675 u30 30),(R Z5027 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1649,Z5773,Z1649,Z1649⟩,⟨Z2507,Z7543,Z2507,Z2507⟩,Z3733⟩,⟨⟨Z808,(R Z5177 u84 84),Z808,Z808⟩,⟨(R (R Z1894 u38 38) u53 53),Z6886,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u117 Z2862 117),(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5474 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z7082,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R u26 Z459 26),(R Z4914 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1427,(R Z5679 u107 107),Z1427,Z1427⟩,⟨Z2402,Z7300,Z2402,Z2402⟩,Z3569⟩,⟨⟨Z700,(R (R (R Z5062 u38 38) u84 84) u102 102),Z700,Z700⟩,⟨(R u65 Z1704 65),(R Z5806 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2602 116),(R Z7596 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3776⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z6908,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2952 121),(R (R Z4155 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,Z5275,Z924,Z924⟩,⟨(R u120 Z2073 120),Z6942,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z5592,Z1193,Z1193⟩,⟨Z2262,(R Z7132 u28 28),Z2262,Z2262⟩,Z3427⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z4985,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1557 29),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2451,(R Z7448 u28 28),Z2451,Z2451⟩,Z3633⟩,⟨⟨(R u71 Z742 71),(R Z5128 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u67 67),Z6174,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7736 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4559,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R Z2131 u107 107),Z6988,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z362 71),(R Z4860 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5625,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2319 u61 61),Z7206,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3472⟩,⟨⟨(R Z646 u93 93),(R (R Z5007 u38 38) u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1614,(R (R Z5745 u38 38) u102 102),Z1614,Z1614⟩,⟨Z2485,(R Z7524 u28 28),Z2485,Z2485⟩,Z3691⟩,⟨⟨Z782,(R (R Z5157 u84 84) u107 107),Z782,Z782⟩,⟨(R u68 Z1853 68),Z6518,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 Z2790 62),Z7778,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z4734 u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1105,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1105,Z1105⟩,⟨Z2185,Z7061,Z2185,Z2185⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4884 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,(R (R Z5662 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u62 Z2358 62),Z7257,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3522⟩,⟨⟨Z679,Z5034,Z679,Z679⟩,⟨(R Z1657 u128 128),Z5782,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2547 121),Z7557,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨(R u1 Z814 1),(R Z5192 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z6890,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2869,(R (R Z4080 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4772 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1145 7),(R Z5480 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,Z7087,Z2246,Z2246⟩,Z3376⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4925,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5685,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2407,(R Z7322 u28 28),Z2407,Z2407⟩,Z3579⟩,⟨⟨Z704,(R Z5068 u84 84),Z704,Z704⟩,⟨(R Z1734 u38 38),Z5826,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,Z7608,Z2632,Z2632⟩,Z3822⟩,⟨⟨(R u26 Z875 26),(R Z5249 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u71 Z2013 71),Z6920,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4221,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z884 26),Z5256,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u71 Z2022 71),Z6926,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z295 u102 102),(R Z4782 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),Z5488,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2251,Z7092,Z2251,Z2251⟩,Z3385⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4931,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z5692,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨Z2427,Z7407,Z2427,Z2427⟩,Z3595⟩,⟨⟨(R u7 Z714 7),(R Z5092 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u102 102),Z5842,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2645 116),Z7639,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4516 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R Z5283 u107 107),Z942,Z942⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z331 71),(R Z4847 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1207 u56 56),(R (R Z5601 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2285,Z7141,Z2285,Z2285⟩,Z3441⟩,⟨⟨Z559,(R Z4993 u107 107),Z559,Z559⟩,⟨Z1588,(R (R Z5725 u38 38) u102 102),Z1588,Z1588⟩,⟨Z2458,Z7476,Z2458,Z2458⟩,Z3644⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6330,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4599 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5434 u107 107),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2145,Z7017,Z2145,Z2145⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4867 u76 76),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1341,Z5636,Z1341,Z1341⟩,⟨Z2332,Z7239,Z2332,Z2332⟩,Z3500⟩,⟨⟨Z652,Z5015,Z652,Z652⟩,⟨Z1634,(R Z5755 u107 107),Z1634,Z1634⟩,⟨Z2495,Z7531,Z2495,Z2495⟩,Z3710⟩,⟨⟨Z798,(R Z5165 u84 84),Z798,Z798⟩,⟨(R u116 Z1858 116),(R Z6558 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u120 (R u117 Z2852 117) 120),(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4743 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5462 u38 38) u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2196,(R Z7072 u28 28),Z2196,Z2196⟩,Z3318⟩,⟨⟨(R u65 Z431 65),(R Z4897 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5670,Z1386,Z1386⟩,⟨(R u126 Z2380 126),Z7274,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3547⟩,⟨⟨Z687,Z5041,Z687,Z687⟩,⟨(R u1 Z1672 1),(R Z5794 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,(R Z7588 u28 28),Z2570,Z2570⟩,Z3757⟩,⟨⟨(R u65 Z840 65),(R Z5213 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6895,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4247,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5261 u38 38) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2052 u38 38),Z6933,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z305 7),(R Z4807 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5497,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2255,Z7102,Z2255,Z2255⟩,Z3412⟩,⟨⟨Z515,(R Z4957 u107 107),Z515,Z515⟩,⟨(R u126 Z1542 126),(R (R Z5709 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2435,Z7436,Z2435,Z2435⟩,Z3614⟩,⟨⟨(R u7 Z722 7),(R Z5097 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1763 u102 102),Z6030,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2651,(R Z7693 u28 28),Z2651,Z2651⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4527 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5287,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2100 57),Z6958,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3071⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5607 u38 38) u102 102),Z1222,Z1222⟩,⟨(R (R Z2292 u76 76) u107 107),Z7163,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3449⟩,⟨⟨Z599,Z4997,Z599,Z599⟩,⟨(R Z1600 u93 93),(R (R Z5731 u38 38) u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2472,(R Z7502 u28 28),Z2472,Z2472⟩,Z3651⟩,⟨⟨Z772,(R (R (R Z5146 u38 38) u84 84) u102 102),Z772,Z772⟩,⟨Z1845,Z6370,Z1845,Z1845⟩,⟨(R u117 Z2761 117),(R Z7759 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4643,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R (R Z5443 u38 38) u102 102),Z1079,Z1079⟩,⟨(R Z2159 u58 58),Z7049,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z387,(R (R Z4871 u76 76) u107 107),Z387,Z387⟩,⟨(R (R Z1365 u25 25) u28 28),(R (R Z5653 u38 38) u102 102),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2342 u125 125),Z7244,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3506⟩,⟨⟨Z663,(R Z5021 u107 107),Z663,Z663⟩,⟨Z1640,Z5766,Z1640,Z1640⟩,⟨(R Z2504 u128 128),Z7539,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3718⟩,⟨⟨(R Z805 u76 76),(R Z5172 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6690,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u120 Z2856 120),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5471,Z1129,Z1129⟩,⟨Z2209,Z7077,Z2209,Z2209⟩,Z3333⟩,⟨⟨(R u26 Z452 26),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1391,(R Z5674 u107 107),Z1391,Z1391⟩,⟨(R u126 Z2393 126),(R Z7297 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩,⟨⟨Z693,Z5056,Z693,Z693⟩,⟨(R u65 Z1700 65),(R Z5801 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7592 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3762⟩,⟨⟨(R u65 Z849 65),(R (R Z5236 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6900,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4435 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5267 u38 38) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6938,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z317 7),(R Z4830 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5589 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R Z7128 u28 28),Z2259,Z2259⟩,Z3422⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4979,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u29 Z1554 29),(R (R Z5715 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2448 u107 107),(R Z7444 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),(R Z5120 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R Z6130 u28 28),Z1788,Z1788⟩,⟨(R u116 Z2694 116),Z7727,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4549 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5296,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R Z5618 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2310,Z7188,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z626,(R (R Z5004 u38 38) u102 102),Z626,Z626⟩,⟨Z1604,(R (R Z5737 u38 38) u102 102),Z1604,Z1604⟩,⟨Z2481,Z7518,Z2481,Z2481⟩,Z3670⟩,⟨⟨Z778,(R Z5151 u84 84),Z778,Z778⟩,⟨Z1849,(R Z6410 u28 28),Z1849,Z1849⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7771,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4671,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),Z5449,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2175,(R Z7058 u28 28),Z2175,Z2175⟩,Z3255⟩,⟨⟨(R u65 Z415 65),(R Z4877 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R (R Z5657 u38 38) u102 102),Z1373,Z1373⟩,⟨Z2348,(R Z7252 u28 28),Z2348,Z2348⟩,Z3517⟩,⟨⟨(R Z676 u30 30),Z5029,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1654 u128 128),Z5774,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2509 57),Z7547,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R Z809 u76 76),(R Z5178 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1897 u53 53),Z6887,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u117 Z2863 117),Z4055⟩⟩,⟨⟨⟨Z247,(R (R Z4758 u76 76) u84 84),Z247,Z247⟩,⟨(R u7 Z1139 7),(R Z5475 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,Z7084,Z2243,Z2243⟩,Z3372⟩,⟨⟨Z462,(R Z4915 u84 84),Z462,Z462⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5680,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2403,Z7302,Z2403,Z2403⟩,Z3570⟩,⟨⟨Z701,(R (R Z5064 u84 84) u107 107),Z701,Z701⟩,⟨Z1706,(R Z5810 u107 107),Z1706,Z1706⟩,⟨(R Z2611 u118 118),Z7598,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3778⟩,⟨⟨(R u65 Z856 65),Z5246,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z6913,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2953 121),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4469 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5276,Z926,Z926⟩,⟨Z2074,Z6946,Z2074,Z2074⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z322 71),(R Z4839 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,Z5596,Z1196,Z1196⟩,⟨Z2264,(R Z7133 u28 28),Z2264,Z2264⟩,Z3428⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4986,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1560,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1560,Z1560⟩,⟨(R Z2452 u107 107),(R Z7449 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3635⟩,⟨⟨(R u71 Z745 71),(R Z5131 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6178,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u116 Z2700 116),(R Z7737 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4583,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1025 29),Z5302,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z2136,(R Z6992 u28 28),Z2136,Z2136⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4861 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5626,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2320 u61 61),Z7211,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3475⟩,⟨⟨Z647,(R (R Z5010 u38 38) u102 102),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5746 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2487,(R Z7526 u28 28),Z2487,Z2487⟩,Z3692⟩,⟨⟨Z783,(R (R Z5158 u84 84) u107 107),Z783,Z783⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z6538 u28 28),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2825,Z7787,Z2825,Z2825⟩,(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4736 u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1107,(R (R Z5456 u38 38) u102 102),Z1107,Z1107⟩,⟨Z2186,Z7063,Z2186,Z2186⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4887 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R Z5663 u107 107),Z1378,Z1378⟩,⟨(R u62 Z2360 62),Z7258,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3524⟩,⟨⟨Z680,Z5035,Z680,Z680⟩,⟨(R Z1658 u128 128),Z5788,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7558,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3752⟩,⟨⟨(R u1 Z817 1),Z5209,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u102 102),(R Z6891 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u120 (R u116 Z2910 116) 120),Z4083⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R (R Z4773 u38 38) u76 76) u102 102),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1146 7),Z5481,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2247,Z7088,Z2247,Z2247⟩,Z3378⟩,⟨⟨(R Z488 u76 76),(R (R Z4926 u38 38) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5686,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2413,Z7337,Z2413,Z2413⟩,Z3589⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R Z1735 u38 38),Z5827,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2640 116),Z7614,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3823⟩,⟨⟨Z877,Z5250,Z877,Z877⟩,⟨(R u71 Z2016 71),(R Z6922 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121),Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4223,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R (R Z5258 u38 38) u102 102),Z887,Z887⟩,⟨(R u71 Z2023 71),Z6927,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z296 u102 102),(R Z4783 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),Z5489,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2252,(R Z7097 u28 28),Z2252,Z2252⟩,Z3386⟩,⟨⟨Z493,Z4953,Z493,Z493⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5696,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2429,Z7408,Z2429,Z2429⟩,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z5094 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),Z5845,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2646 116),(R Z7648 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5284 u107 107),Z943,Z943⟩,⟨(R u57 Z2086 57),Z6953,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z332 71),(R Z4848 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R (R Z5602 u38 38) u102 102),Z1210,Z1210⟩,⟨(R Z2289 u107 107),Z7148,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3443⟩,⟨⟨(R Z569 u28 28),Z4994,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1589,(R (R Z5726 u38 38) u102 102),Z1589,Z1589⟩,⟨Z2459,Z7479,Z2459,Z2459⟩,Z3645⟩,⟨⟨Z758,(R (R (R Z5141 u38 38) u84 84) u102 102),Z758,Z758⟩,⟨Z1820,Z6334,Z1820,Z1820⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7747 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4615 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u93 93),Z5437,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2151,Z7027,Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u71 Z368 71),(R (R Z4868 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5638,Z1358,Z1358⟩,⟨Z2334,Z7240,Z2334,Z2334⟩,Z3501⟩,⟨⟨Z653,Z5016,Z653,Z653⟩,⟨Z1635,(R Z5759 u107 107),Z1635,Z1635⟩,⟨Z2498,Z7532,Z2498,Z2498⟩,Z3713⟩,⟨⟨Z799,(R Z5166 u84 84),Z799,Z799⟩,⟨(R u68 Z1859 68),Z6614,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u117 Z2853 117) 120),(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4744 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5463 u38 38) u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2198,Z7073,Z2198,Z2198⟩,Z3319⟩,⟨⟨Z436,(R Z4904 u84 84),Z436,Z436⟩,⟨Z1388,Z5671,Z1388,Z1388⟩,⟨(R u126 Z2384 126),Z7287,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3548⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨(R u65 Z1689 65),(R Z5795 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,(R Z7589 u28 28),Z2579,Z2579⟩,Z3758⟩,⟨⟨(R u65 Z843 65),Z5216,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6896,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2939 57),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4251,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R Z5262 u38 38) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6935,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z306 7),(R Z4826 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5498,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z7103,Z2256,Z2256⟩,Z3413⟩,⟨⟨Z517,Z4958,Z517,Z517⟩,⟨(R u126 Z1546 126),(R (R Z5710 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,Z7437,Z2437,Z2437⟩,Z3615⟩,⟨⟨(R u7 Z723 7),(R Z5100 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),Z6046,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2656,(R Z7694 u28 28),Z2656,Z2656⟩,Z3858⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4532 u38 38) u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),Z5290,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2102 57),(R Z6961 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),(R Z5608 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7167,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3451⟩,⟨⟨(R u29 Z609 29),Z5000,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R Z1601 u93 93),(R (R Z5732 u38 38) u102 102),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2475 u64 64),Z7508,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3661⟩,⟨⟨Z773,(R (R (R Z5147 u38 38) u84 84) u102 102),Z773,Z773⟩,⟨Z1846,Z6374,Z1846,Z1846⟩,⟨(R u117 Z2764 117),(R Z7760 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4647,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,(R Z5445 u107 107),Z1082,Z1082⟩,⟨(R Z2160 u58 58),Z7050,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),(R (R Z4874 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1368,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1368,Z1368⟩,⟨(R Z2344 u125 125),(R Z7248 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3508⟩,⟨⟨Z665,(R Z5022 u107 107),Z665,Z665⟩,⟨Z1644,Z5768,Z1644,Z1644⟩,⟨(R Z2505 u128 128),Z7541,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3725⟩,⟨⟨(R Z806 u76 76),(R Z5173 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6884,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u120 Z2859 120),(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z5472,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,Z7078,Z2212,Z2212⟩,Z3337⟩,⟨⟨Z453,(R Z4911 u84 84),Z453,Z453⟩,⟨Z1392,(R Z5675 u107 107),Z1392,Z1392⟩,⟨(R Z2396 u102 102),Z7298,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3566⟩,⟨⟨Z696,(R Z5058 u84 84),Z696,Z696⟩,⟨(R u65 Z1701 65),(R Z5802 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u58 58),(R Z7593 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3763⟩,⟨⟨(R u65 Z851 65),Z5239,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z6906,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2949 121),(R Z4143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4439,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5269,Z917,Z917⟩,⟨(R u120 Z2062 120),Z6939,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z318 71),(R Z4832 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5590,Z1182,Z1182⟩,⟨Z2260,(R Z7129 u28 28),Z2260,Z2260⟩,Z3424⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4980 u38 38) u102 102),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1555 29),(R (R Z5716 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2449 u107 107),(R Z7445 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R Z5121 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,Z6138,Z1791,Z1791⟩,⟨(R u116 Z2695 116),(R Z7733 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4551 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z5297,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2126 121),Z6978,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5619 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2316 u61 61),Z7189,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3470⟩,⟨⟨Z629,(R (R Z5005 u38 38) u102 102),Z629,Z629⟩,⟨(R Z1605 u93 93),(R (R Z5741 u38 38) u102 102),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2482,(R Z7522 u28 28),Z2482,Z2482⟩,Z3689⟩,⟨⟨Z779,(R Z5155 u84 84),Z779,Z779⟩,⟨(R u68 Z1851 68),(R Z6454 u28 28),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7772,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4687,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5452,Z1103,Z1103⟩,⟨Z2177,Z7059,Z2177,Z2177⟩,Z3256⟩,⟨⟨(R u65 Z418 65),(R Z4882 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5658 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u62 Z2351 62),(R Z7253 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨(R Z677 u30 30),Z5030,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1655 u128 128),Z5777,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7548,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3737⟩,⟨⟨(R Z810 u76 76),(R Z5181 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u117 Z1909 117),Z6888,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2865 117),Z4071⟩⟩,⟨⟨⟨Z268,(R (R Z4760 u76 76) u84 84),Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5476 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,(R Z7085 u28 28),Z2244,Z2244⟩,Z3373⟩,⟨⟨Z473,(R Z4916 u84 84),Z473,Z473⟩,⟨(R (R Z1442 u84 84) u90 90),Z5681,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2404,Z7303,Z2404,Z2404⟩,Z3572⟩,⟨⟨Z702,(R Z5065 u84 84),Z702,Z702⟩,⟨Z1712,Z5817,Z1712,Z1712⟩,⟨Z2613,Z7600,Z2613,Z2613⟩,Z3780⟩,⟨⟨Z864,(R (R Z5247 u38 38) u102 102),Z864,Z864⟩,⟨(R u71 Z2010 71),Z6918,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4480 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,(R Z5277 u107 107),Z932,Z932⟩,⟨(R u120 Z2075 120),Z6947,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4840 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R Z5598 u38 38) u102 102),Z1203,Z1203⟩,⟨Z2279,Z7137,Z2279,Z2279⟩,Z3430⟩,⟨⟨Z547,Z4989,Z547,Z547⟩,⟨(R u29 Z1566 29),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2453 u107 107),(R Z7452 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3637⟩,⟨⟨(R u71 Z746 71),(R Z5132 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z6194 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7741 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4587,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1046 u53 53),Z5306,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2140,(R Z6996 u28 28),Z2140,Z2140⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z364 71),(R Z4862 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5627,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7212,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3477⟩,⟨⟨(R Z649 u93 93),(R (R Z5011 u38 38) u102 102),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5752 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z7527 u28 28),Z2489,Z2489⟩,Z3694⟩,⟨⟨Z787,(R (R Z5159 u84 84) u107 107),Z787,Z787⟩,⟨Z1855,(R Z6542 u28 28),Z1855,Z1855⟩,⟨(R (R Z2848 u53 53) u56 56),Z7791,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4739 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1108,(R (R Z5457 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2187,Z7064,Z2187,Z2187⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z4888 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5665,Z1379,Z1379⟩,⟨(R u62 Z2364 62),Z7260,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3531⟩,⟨⟨Z682,Z5036,Z682,Z682⟩,⟨Z1659,(R Z5789 u107 107),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7561,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3753⟩,⟨⟨(R u1 Z823 1),Z5210,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6892,Z1977,Z1977⟩,(R u120 (R u116 Z2911 116) 120),(R Z4087 u107 107)⟩⟩,⟨⟨⟨Z287,(R Z4774 u76 76),Z287,Z287⟩,⟨(R u7 Z1148 7),Z5482,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2248,Z7089,Z2248,Z2248⟩,Z3380⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4927,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5687,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2423,(R Z7359 u28 28),Z2423,Z2423⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R Z5072 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5830,Z1746,Z1746⟩,⟨(R u116 Z2642 116),Z7623,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3824⟩,⟨⟨(R u26 Z879 26),Z5251,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2018 71),Z6923,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121),(R (R Z4212 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4227,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,(R (R (R Z5259 u38 38) u102 102) u107 107),Z909,Z909⟩,⟨Z2030,Z6928,Z2030,Z2030⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z298 u102 102),(R Z4801 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5492,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z7098,Z2253,Z2253⟩,Z3388⟩,⟨⟨Z503,Z4954,Z503,Z503⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5701,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2430,(R Z7413 u28 28),Z2430,Z2430⟩,Z3611⟩,⟨⟨(R u7 Z719 7),(R Z5095 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1761 u102 102),Z5846,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2647 116),(R Z7690 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4523 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),Z5285,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z6955,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u120 Z1212 120),(R (R Z5603 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2290 u76 76) u107 107),Z7154,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3445⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4995,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1597,(R (R Z5727 u38 38) u102 102),Z1597,Z1597⟩,⟨Z2461,Z7483,Z2461,Z2461⟩,Z3647⟩,⟨⟨Z770,(R (R (R Z5142 u38 38) u84 84) u102 102),Z770,Z770⟩,⟨Z1823,Z6338,Z1823,Z1823⟩,⟨(R u117 Z2757 117),(R Z7749 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4619 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5438,Z1076,Z1076⟩,⟨Z2154,Z7039,Z2154,Z2154⟩,Z3231⟩,⟨⟨(R u71 Z369 71),(R (R Z4869 u76 76) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5642,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2336,Z7241,Z2336,Z2336⟩,Z3503⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨Z1637,(R Z5760 u107 107),Z1637,Z1637⟩,⟨(R Z2501 u128 128),Z7534,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3715⟩,⟨⟨Z800,(R Z5167 u84 84),Z800,Z800⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6674,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u120 (R u117 Z2854 117) 120),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4745 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u118 118),Z5465,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2200,Z7074,Z2200,Z2200⟩,Z3321⟩,⟨⟨Z440,(R Z4908 u84 84),Z440,Z440⟩,⟨Z1389,(R Z5672 u107 107),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z7293,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨Z690,Z5046,Z690,Z690⟩,⟨(R u65 Z1692 65),(R Z5796 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7590 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3759⟩,⟨⟨(R u65 Z845 65),Z5221,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6897,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4427 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5263 u38 38) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z6936 u28 28),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z5502,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2257,Z7119,Z2257,Z2257⟩,Z3415⟩,⟨⟨Z518,Z4959,Z518,Z518⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5711 u38 38) u102 102),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2441,Z7439,Z2441,Z2441⟩,Z3616⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R Z6062 u28 28),Z1773,Z1773⟩,⟨Z2665,Z7701,Z2665,Z2665⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R (R Z4535 u38 38) u102 102),Z35,Z35⟩,⟨(R Z969 u67 67),Z5292,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2115 121),Z6962,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5610,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,Z7175,Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u29 Z615 29),(R (R Z5002 u38 38) u102 102),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1602 u93 93),(R (R Z5733 u38 38) u102 102),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2477 u64 64),(R Z7512 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3663⟩,⟨⟨Z774,(R (R Z5148 u84 84) u107 107),Z774,Z774⟩,⟨(R u116 Z1847 116),Z6382,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7763 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5446,Z1088,Z1088⟩,⟨(R Z2161 u58 58),Z7054,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4875 u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5655 u38 38) u102 102),Z1370,Z1370⟩,⟨(R Z2345 u125 125),(R Z7249 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3509⟩,⟨⟨(R Z673 u30 30),(R Z5023 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1646,Z5772,Z1646,Z1646⟩,⟨(R Z2506 u128 128),Z7542,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3727⟩,⟨⟨(R Z807 u76 76),(R Z5176 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1871,Z6885,Z1871,Z1871⟩,(R u120 Z2860 120),(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4751 u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5473 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,Z7079,Z2213,Z2213⟩,Z3339⟩,⟨⟨(R u26 Z456 26),(R Z4913 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1393,(R Z5678 u107 107),Z1393,Z1393⟩,⟨Z2401,Z7299,Z2401,Z2401⟩,Z3568⟩,⟨⟨Z699,(R Z5060 u84 84),Z699,Z699⟩,⟨(R u65 Z1703 65),(R Z5805 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),(R Z7594 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3775⟩,⟨⟨(R u65 Z853 65),Z5241,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R Z6907 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2951 121),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,Z5271,Z921,Z921⟩,⟨(R u120 Z2064 120),Z6941,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z320 71),(R Z4836 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,Z5591,Z1184,Z1184⟩,⟨Z2261,(R Z7130 u28 28),Z2261,Z2261⟩,Z3425⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4982 u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u29 Z1556 29),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2450 u107 107),(R Z7446 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6154,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7734 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4555 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),Z5298,(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u121 Z2128 121),(R Z6982 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4859 u76 76) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u121 Z1277 121),(R Z5620 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2318 u61 61),(R Z7205 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3471⟩,⟨⟨Z632,(R (R Z5006 u38 38) u102 102),Z632,Z632⟩,⟨Z1606,(R (R Z5742 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2484,(R Z7523 u28 28),Z2484,Z2484⟩,Z3690⟩,⟨⟨Z780,(R Z5156 u84 84),Z780,Z780⟩,⟨(R u116 Z1852 116),(R Z6494 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7777,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3898⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4733 u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1104,(R (R Z5454 u38 38) u102 102),Z1104,Z1104⟩,⟨Z2183,Z7060,Z2183,Z2183⟩,Z3257⟩,⟨⟨(R u65 Z421 65),(R Z4883 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R (R Z5661 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u62 Z2354 62),(R Z7254 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨(R Z678 u30 30),Z5031,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1656 u128 128),Z5778,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7549,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3739⟩,⟨⟨Z811,(R Z5182 u84 84),Z811,Z811⟩,⟨(R u117 Z1911 117),Z6889,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2868,(R (R Z4079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4762 u76 76) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1143 7),(R Z5479 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z7086,Z2245,Z2245⟩,Z3375⟩,⟨⟨Z484,(R Z4920 u84 84),Z484,Z484⟩,⟨(R (R Z1443 u76 76) u90 90),Z5682,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2406,Z7316,Z2406,Z2406⟩,Z3575⟩,⟨⟨Z703,(R Z5066 u84 84),Z703,Z703⟩,⟨Z1726,Z5823,Z1726,Z1726⟩,⟨Z2629,Z7601,Z2629,Z2629⟩,Z3782⟩,⟨⟨(R u26 Z873 26),Z5248,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2012 71),Z6919,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5279 u107 107),Z938,Z938⟩,⟨(R u120 Z2076 120),(R Z6949 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z325 71),(R Z4842 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2280,Z7138,Z2280,Z2280⟩,Z3433⟩,⟨⟨Z550,(R (R Z4991 u38 38) u102 102),Z550,Z550⟩,⟨Z1578,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1578,Z1578⟩,⟨Z2454,Z7470,Z2454,Z2454⟩,Z3641⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6294,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7743 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4592 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1053 117),Z5431,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2141,(R Z6997 u28 28),Z2141,Z2141⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4863 u76 76),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5632,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2322,(R Z7217 u28 28),Z2322,Z2322⟩,Z3491⟩,⟨⟨(R Z650 u93 93),(R Z5012 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5753 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z7528 u28 28),Z2491,Z2491⟩,Z3696⟩,⟨⟨Z788,(R (R Z5160 u84 84) u107 107),Z788,Z788⟩,⟨(R u116 Z1856 116),(R Z6550 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2850 u56 56),Z7833,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R Z4740 u38 38) u76 76) u102 102),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1119,(R (R Z5458 u38 38) u102 102),Z1119,Z1119⟩,⟨Z2188,Z7068,Z2188,Z2188⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4889 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5666,Z1384,Z1384⟩,⟨(R u62 Z2367 62),Z7261,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3545⟩,⟨⟨Z684,Z5037,Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z5790 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7568 u28 28),Z2560,Z2560⟩,Z3754⟩,⟨⟨(R u1 Z827 1),(R (R Z5211 u38 38) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z6893,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2914 120),Z4091⟩⟩,⟨⟨⟨Z290,(R Z4776 u76 76),Z290,Z290⟩,⟨(R u7 Z1149 7),Z5483,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2249,Z7090,Z2249,Z2249⟩,Z3382⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4928 u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u29 Z1461 29),Z5688,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2425,(R Z7401 u28 28),Z2425,Z2425⟩,Z3593⟩,⟨⟨(R u7 Z710 7),(R Z5090 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z5838,Z1752,Z1752⟩,⟨(R u116 Z2643 116),Z7627,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3825⟩,⟨⟨(R u26 Z881 26),Z5252,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u71 Z2019 71),Z6924,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121),Z4215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26382 ok26382)
