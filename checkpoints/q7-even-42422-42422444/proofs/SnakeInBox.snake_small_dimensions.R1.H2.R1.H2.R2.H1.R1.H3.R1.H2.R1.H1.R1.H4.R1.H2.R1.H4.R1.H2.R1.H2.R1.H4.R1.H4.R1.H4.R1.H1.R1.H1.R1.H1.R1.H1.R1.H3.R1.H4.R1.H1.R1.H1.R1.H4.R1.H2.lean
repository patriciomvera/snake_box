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
private def s41529 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 7969885242734605287460) (lf 90117)) (node (lf 2885984291) (lf 109961632350236) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 12885606464) (lf 15369674949) (lf 15369674949)) (node (lf 1099005867796758692) (lf 1103500666968145956) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9740205152083120300038) (lf 3506533) (lf 7969885260326791331908) (lf 9740205152083120300038)) (node (lf 90068884532267569981440010) (lf 954873077803057192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772278987) (lf 9150639019429028773972) (lf 15772278987) (lf 15772278987)) (node (lf 109412288176133265261609002) (lf 134704671424600) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1812111379) (lf 126453166161960) (lf 1812111379) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 954857684774584364) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544200349672429617172) (lf 1130500272620437512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2023543) (lf 828747002958528520) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897477251082) (lf 15301640203) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12684992669) (lf 9150593966940080570422) (lf 12684992669) (lf 12684992669)) (node (lf 6510321755) (lf 1103490770289606676) (lf 6510321755) (lf 6510321755)) (node (lf 3211535) (lf 7969759128750899150860) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3162439) (lf 1071957877524906022) (lf 1597573)) (node (lf 6778298403) (lf 8412697168098940895260) (lf 6778298403) (lf 6778298403)) (node (lf 927851487757353094) (lf 8412670170690432434248) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108608413863) (lf 1103489671985922086) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652990688889487364) (lf 3482023) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 119852807929896) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 1117018059967332438) (lf 909391) (lf 909391)) (node (lf 13503516619794991923246) (lf 1103509464806129726) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704425477) (lf 12214919222) (lf 5704425477) (lf 5704425477)) (node (lf 417811) (lf 8486529189186280128556) (lf 417811) (lf 417811)) (node (lf 65427317907479) (lf 1130531058946473992) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775325369) (lf 7969786148149640167432) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1279072873654468620) (lf 1008892084880736284) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 864796144030826654) (lf 981894675969933370) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269373646) (lf 138001058545686) (lf 123160269373646) (lf 123160269373646)) (node (lf 3162395) (lf 882806691967041556) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 8781650071668893925418) (lf 4630585349)) (node (lf 1368103) (lf 94563771711528) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 8634085142770878251080) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1130507971483648042) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647215) (lf 3375485) (lf 647215) (lf 647215)) (node (lf 846773498580123812) (lf 1117018059967332392) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 184724396556360) (lf 128657491050586) (lf 184724396556360) (lf 184724396556360)) (node (lf 15973810352) (lf 1103503967784779846) (lf 15973810352) (lf 15973810352))) (node (node (lf 10671546515) (lf 109960223178824) (lf 10671546515) (lf 10671546515)) (node (lf 65425170161687) (lf 7379562420672666271798) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709622493385) (lf 1103478675124649996) (lf 123709622493385) (lf 123709622493385)) (node (lf 208915397443676) (lf 8191237149027105013768) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 4228112407) (lf 7084369465202851627036) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1026940568519524410) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130493676758532122) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 972878684648833046) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3440987) (lf 972885284000301124) (lf 13221798021)) (node (lf 57727112241189) (lf 12214255656) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 14227783764) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 1130512369932877872) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7600842271574581133446) (lf 85771235803164) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 100067101294636) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 136355146301546) (lf 14698586323) (lf 14698586323)) (node (lf 2007251) (lf 1130534362850115672) (lf 2007251) (lf 2007251))) (node (node (lf 14563844233) (lf 125351037157387) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651925142) (lf 8412670160794827784246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398212635) (lf 1103464382010146836) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 7379562406379015110684) (lf 1581215) (lf 1581215)) (node (lf 55531042021443) (lf 900825484362317888) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930162520101) (lf 1130494776941264932) (lf 59930162520101) (lf 59930162520101)) (node (lf 3244337) (lf 828755800930730020) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3350935) (lf 8560262117887677497380) (lf 286727)) (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 119859653066816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273252903) (lf 1130531060825522212) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1138699) (lf 3457383) (lf 8560262136579375169606) (lf 1138699)) (node (lf 129204361715875) (lf 1026930672914726952) (lf 129204361715875) (lf 129204361715875)) (node (lf 129207314768067) (lf 1026940568519524438) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411765419) (lf 134705745166440) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 1105960) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 8634031084182186917932) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098997070630109380) (lf 1103489669972656136) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 7305649318299359805448) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407194820755) (lf 15704342539) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356244527) (lf 125356540198966) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321693) (lf 1130525562193559572) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 972878683977744396) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3293511) (lf 8560181054193896308774) (lf 1597575)) (node (lf 6778331173) (lf 8486511165991677591580) (lf 6778331173) (lf 6778331173)) (node (lf 1035941177349128326) (lf 981894675970048072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 1130514568285077542) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11611021453) (lf 3506547) (lf 11611021453) (lf 11611021453)) (node (lf 11068532859376786292772) (lf 136347495612456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 1117021358502264918) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 1103490773510832196) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670547) (lf 9060401210) (lf 117108525670547) (lf 117108525670547)) (node (lf 100067571941522) (lf 128654404042796) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348821) (lf 666609718919331852) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 891813890416492552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537361549) (lf 1116978477548240924) (lf 10537361549) (lf 10537361549)) (node (lf 21475369022) (lf 13422362682) (lf 21475369022) (lf 21475369022)) (node (lf 123160269275294) (lf 1103490770423824406) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293467) (lf 7969885233938512265236) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3473749) (lf 909828291610361904) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1053936877918584872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 9150611991234194735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 1130514568553513002) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302673) (lf 3473789) (lf 1302673) (lf 1302673)) (node (lf 846773498580074636) (lf 1117021358502264872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1513262256589701136) (lf 9150612004428334268512) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 974931) (lf 1103512763877933126) (lf 974931) (lf 974931))) (node (node (lf 1237141) (lf 13422878792) (lf 1237141) (lf 1237141)) (node (lf 105015777091751) (lf 8486367065097252634678) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564368585) (lf 1130507969470382092) (lf 14564368585) (lf 14564368585)) (node (lf 3162371) (lf 8191246156226359771144) (lf 3162371) (lf 3162371))) (node (node (lf 1302679) (lf 8043600157037493141532) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 1035951066443415610) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 134702523695130) (lf 15504023779) (lf 15504023779)) (node (lf 3457321) (lf 8560262110191096102934) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3277151) (lf 999907981276201030) (lf 319495)) (node (lf 26940786647049) (lf 5771837480) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044953874296258756) (lf 119860995244116) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016073) (lf 1130522265537675312) (lf 16712016073) (lf 16712016073))) (node (node (lf 139277) (lf 100059182333963) (lf 139277) (lf 139277)) (node (lf 11745452199) (lf 1053936877918699564) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1130484879457419272) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 1130534363923857512) (lf 2023635) (lf 2023635))) (node (node (lf 1777849) (lf 1106006) (lf 1777849) (lf 1777849)) (node (lf 12953526455) (lf 116560447045686) (lf 12953526455) (lf 12953526455)) (node (lf 50033349713947) (lf 1103472078591655956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 1581213) (lf 8265006121918684200988) (lf 1581213) (lf 1581213)) (node (lf 11953940559313576148996) (lf 954868679890862144) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162274341) (lf 1130500274499485732) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 7969786164642314584102) (lf 286739)) (node (lf 11476983971) (lf 981870486714236956) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 123158187999296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798918) (lf 1130496976098770982) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 1053936882281627786) (lf 116554004594728) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13557596300) (lf 14630469718) (lf 13557596300) (lf 13557596300)) (node (lf 1126030764498567338) (lf 1130511271360757822) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 1035922479141011500) (lf 12953460909) (lf 12953460909)) (node (lf 1098997070629994644) (lf 1103492968507588616) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130743) (lf 7305658325498614562824) (lf 16712130743) (lf 16712130743))) (node (node (lf 981870491076804746) (lf 16643981323) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 34638576148527) (lf 900825483422728250) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690001999) (lf 1103472078725873686) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277077) (lf 8191264172823892541452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3195211) (lf 855785095679164458) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 8634103132980131954716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 1117002666804428872) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394310) (lf 1130525563401519142) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6346382602072256233604) (lf 3408249) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 1117012562409111592) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 1130525565414785092) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 1105978) (lf 117108525670533) (lf 117108525670533)) (node (lf 169328146415636) (lf 100061329965110) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769431) (lf 1103466580496564236) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007723) (lf 1044936277747367944) (lf 1007723) (lf 1007723))) (node (node (lf 10537312397) (lf 7379472334386467536924) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 1053958868151468090) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510321753) (lf 1103500666028621846) (lf 6510321753) (lf 6510321753)) (node (lf 3490077) (lf 828752501456273430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 7969885249331675054128) (lf 10000343173)) (node (lf 127005875364007) (lf 900819985864507432) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745161) (lf 126457259802696) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 1130531061228175402) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433739) (lf 9060024331) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 7084369473998944649260) (lf 4228259887) (lf 4228259887)) (node (lf 5704933443) (lf 128657893703776) (lf 5704933443) (lf 5704933443)) (node (lf 1007667) (lf 1103509465611436106) (lf 1007667) (lf 1007667))) (node (node (lf 1515671) (lf 116557561380948) (lf 1515671) (lf 1515671)) (node (lf 135802102669463) (lf 8265042165009354391606) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711950553) (lf 1130512367516958732) (lf 16711950553) (lf 16711950553)) (node (lf 3252619) (lf 8560262102494514708488) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 8633895967397272535068) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1035953265466703930) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 1130512368456482842) (lf 15772475619) (lf 15772475619)) (node (lf 3244331) (lf 891813891624452122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1071967774337515594) (lf 1368199)) (node (lf 10920940892388331929636) (lf 128649974464552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1044953874296242312) (lf 9150593983432754987092) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 61030211084331) (lf 1130531061630828592) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 9731940489) (lf 9060401192) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 1130488177992351752) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056371) (lf 7969624018563054534664) (lf 2056371) (lf 2056371))) (node (node (lf 50029859676187) (lf 14630838362) (lf 50029859676187) (lf 50029859676187)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1130496974890811412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 8559955859918876213260) (lf 3293449) (lf 3293449))) (node (node (lf 15101075613) (lf 105563585773596) (lf 15101075613) (lf 15101075613)) (node (lf 14295802051) (lf 8486457142587358347328) (lf 14295802051) (lf 14295802051)) (node (lf 13134568224772871192612) (lf 1103486373316771876) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 855785095276511268) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 909828290939273254) (lf 1106053)) (node (lf 15235113123) (lf 1053928081825906716) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 128655746220096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 101166210834470) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3244399) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1035944469373550632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1117015860944044118) (lf 1695823) (lf 1695823)) (node (lf 7315742765) (lf 1130514569895690302) (lf 7315742765) (lf 7315742765))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8412724198492798189612) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 1130522262853320712) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693419988264484952) (lf 828755799051681800) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 51129237069845) (lf 900805692213231644) (lf 51129237069845) (lf 51129237069845)) (node (lf 864796144030826654) (lf 1026926274868150330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 1130496975025029142) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 828752501322055700) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969876238833885413418) (lf 1089541)) (node (lf 125355869642914) (lf 136349911810076) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528713) (lf 8634058121173113978952) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1103478677137915946) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (node (lf 103915728511141) (lf 1117015860944044072) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 16040927409) (lf 1103492972668338246) (lf 16040927409) (lf 16040927409))) (node (node (lf 10256777031044682629126) (lf 1008911878707740736) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307680279) (lf 1035927976698921014) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426865737) (lf 1103473177566429196) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056411) (lf 8191210127429340741640) (lf 2056411) (lf 2056411))) (node (node (lf 1302559) (lf 8486276978811053899804) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 125351037157434) (lf 12953559225) (lf 12953559225)) (node (lf 1859683) (lf 1130531059885998102) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 999903583229689918) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1026920777309929512) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 1008922871206690900) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835916005) (lf 138001058758704) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695879) (lf 85770966990876) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8264961094718503436332) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 128658162139236) (lf 5839151123) (lf 5839151123)) (node (lf 13651140118577370775602) (lf 1103503968992739416) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1220745) (lf 119855827861590) (lf 1220745) (lf 1220745)) (node (lf 135802505322663) (lf 109963377180726) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 1130525561656688652) (lf 52233044189259) (lf 52233044189259)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1026906483658801180) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 15435874362) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130525562596212762) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 8191237178713918963774) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 981890277923356712) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175328513094792527882) (lf 9150611997831264501844) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 61030076801067) (lf 134703329247300) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 11879456905) (lf 125353386082344) (lf 11879456905) (lf 11879456905)) (node (lf 35737416605737) (lf 8265042159511796252716) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995510293) (lf 1130494775062216712) (lf 51132995510293) (lf 51132995510293)) (node (lf 9224480056518695862450) (lf 8559955857719852957704) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 15033491552) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 9150566945342316298294) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1126021967331868874) (lf 138001058529300) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301))) (node (node (lf 15101075601) (lf 8412616103305648078876) (lf 15101075601) (lf 15101075601)) (node (lf 15369576645) (lf 1008911876090413120) (lf 15369576645) (lf 15369576645)) (node (lf 1099005867797004484) (lf 1103490771363348516) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3522871) (lf 1044936279626416164) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3244351) (lf 8191246171619522560036) (lf 155653)) (node (lf 2886000675) (lf 954848888681562140) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 8412697187890150195264) (lf 14295801989) (lf 14295801989)) (node (lf 1892455) (lf 1103503965503078436) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3539301) (lf 8560181070686570725444) (lf 13490004101)) (node (lf 96218878664867) (lf 109956934729768) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698504387) (lf 128657088397396) (lf 14698504387) (lf 14698504387)) (node (lf 109412288176133265261412394) (lf 138003206307928) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5570207763) (lf 128652189450280) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 8043735273822407524396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 134702523547656) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147495) (lf 7305604282303086018568) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 15436144742) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565801250972) (lf 123157516910646) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241869909) (lf 1130512368053829652) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 7969786150348663422988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3211591) (lf 8191210143922015158310) (lf 1138823)) (node (lf 3020234789) (lf 9150566931048665137180) (lf 3020234789) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 8486457146985404858440) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526599) (lf 1103490771497566246) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652997285959254020) (lf 3359091) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 123151745466408) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 15301640278) (lf 5302214727) (lf 5302214727)) (node (lf 1648378493627121710) (lf 1130531062570352702) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10182981046450943836164) (lf 12214255627) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 9150611975841031946284) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1103512759717183496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136904835801273) (lf 8191147077034557440008) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478164980977407000588) (lf 1026906483658653724) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015575691422) (lf 1008916274136809530) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708908190) (lf 1130507970141470742) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195163) (lf 891813891221798932) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 855785096081817648) (lf 1409392645)) (node (lf 56628540153895) (lf 1008900880973791272) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028805) (lf 9150593976835685220424) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 1130511270018580522) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044590002182) (lf 3391869) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 15301640232) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513262256589701136) (lf 136354072559706) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 1900720) (lf 1130525565549002822) (lf 1900720) (lf 1900720))) (node (node (lf 12282159251) (lf 1008916276754251848) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1130500272888872972) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056381) (lf 8560172030501967134728) (lf 2056381) (lf 2056381))) (node (node (lf 6375596055) (lf 7379517370382741323804) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1053962166686400570) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 1130494776270176282) (lf 6913024035) (lf 6913024035)) (node (lf 3309863) (lf 999900282413105174) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1044942878038360132) (lf 1105927)) (node (lf 26940786663433) (lf 105557411708968) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 8265123246295321624660) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016101) (lf 1103492971191943216) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187857) (lf 10470088732) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 954857684640153644) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1103458883646619656) (lf 14295916739) (lf 14295916739)) (node (lf 2007219) (lf 1103509466953613406) (lf 2007219) (lf 2007219))) (node (node (lf 14564139157) (lf 125353654517846) (lf 14564139157) (lf 14564139157)) (node (lf 9076626847213796245654) (lf 8486457137089800208438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905995) (lf 1130485979774369812) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 1843359) (lf 7822284264148849655836) (lf 1843359) (lf 1843359)) (node (lf 55531042054213) (lf 8265042170506912530496) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930430971973) (lf 1103475378200330276) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309873) (lf 7010528450110397169700) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 828755801064947750) (lf 155659)) (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 1103512761596231716) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 106507) (lf 3228009) (lf 8781623065464292442182) (lf 106507)) (node (lf 783720904639398026) (lf 1035937872303685672) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634058124478159274122) (lf 1035947767908483158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 134706147819630) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 327691) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 9150539918246993887276) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070630109332) (lf 1130511267736879112) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7986798647) (lf 7969732104954111623176) (lf 7986798647) (lf 7986798647))) (node (node (lf 711654513434574986) (lf 15704612970) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356244511) (lf 126456051843126) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 1103509461987557396) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 1044936278015803404) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3342663) (lf 8191327237512327004198) (lf 1204363)) (node (lf 3020201989) (lf 9150593952646429409308) (lf 3020201989) (lf 3020201989)) (node (lf 1646665) (lf 1008916274136924232) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 1103500667102363686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10537246853) (lf 3539315) (lf 10537246853) (lf 10537246853)) (node (lf 11068532857727317475340) (lf 704552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 15704342614) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 1130512371275055172) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 119856096297018) (lf 10537312389) (lf 10537312389)) (node (lf 3422855189) (lf 136350985551916) (lf 3422855189) (lf 3422855189)) (node (lf 48934106603593) (lf 1130484879725854732) (lf 48934106603593) (lf 48934106603593)) (node (lf 9187586568371679461560) (lf 909828288926007304) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12684861595) (lf 10469310492) (lf 12684861595) (lf 12684861595)) (node (lf 175926223028272) (lf 1008922871206674490) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610177917086) (lf 1130512368188047382) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375389) (lf 8560181044298291658772) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 972878686393663536) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 125357748158536) (lf 7047159881) (lf 7047159881)) (node (lf 66527500738633) (lf 1103500667370799146) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 3506557) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 15704342568) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 125359358771296) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1130534361642156102) (lf 974899) (lf 974899))) (node (node (lf 10134659209) (lf 13422362635) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 105565330604086) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 1103489670241091596) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 8560181037701221892104) (lf 3187075) (lf 3187075))) (node (node (lf 1564831) (lf 8264961085922410414108) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1053965465221333050) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 138001058578458) (lf 15772459235) (lf 15772459235)) (node (lf 3522857) (lf 828753601236353050) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3318163) (lf 1044943977549987910) (lf 581639)) (node (lf 57727649128485) (lf 119852807700520) (lf 57727649128485) (lf 57727649128485)) (node (lf 972888033719779464) (lf 8412724220483030745172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1117020816129425608) (lf 1103503966308384816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288473609) (lf 9060171816) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1116987273641410604) (lf 12819226795) (lf 12819226795)) (node (lf 981901281160872082) (lf 1103464381204840456) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 14564139145) (lf 704523) (lf 14564139145) (lf 14564139145)) (node (lf 136902151184567) (lf 981884780365398070) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961290) (lf 1103473178103300116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 1843357) (lf 8412580074508629049372) (lf 1843357) (lf 1843357)) (node (lf 11953940565910645915652) (lf 8043735284817523802176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134568226422340206660) (lf 134702523777060) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3424565) (lf 7010555471708161441828) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 855785095410728998) (lf 548883)) (node (lf 12013854883) (lf 1008892084881113116) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 8634103152771341254720) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798886) (lf 1103478676869480486) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 1053937981793255562) (lf 981901273039798312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1654924) (lf 1026943867054456918) (lf 1654924) (lf 1654924)) (node (lf 1126029114627145898) (lf 1103490773108179006) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 11543429164) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1130514566271811592) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 7969741112153366380552) (lf 16577781943) (lf 16577781943))) (node (node (lf 981871590588432522) (lf 774704900767809564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 954868679756480570) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001951) (lf 1130493676490096662) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326229) (lf 8560262104693537964044) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3244363) (lf 882806693443436586) (lf 1597587)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 13422477384) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266394278) (lf 1130531060959739942) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 139275) (lf 3424633) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 14630469672) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 123159932829786) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 1103509465208782916) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848892909928580) (lf 475147) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 20669825044) (lf 981884780365168694) (lf 20669825044) (lf 20669825044)) (node (lf 66526426882121) (lf 1130488178260787212) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007707) (lf 1071957875511640072) (lf 1007707) (lf 1007707))) (node (node (lf 12684861581) (lf 7822194192156302082076) (lf 12684861581) (lf 12684861581)) (node (lf 12953575609) (lf 1117009263874179130) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348696) (lf 1103503964563554326) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522845) (lf 7305649325995941199894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074084997) (lf 3424599) (lf 8560262124484747264048) (lf 11074084997)) (node (lf 819750800901554310) (lf 954863182198259752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99135754527523827993837576) (lf 128656283091016) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 1103512761998884906) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1695883) (lf 100064618266635) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 5704933395) (lf 136354475212896) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 1130531063375659082) (lf 811091) (lf 811091))) (node (node (lf 1777815) (lf 1008922873824018516) (lf 1777815) (lf 1777815)) (node (lf 105015642841255) (lf 8486403093894271664182) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 1103492968776024076) (lf 16711885001) (lf 16711885001)) (node (lf 3260675) (lf 8781623031379431981064) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 1053967664244621370) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 1130514567479771162) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 999900282681540634) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3440993) (lf 999917876880851032) (lf 1630343)) (node (lf 10920940888539839889416) (lf 136347495383080) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 59930565173323) (lf 1130534360165761072) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1187981) (lf 9328836648) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 8633941012189639344172) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1103472077786349576) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795))) (node (node (lf 50029725442067) (lf 14630469643) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576115739) (lf 12214517814) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610245066907) (lf 1103478675661520916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 8781316788803793485836) (lf 3326217) (lf 3326217))) (node (node (lf 1581201) (lf 7822320292945868685340) (lf 1581201) (lf 1581201)) (node (lf 15369543875) (lf 8634031095177303195712) (lf 15369543875) (lf 15369543875)) (node (lf 13134568226422339960868) (lf 1130507971080994852) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3359031) (lf 882806693040783396) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 972878685722574886) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1116978477548617756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 136352327729216) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407277777095) (lf 138001058676774) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 59926672416811) (lf 1053958868151468072) (lf 59926672416811) (lf 59926672416811)) (node (lf 647243) (lf 15033172054) (lf 647243) (lf 647243)) (node (lf 7315693613) (lf 1103500668712976446) (lf 7315693613) (lf 7315693613))) (node (node (lf 1946329107) (lf 100064618528822) (lf 1946329107) (lf 1946329107)) (node (lf 450611) (lf 8486511174787770613804) (lf 450611) (lf 450611)) (node (lf 48934106488855) (lf 1103503963624030216) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161192) (lf 7305676339897124077576) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 51129237020685) (lf 954848888546983964) (lf 51129237020685) (lf 51129237020685)) (node (lf 105565935550638) (lf 1053947873035026490) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913148743045081579550) (lf 1103478675795738646) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277079) (lf 7969732111551181389844) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3211601) (lf 7969885246033140170794) (lf 872488965)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 9150566955237920948296) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870067985174806694) (lf 1130500274902138922) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253963) (lf 3539321) (lf 253963) (lf 253963)) (node (lf 97318390243469) (lf 15033172008) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 8634112174264247173210) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1949928) (lf 1130514570432561222) (lf 1949928) (lf 1949928))) (node (node (lf 10256777044238822162438) (lf 12886007872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 30239992635415) (lf 1053942375476838454) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 1130494775330652172) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007725) (lf 8560145008904202862600) (lf 1007725) (lf 1007725))) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 128649974693946) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1103512760656707606) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 828759098526138390) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3342681) (lf 1044939579503476798) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1035927976698888232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906183) (lf 1026937269984608340) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608659657) (lf 1103486374122078256) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433759) (lf 819740897712504839) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8412535047308448284716) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 136354743648356) (lf 6107586627) (lf 6107586627)) (node (lf 2023669) (lf 1130525566756962392) (lf 2023669) (lf 2023669))) (node (node (lf 1515669) (lf 123154362794070) (lf 1515669) (lf 1515669)) (node (lf 135801968320663) (lf 954863182332723254) (lf 135801968320663) (lf 135801968320663)) (node (lf 52233044189211) (lf 1103509461450686476) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326211) (lf 6051198665889813790732) (lf 3326211) (lf 3326211))) (node (node (lf 1302685) (lf 1053928081825677340) (lf 1302685) (lf 1302685)) (node (lf 15235375299) (lf 15704342586) (lf 15235375299) (lf 15235375299)) (node (lf 59930430972003) (lf 1130531060154433562) (lf 59930430972003) (lf 59930430972003)) (node (lf 3522861) (lf 7305658340891777351716) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 7969885257028256448574) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 1035933474257109032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328519692063694858) (lf 125358553464916) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076604459) (lf 134703463465030) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1450129) (lf 125351036780555) (lf 1450129) (lf 1450129)) (node (lf 26941055115281) (lf 8486403088396713525292) (lf 26941055115281) (lf 26941055115281)) (node (lf 12544200349672429731908) (lf 1103475376321282056) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2040053) (lf 828744803935240200) (lf 2040053) (lf 2040053))) (node (node (lf 50031738707987) (lf 15033171979) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 119858981978166) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1126021967331868826) (lf 1103486372243030036) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260685) (lf 828753600296828940) (lf 3260685) (lf 3260685))) (node (node (lf 1008911880251736208) (lf 8486403079600620503068) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 13490495621) (lf 1026926274868330560) (lf 13490495621) (lf 13490495621)) (node (lf 1099005867797004452) (lf 1130512369127571492) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3359035) (lf 1071957877390688292) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3277119) (lf 8560181053094384680996) (lf 286725)) (node (lf 3422871587) (lf 8043735265026314502172) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 8486484164185122619456) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616135) (lf 1130525563267301412) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 13490069641) (lf 3359079) (lf 8560262135479863541828) (lf 13490069641)) (node (lf 129204361732267) (lf 981894675969933352) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772246211) (lf 136353669906516) (lf 15772246211) (lf 15772246211)) (node (lf 109412288167125515646877738) (lf 134705074077790) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1812127763) (lf 136348502523944) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681310224) (lf 8265096202707324796972) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 138001058430984) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147479) (lf 7969687068957837836296) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407194837147) (lf 15435874315) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 8486529194683838267446) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 1130514567077117972) (lf 6241869853) (lf 6241869853)) (node (lf 3260687) (lf 855785093665898508) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3227975) (lf 7969885243834116915238) (lf 1204359)) (node (lf 55528357437477) (lf 119857237147676) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 9150539933640156676168) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526567) (lf 1130512369261789222) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 125351037157416) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 1117019159478976598) (lf 6375989323) (lf 6375989323)) (node (lf 1648378493358686254) (lf 1103512763341062206) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10537312403) (lf 116553870163975) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 125355869110316) (lf 12282388643) (lf 12282388643)) (node (lf 103367511405016791359471638) (lf 1130534357481406472) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521933528) (lf 855785093397463048) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1279072873654419468) (lf 1035913683047612444) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 1035937872303685690) (lf 1581121) (lf 1581121)) (node (lf 123160269373598) (lf 1103489670912180246) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244315) (lf 1044936278552674324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 882806693846089776) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 123158724870216) (lf 4899512329) (lf 4899512329)) (node (lf 66527500755017) (lf 1103490771766001706) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 3416479) (lf 1187979) (lf 1187979)) (node (lf 846773498580123788) (lf 1117019159478976552) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 184723188547600) (lf 8486529217773582450784) (lf 184723188547600) (lf 184723188547600)) (node (lf 1007735) (lf 1103509465343000646) (lf 1007735) (lf 1007735))) (node (node (lf 12282224791) (lf 1035937874518523976) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 8265006136212335362102) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 134702523580428) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 7453376393276635529224) (lf 2007229) (lf 2007229))) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 14630469690) (lf 5033730115) (lf 5033730115)) (node (lf 7181459523) (lf 1130496975293464602) (lf 7181459523) (lf 7181459523)) (node (lf 3326247) (lf 1044936278686892054) (lf 3326247) (lf 3326247)))) (node (node (node (lf 73735) (lf 3162463) (lf 909835988728627270) (lf 73735)) (node (lf 57727649128487) (lf 109955995090984) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 8412697198885266473044) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1130514568956166192) (lf 15638241481) (lf 15638241481))) (node (node (lf 1140957193) (lf 10469212171) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 981879282807029804) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130480481410842632) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 1130531064717836382) (lf 2056439) (lf 2056439))) (node (node (lf 1515657) (lf 126450683002891) (lf 1515657) (lf 1515657)) (node (lf 9076653869361651826838) (lf 8634031089679745056822) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1103466581033435156) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 7010429357724455305228) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 864776896133988380) (lf 15101075615) (lf 15101075615)) (node (lf 55531042021381) (lf 8412616123096857378880) (lf 55531042021381) (lf 55531042021381)) (node (lf 59930430971941) (lf 1130496975964553252) (lf 59930430971941) (lf 59930430971941)) (node (lf 3326257) (lf 7305676355290286866468) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 828759099599880230) (lf 286731)) (node (lf 12013838499) (lf 8634031075386093895708) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 8634085138372831739968) (lf 56630687899719) (lf 56630687899719)) (node (lf 65428391780391) (lf 1130534359360454692) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 221195) (lf 3309929) (lf 8560289158177139441734) (lf 221195)) (node (lf 8633859947400709554314) (lf 1117002666804314152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13624713357) (lf 1053962166686400598) (lf 13624713357) (lf 13624713357)) (node (lf 1126030764498763978) (lf 138004682702958) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 14161191059) (lf 1138728) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 116559775957036) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 1103490769484300296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986667575) (lf 8191093033839028895752) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 16643981319) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356211759) (lf 128655075131446) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3457353) (lf 828759099868315690) (lf 1335435)) (node (lf 6778363941) (lf 123155772080156) (lf 6778363941) (lf 6778363941)) (node (lf 4899528773) (lf 1026930672914841672) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 1130522264866586662) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988677) (lf 3252619) (lf 11610988677) (lf 11610988677)) (node (lf 11068532859376786243596) (lf 1008926169741606952) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 16643981398) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 1103492972534120516) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295474325) (lf 125351036928011) (lf 14295474325) (lf 14295474325)) (node (lf 20669939748) (lf 900819985864540214) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882133) (lf 1103464381473275916) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121530463204868280) (lf 972878683709308936) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 86322065875085) (lf 6715389547731715719196) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369008) (lf 1026937269984591930) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 1103492969447112726) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 1044936280431722544) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 11543085096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286921) (lf 8634112164368642523208) (lf 5973286921) (lf 5973286921)) (node (lf 66527500738601) (lf 1130522265135022122) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 16643981352) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 126458870415456) (lf 5839167571) (lf 5839167571)) (node (lf 1007715) (lf 1103500669518282826) (lf 1007715) (lf 1007715))) (node (node (lf 14563860629) (lf 13422911560) (lf 14563860629) (lf 14563860629)) (node (lf 101717107859607) (lf 7822320307239519846454) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 1130511268005314572) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 7969903241739952013320) (lf 3195139) (lf 3195139))) (node (node (lf 1826975) (lf 8412535038512355262492) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 1117015860944044090) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1130507970409906202) (lf 15369789635) (lf 15369789635)) (node (lf 3162411) (lf 828759098794573850) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3342687) (lf 1071965575314260038) (lf 1122439)) (node (lf 57727112224777) (lf 123151745237032) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044945627757707400) (lf 8486511196778003169364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1925227) (lf 1130525564072607792) (lf 1925227) (lf 1925227))) (node (node (lf 139273) (lf 109960223064104) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 11543199788) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1130485978969063432) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 828739306377019400) (lf 2056419) (lf 2056419))) (node (node (lf 972878684649324680) (lf 1138774) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711622839) (lf 1008906378532274230) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 7969660049559096819724) (lf 3227913) (lf 3227913))) (node (node (lf 12953297041) (lf 8486367050803601473564) (lf 12953297041) (lf 12953297041)) (node (lf 11953940565910847266820) (lf 8265096213702441074752) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13134568226422340206628) (lf 101166076616740) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3473717) (lf 7305703376888051138596) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 882806693175001126) (lf 548899)) (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 125357211287616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214755541699262988326) (lf 1130500274633703462) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1008922871206674472) (lf 1417261) (lf 1417261)) (node (lf 13557596300) (lf 1035951066443415638) (lf 13557596300) (lf 13557596300)) (node (lf 9224444022773874507946) (lf 1130512370872401982) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 14161240211) (lf 11543085067) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 8265123224305089069100) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 1103500665089097736) (lf 52232775721031) (lf 52232775721031)) (node (lf 136356019617974) (lf 8191102041038283653128) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1286173) (lf 819740897712603164) (lf 1286173) (lf 1286173)) (node (lf 11732417495893667069982) (lf 981890277923356730) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909938767) (lf 1103473178237517846) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 8781623033578455236620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3293515) (lf 891813892698193962) (lf 1597603)) (node (lf 125905692565637) (lf 126454307012636) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973286983) (lf 8265123239698251857992) (lf 5973286983) (lf 5973286983)) (node (lf 8781695141208057757862) (lf 1103512761730449446) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (node (lf 95119232770189) (lf 1026943867054456872) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 8634103167064992415834) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 1103512763743715396) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237015) (lf 1138746) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1008906378532044854) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1103472078054785036) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007675) (lf 7305766411889671651336) (lf 1007675) (lf 1007675))) (node (node (lf 103914386137229) (lf 774704903586414620) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575601) (lf 14227767354) (lf 12953575601) (lf 12953575601)) (node (lf 15101321433) (lf 1130525562327777302) (lf 15101321433) (lf 15101321433)) (node (lf 3359011) (lf 828753600967917590) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 891817192172601406) (lf 13221568645)) (node (lf 1035923583015338118) (lf 100061329932328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 136352864600136) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282196222757367775272) (lf 1130534359763107882) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1302663) (lf 9060171787) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 7822239236948668891180) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150621013826612281444) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1103512764146368586) (lf 811059) (lf 811059))) (node (node (lf 14563860617) (lf 14228185172) (lf 14563860617) (lf 14563860617)) (node (lf 100617327796375) (lf 8633977046484216512566) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 1103500665357533196) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3285391) (lf 8560289124092278980616) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 864776894657544220) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 15301640250) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 1103500666297057306) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 1044936278955327514) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1044953873154637912) (lf 1122313)) (node (lf 1400875) (lf 475176) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 8486529211176512684116) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 134702926594110) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 11879456909) (lf 123154362794024) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 105564659515436) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 1130493675550572552) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859763) (lf 7305577260705321746440) (lf 1859763) (lf 1859763))) (node (node (lf 50031738724379) (lf 14630871130) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 8265123229802647207990) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 1130500273425743892) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 1843345) (lf 900805693153017884) (lf 1843345) (lf 1843345)) (node (lf 125908377182403) (lf 116561118134336) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425541) (lf 1103489671851704356) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 891813892295540772) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 999900283486847014) (lf 1204357)) (node (lf 1351717) (lf 10469687324) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 954873077937373256) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 1103486373450989606) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3309935) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1117009263874179112) (lf 24741897609229) (lf 24741897609229)) (node (lf 647239) (lf 1035953265466703958) (lf 647239) (lf 647239)) (node (lf 1957999) (lf 1103503967247908926) (lf 1957999) (lf 1957999))) (node (node (lf 5704425491) (lf 1008906381149601846) (lf 5704425491) (lf 5704425491)) (node (lf 483379) (lf 9150593961442522431532) (lf 483379) (lf 483379)) (node (lf 52232641470487) (lf 1130525561388253192) (lf 52232641470487) (lf 52232641470487)) (node (lf 206716307161176) (lf 828759097586614280) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1279038238836817932) (lf 85767678656540) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935550622) (lf 12885426234) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025195727) (lf 1130500273559961622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 828753600833699860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 8560199070791429079082) (lf 1409359877)) (node (lf 125355399856260) (lf 94561892663336) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166964745) (lf 119860189937736) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 134702523826218) (lf 1908841) (lf 1908841))) (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 1035953265466703912) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510207049) (lf 126458467762266) (lf 6510207049) (lf 6510207049)) (node (lf 15973810352) (lf 1103500669249847366) (lf 15973810352) (lf 15973810352))) (node (node (lf 10256777044239291965446) (lf 12885426187) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565960) (lf 1103475376589717516) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007709) (lf 7305793433487435923464) (lf 1007709) (lf 1007709))) (node (node (lf 4228112411) (lf 94568469331996) (lf 4228112411) (lf 4228112411)) (node (lf 12953526449) (lf 136347495612474) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1130534358420930582) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 855785094336987158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 1071961177267748926) (lf 11074183301)) (node (lf 26940786663461) (lf 1053942375476805672) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 1053958868151484500) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712016103) (lf 1130507971886301232) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695903) (lf 954848888546885643) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 8486322023603420708908) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 128658296356966) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 1103509466550960216) (lf 2056437) (lf 2056437))) (node (node (lf 1777813) (lf 123154631229526) (lf 1777813) (lf 1777813)) (node (lf 7010591510958326464662) (lf 8043735279319965663286) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1103512759985618956) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 1116978477548388380) (lf 12953313437) (lf 12953313437)) (node (lf 1613893) (lf 16643981370) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 1130534358689366042) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178801) (lf 7969741127546529169444) (lf 3178801) (lf 3178801)))) (node (node (node (lf 79791760605864921497911300) (lf 3424613) (lf 8560181067388035842110) (lf 79791760605864921497911300)) (node (lf 90068884478223274941366282) (lf 1053947873035026472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 9150621005030519259220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 138001998348358) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 35737416572945) (lf 9150485875051465343020) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544200349672429731860) (lf 1130496974085505032) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007269) (lf 7305586267904576503816) (lf 2007269) (lf 2007269))) (node (node (lf 85231410240267290920763402) (lf 15301640199) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953559213) (lf 8412724203990356328502) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331803290) (lf 1130507970007253012) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3326221) (lf 8191102043237306908684) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 8633977032190565351452) (lf 1335331) (lf 1335331)) (node (lf 125908377215173) (lf 1053947873035206720) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003056068993060733092) (lf 1103492970386636836) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391803) (lf 7305766427282834440228) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548869) (lf 3309887) (lf 8191327236412815376420) (lf 548869)) (node (lf 87650737709102135901454371) (lf 8265096193911231774748) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377182341) (lf 8634058116775067467840) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029942616103) (lf 1103509463061299236) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900799099506311300) (lf 3408231) (lf 8191327255104513048646) (lf 900799099506311300)) (node (lf 129204227498147) (lf 1008916274136809512) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772377291) (lf 1008926169741606998) (lf 15772377291) (lf 15772377291)) (node (lf 109412288176132714901618730) (lf 138003608961118) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 10134659219) (lf 136348770959400) (lf 10134659219) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 8412670155297269645356) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 119311307415701) (lf 1130507969201946632) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407060603027) (lf 15704580202) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 8634103147273783115830) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 1103500665894404116) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 891813890684928012) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3260743) (lf 8191246172719034187814) (lf 1335431)) (node (lf 2751766533) (lf 8412724189696705167388) (lf 2751766533) (lf 2751766533)) (node (lf 1035941177416278150) (lf 116561655005256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 127008828350631) (lf 1103492970520854566) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10537279629) (lf 3473779) (lf 10537279629) (lf 10537279629)) (node (lf 59926403915789) (lf 126450683002920) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731147) (lf 15435874390) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 1130534361105285182) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408787) (lf 5771837447) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 126455380754476) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1103463281961631756) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 882806691161735176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10537361557) (lf 1053928081825529884) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 1117002666804314170) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1130511268676403222) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277083) (lf 7969849205141493235732) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 891813893100847152) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1035922479140667432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 8486529204579442917448) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 1130512369530224682) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 3441021) (lf 1187975) (lf 1187975)) (node (lf 846771849111306380) (lf 15435874344) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 184724396556304) (lf 8634103170363527299168) (lf 184724396556304) (lf 184724396556304)) (node (lf 974947) (lf 1130531063107223622) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 13422362631) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 8412580088802280210486) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762026697) (lf 1103486371706159116) (lf 136903762026697) (lf 136903762026697)) (node (lf 16779215036) (lf 7969885227341442498568) (lf 16779215036) (lf 16779215036))) (node (node (lf 1302683) (lf 819740899860201500) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 1026943867054456890) (lf 5570601027) (lf 5570601027)) (node (lf 7181459491) (lf 1130500273828397082) (lf 7181459491) (lf 7181459491)) (node (lf 3408169) (lf 7969885235038023893014) (lf 3408169) (lf 3408169)))) (node (node (node (lf 188423) (lf 3244383) (lf 972886383511928902) (lf 188423)) (node (lf 57727112241161) (lf 116553870164008) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 9150566961834990714964) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899593) (lf 1103500667773452336) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 94567060045864) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1026915279751823404) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 1103463281693196296) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 1777801) (lf 136348502523990) (lf 1777801) (lf 1777801)) (node (lf 9076653868811560468630) (lf 9150539923744552026166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130488178797658132) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 1286289) (lf 8043645193033766928412) (lf 1286289) (lf 1286289)) (node (lf 11953868501719538221060) (lf 109964048269376) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 7969759141945038684196) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 7305703377987562766374) (lf 548875)) (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 9150593972437638709312) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808136231) (lf 1103475378334548006) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 352267) (lf 3359083) (lf 8560289168072744091736) (lf 352267)) (node (lf 1053937981860438154) (lf 13422362664) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1654980) (lf 1117012562409111638) (lf 1654980) (lf 1654980)) (node (lf 1126030764498763946) (lf 1103489673596534846) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 10403111059) (lf 819749693805658123) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1026915279752052780) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098995421161226388) (lf 1130512367248523272) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 828753600028393480) (lf 16712130791) (lf 16712130791))) (node (node (lf 981871590655615114) (lf 16644104312) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356211743) (lf 136351656640566) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034775) (lf 1130488178931875862) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 8191246158425383026700) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3162443) (lf 7969786166841337839658) (lf 1597579)) (node (lf 6778298373) (lf 8486529180390187106332) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964805) (lf 1053952271081717832) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805189808295) (lf 1103503965637296166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611119757) (lf 3375481) (lf 11611119757) (lf 11611119757)) (node (lf 97318390292645) (lf 1026940568519524392) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8412724223781565628506) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 1103500669115629636) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 128652189450298) (lf 14295408773) (lf 14295408773)) (node (lf 20669939732) (lf 954863182198292534) (lf 20669939732) (lf 20669939732)) (node (lf 53332287348809) (lf 1130485979237498892) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056315) (lf 999900281473581064) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186381) (lf 774704901707366428) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575613) (lf 1035944469373550650) (lf 12953575613) (lf 12953575613)) (node (lf 6510338137) (lf 1130514567211335702) (lf 6510338137) (lf 6510338137)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1071957878195994672) (lf 9463472261)) (node (lf 127005875298467) (lf 100059450884136) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028745) (lf 9150620998433449492552) (lf 7047028745) (lf 7047028745)) (node (lf 57731139051561) (lf 1130525563669954602) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 819749694074175532) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 9150639026026098540640) (lf 6107603027) (lf 6107603027)) (node (lf 1007699) (lf 1130525565817438282) (lf 1007699) (lf 1007699))) (node (node (lf 1237129) (lf 116557292945492) (lf 1237129) (lf 1237129)) (node (lf 135802102669479) (lf 900819986804178998) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 1103490769752735756) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 8191327221019652587528) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 8486322014807327686684) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 15033172026) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1130511268944838682) (lf 15369789603) (lf 15369789603)) (node (lf 3195179) (lf 855785094605422618) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1044946176573243466) (lf 1237127)) (node (lf 57727649128457) (lf 125351036928040) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874296258696) (lf 8634085149367948017748) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030211084363) (lf 1103509463866605616) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 401425) (lf 116557292929064) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 7822284272944942678060) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369429) (lf 1103466580228128776) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 1026920777310191670) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 1103475377126588436) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 15100780689) (lf 8633941003393546321948) (lf 15100780689) (lf 15100780689)) (node (lf 117111478853827) (lf 8412670166292385923136) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 138001058660388) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3506485) (lf 7969786163542802956324) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 891813892429758502) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 1035913683047989276) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 126456722931776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 134702523793446) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3162479) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1026937269984591912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1605772) (lf 1053965465221333078) (lf 1605772) (lf 1605772)) (node (lf 7315742821) (lf 1103492972131467326) (lf 7315742821) (lf 7315742821))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 119858310889516) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 972852294557827080) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 6494019600652427411464) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 85765799608348) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 1008911876090232890) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 105784551419033653416149022) (lf 1130494776001740822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 8781650055176219508748) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 972878685991010346) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 128653330300956) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028807) (lf 8412697192288196706376) (lf 7047028807) (lf 7047028807)) (node (lf 9076843046387410583718) (lf 1130534359494672422) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 103915460059277) (lf 1035951066443415592) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 1130534361507938372) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256632915856606773254) (lf 954868679756480523) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307680295) (lf 1026920777309962294) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769429) (lf 1130493675819008012) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056427) (lf 7969849198544423469064) (lf 2056427) (lf 2056427))) (node (node (lf 846763051944411276) (lf 8412490002516081475612) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 119852807929914) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101313240) (lf 1103509462121775126) (lf 15101313240) (lf 15101313240)) (node (lf 3178789) (lf 7969741119849947774998) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 972881985465417790) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1008906378532012072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 981901273039814740) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257893) (lf 134702523875376) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433735) (lf 9060401163) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 819749695953223724) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 126459138850916) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 1130534361910591562) (lf 679987) (lf 679987))) (node (node (lf 14564139159) (lf 14227767307) (lf 14564139159) (lf 14564139159)) (node (lf 105015642742935) (lf 9150485880549023481910) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1103503963892465676) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 5534689831825006821388) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 954848888547131420) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1053968763756265530) (lf 15235342531) (lf 15235342531)) (node (lf 15772442787) (lf 1130522264061280282) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 7969849208440028119066) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 1044957171689521246) (lf 40134926016521)) (node (lf 58827831877675) (lf 954868679756480552) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175256455500754599946) (lf 8634103163766457532500) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076801099) (lf 138001461477438) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187977) (lf 123151745089547) (lf 1187977) (lf 1187977)) (node (lf 35737416622121) (lf 7822320301741961707564) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 1103473177297993736) (lf 48933972254741) (lf 48933972254741)) (node (lf 1728691) (lf 7969660047360073564168) (lf 1728691) (lf 1728691))) (node (node (lf 50029859659795) (lf 1117015861950873696) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104751532957909034) (lf 8412697182392592056374) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 120410684874907) (lf 134702523645972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 8191048000041778364428) (lf 3195149) (lf 3195149))) (node (node (lf 1843393) (lf 8265042150715703230492) (lf 1843393) (lf 1843393)) (node (lf 14295834821) (lf 981890277923536960) (lf 14295834821) (lf 14295834821)) (node (lf 128108474179749) (lf 1130511269615927332) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 972878685588357156) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1044936279760633894) (lf 1335429)) (node (lf 2751766563) (lf 8265123215508996046876) (lf 2751766563) (lf 2751766563)) (node (lf 127007486173379) (lf 8265096218100487585864) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 1130507971215212582) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887580933094851559428) (lf 3342703) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 14227767336) (lf 59926403964965) (lf 59926403964965)) (node (lf 778319) (lf 1053967664244621398) (lf 778319) (lf 778319)) (node (lf 61030076833871) (lf 1130525565012131902) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5704491029) (lf 1026920777309929483) (lf 5704491029) (lf 5704491029)) (node (lf 417827) (lf 123156845821996) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 1103509461182251016) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307046488) (lf 7305703361494888349704) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1279072873654468628) (lf 981870486713860124) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 105565935485086) (lf 954873077803057210) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195679) (lf 134702523662358) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 828759098391920660) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 8560262121186212380714) (lf 2483101701)) (node (lf 125355869642884) (lf 954857684640038952) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 8486511190180933402696) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755045) (lf 138001058709546) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (node (lf 103915460010125) (lf 1053967664244621352) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510157841) (lf 9150639022727563657306) (lf 6510157841) (lf 6510157841)) (node (lf 1949872) (lf 972886379418288198) (lf 1949872) (lf 1949872))) (node (node (lf 84023517546408279781031942) (lf 954873081225707592) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65425170161703) (lf 12214288438) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900407449987481672) (lf 1130496974353940492) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 893021) (lf 7969876220142187741192) (lf 893021) (lf 893021))) (node (node (lf 6375596059) (lf 819740897981153308) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 704570) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778806339) (lf 1103472078994309146) (lf 6778806339) (lf 6778806339)) (node (lf 3227943) (lf 891813891356016662) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 891820490707484740) (lf 13221666949)) (node (lf 22542605918217) (lf 1116992771199516712) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 1117009263874195540) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 1103490772168654896) (lf 15638257865) (lf 15638257865))) (node (node (lf 1695919) (lf 85770967367708) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 8633895976193365557292) (lf 7449600047) (lf 7449600047)) (node (lf 102157552558725185994768402) (lf 136354877866086) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007267) (lf 1044953869060997208) (lf 2007267) (lf 2007267))) (node (node (lf 12416360585) (lf 125353386082390) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651925158) (lf 8265096208204882935862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 1130534357749841932) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 6272559594774731063308) (lf 3416479) (lf 3416479))) (node (node (lf 15100797085) (lf 10469457948) (lf 15100797085) (lf 15100797085)) (node (lf 55530236715075) (lf 7822320312737077985344) (lf 55530236715075) (lf 55530236715075)) (node (lf 59930162520133) (lf 1103473179177041956) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211569) (lf 6494019616045590200356) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 8560289153779092930622) (lf 9740205152082650513412)) (node (lf 90068884532267570048622602) (lf 12885426216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698537163) (lf 126458065109076) (lf 14698537163) (lf 14698537163)) (node (lf 109412288176133265261609034) (lf 138002266783818) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1543675923) (lf 126450682626059) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 109962706092076) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544200348022960848916) (lf 1103478674856214536) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007253) (lf 7969669054559328321544) (lf 2007253) (lf 2007253))) (node (node (lf 85232590831888008332066826) (lf 15301927012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559197) (lf 8486511180285328752694) (lf 12953559197) (lf 12953559197)) (node (lf 1126020317460381850) (lf 1103489670777962516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162383) (lf 828755799320117260) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853765) (lf 1116998268757917760) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099004218327990436) (lf 1130514568150859812) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440955) (lf 8191210142822503530532) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p41529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9a6fbcdf719ea10cc6fd519f8452324a8bbc3b106920e6a520c335074a468a1cec39d231639ca3aac7550f3604da1ceca41073a1d0c17a82c105d645fc7465173859e01a406191610f060e943a8839b0f7e0cd41224a41839629028a2d1770f7929068cf839d057639cc8d28d2522e6290413191451c6d29068cf91a91bba45cc19a91a51a4a01941ce82bb1ce60ad472a82cd234e1d2c3ca87bd22ca38dc1ab8dbd148246ae0dd8136a34f45cc8cf839d057639cc8d28d2501d6019415a8e55059a0a5437886e50ed21f7403c91a705fe00f41d28d8d073e056c1778362a35306a48c35173a2e60e6a8d3c065029201e401e8d8ca34b059474651a385fe43ac12251a1917a1ef28cfc39d2316466a8cec8bf0f45466e3a18737058a0b2404b82eb232d4666164919784160a4a75bc7390e6e43bc2468ecb1d6e0f0c21691911dce465625885aaa32722f44105191893a01ac0df80c30efe1e0c3a5875110722094261858f0821463e3d1918d917e1e028c5c1cb05ca46261da839e873b0e7474651878e72461604a818e92271bc4372806f00e20d8c489439d873a45fa8c1c0c9062d46063a5876900f145fe0e583b3073d45f6101917ea2cf07448a5439da2ce45bc72a839d05ca39cc14b8e0d0532357c1778e3704060b2c06d8335069636f402c82370062452c6ee81bb020a45f48bf815f1a4945fe0348263026e09143e0c79b11361f028becddd020a06ec0348d8d02ca349401e826301d645ee09b807922f31e548bbc8bd0ed145d645f878c873b45dc74683b11ce6072c526839d0472383412e8e3722ea0d241d1517783960e7c8baca4d073a0bbc1728e371ce6097411c8e0ca2e70ecc7465171919e228a8b7c737047f025c11f4a4181fa041452050d1813243428b6c7590f8522464628890a2d71f0c06187590f0d458e39c9162847f0bac14742398472007c11f51698696459e1d9839aa2cb080c12245f98b563b9a1cec39d122617e28b1c10f0325458617f915f81861f748aec8bd0efd456e39c873701de0bfc3ee874b0efe030c24d849d22a9456602b80b0a2af1ce439b84a9094a455676590ef1dad244e06a80d7074517e61ce915322aa0bbc1728e371ce629341318d25122617e40435155873a072c1d151538192032c1d1514d80e20bbc3b3c20904a50e763b386e50dba0e741b68726873b1d9c1ce87231d193b8603882ef041209523b3c6bb16561d9c3828b1292271bb436e805300aa17fa3b3c39d0a4e18f43328aff0e6e2ca44898719115e1d9c4428657164e170430884391a4a10b435f8eb701f20154043439d8dca1b74770839d0bf245343928ee908962bf28a6c6632299454603983cb0849453e0108035046d45361ce8b2a9483452c6ee45f98cca17e2460c8c10e8117e637686dd07f217e21cec39d1481452e39c9147812a064a520d1451dc21bb43728dbd228e3ba431987391482145c28d8ee71d9607648a4c4b50b55290658886471481451e6de8ee10e6e18f4594914715fe196c59385c10e061c6c4578767110a184428d8b12a28f3b842998b12a28b0d24746439d86963a321cdc39d01b60e6a8a1c73705e61adc06e839e8ff31bfc1fb85088ecb1d943fc475f86f21fec3fe87670ebe1f9c45787f5065a1c6c1308342a23b44743fd42158426085437c4fb784863eda8a0c54b227f1bec1b787288ec71d8c45c513d8dfe1d1a89dc3dd092d44e638186450e31444e88987faa26f22c43f4c8c50fd11d864598761101e0e9a89ac74b10721312899c709081a148a898c711225f1bec1b68728a25b0764891839ea2571c4437d836b0e51444637d9110a253083c01b51278ece202a892c76710160ea23f9c8cf0fe5448e06f85a8a243154c886511f8a622c3a3f5c7eb07521d84407511d919e1f9a88dc32f21af1d0486b87eaa2330c6c1218342908f22d4423485d90ba233c3d5511790c621dc4005115919e2172889c8cf115d444632e8724a21f03ec18b510d8df619a4392484f919e213a885c7af221322d43f55107862a0c3407051058dda1b7c859510385d60a2a880c2e9051943fe200848e89bb133c26e90fd87ce005c40b88bd0e9143ee243848ea1f322cc45a8872a1ef1bf42fc50f58a5643ce26684faa1e312d486550ef813212bc1e9848aa1db439421b8f46a1d71ef445e87dca1d312d40eb85a2a1cf0df43a350e5889610d47a550e380e61082870c82721bf226c3cd50dd8c2e187c37c50db81a6036401b50d98e8221f486bc8b5118d083e106820f0df1435603984af0841434e04c87371a3a4346258848aa19f1aec36182e7219b12e407050cb839a168a432c8bd10c9432606380d503f51cb637d872ca18f036c0fd50c58e6e2f6a861c06d01f2021a860c06d217f119404350bd898642ee41088bd1071169668985671a3916862d280dd0b4142e637786e1216f0e043a350b58dde1b84859c37f0e8d42c62b5874110ba42be46788c0a15b0bb414750ab84220a2a854c71b0bda429e458887b918a21ea852c6ef0dc21d1a851c6f70dd2073c0e88360a14318b4849509f822a063284ec6510a761c7a84dc7070e39426627184e5006d425e365832ca12b1cd4191838706ed424e10882e904b542462c087330b1e13542b54be3a12214c42998be2a1232f8429d8bf8969f42445a7853b16d94246298853316a1) (ReplayFast.packedGroup 6 0x1f2617c83ac8f2b1e540e3914b006246a439b898717b64a148b1809524d6063c9438b29063a1d0c37886e50e5e487419683850fda0d9c45082411ace1f2416282f501f60b8c13880e104aa18f4944c6af0d754a1e0e3914b003a00c48d491630de21b9414a9251046e48446f4918b01f60d841b3836905c60c5a942c795012a49ac39b821d038e452c8d48031250a088c59452858e861cdc16482c724e70b841494d678e6e49ca3fec8c50ff91f4e44d87d28f2b1e546b3815b1b954a0e420928190121df293fc3cb084149866e0923981ea0aec18b4795831e0cd493581191b9605440b281691b1e33c46eb8067007a49846e681c124721e5445e8769089a03b403d52618692462c930527d812603d415d9202a4f7462c6e352799166203a939c21105d20a4a930cdc304c6371a92fc5ad0b4149661718252a44b1c6c4c5c74111622314461475f91421f220c7d259244a1d7c939925b24c21d0c0c78d6722c6071c8a591a91ac600c4695833d1af235b41de825305d235d492f8d70831f1cdc3af898b24b6498439c818f24f1497e162829924bd49e63af922524b649846e586dd0e6e1bbc0f48a3702d2142c08f8c82a4ef030c8aed15d00f5489639c922524eb025408481a7032148963af925b24c20e143a1922502b60efa912c75f24b649840ac8cf10292363c08c92731b960dbc91252738e6e261a912c737171a43143af926b0e6e0c8c1a0833d19c2370c19787670fe2370440a826d24491d8e3b1884a8ecf0b8c3b35167a1f216ca3afc75f2189217e1d8839a8ebf1cdc3af8b8c9017072c8c59167235200c400e919b046d1fee31082588fef231442f475f864649ac39787370fee3384383875e8fef0c8c39b87f7183249ac39783790ff6233c3f3836f1cee372c0e883a305de0b9470d8e5904ba0cb23fbd26b0dba1bb4397873724b20c8c1bc87fb0ffe233c45a87e7101622bc3fb927124e60cb410e822919b2198c2fd52738e6e3382938c7070e360d0c13283a6a24b44943fd418f838e07a40c748b3916a22ca937c787018549b66e691631b4549ae39b8acaa4d33684933d1631b9521164628844a4cb0c7419752638526390292dc3a524b64312930c73724b62e6a92fc73716514796034873722ca09148f28dc4a4bb0ec46e5525b8e6e49641c38c18a4b31cdc5c65257874e449e89387faa4ab0c741965251812a1cdc928525383a20e8a928c291051e00c406d914aa2c7073c8b1524d812a1ce4926524f812a1ce401d803d1a9235f4926c109035a0642925c0f323691e363c688bf0ed5492618e83790ff6233c457871aa48f371433d8dd29227244c91dc2f50d7d244e91d86f10dca0bcc0e583a312260d8c5268e1b04c6053c68245a58b4a33c2489c2f303960e8c91d891322de1cdc1ab92470d6e095424c84b90062459c8dc91bf07460d5c1cf83a51b42019c71f82cd01de0c0a923c2f5248b187436151cf859a0b3c70851ad80ce393c72391cf038646b2921c3c9002d488e25484a524450d2e0ea834b074549061348de0a47f03c48fb523b85ea48ec35f51598192033c8ac523d8162008402d848b091d48ee179917ea3931cdc8e486b6a43b0c7490e5239826e041407f8d66a46f09f4916c0c3231a1f3a912c8bb0e35484691692111a7d1d4639c87371c9243bc723474b80d20b4c06187830ea21efc3bf874b0fba48928b9c09705d61cdc1478293052a07f48b95225a44a459291ac0c3238347048b25233915a1efa918c1371b3148be12e826319e948b615082991bc948ae456876ca4531ce439b8d1321de343a907c06904c6483a913c67b1c51489619a839b074a0c128e8c75123a1488e71490ef1c49488603380c3238604fa90fc7390a3e16ac718521d865a44741bc521b919e1fea90cc3cd092d485e06e83a2a42b0cb4909d1370e351f7e3e787df0601484614b8d36a41f00f403c520d8de21b940e5917f06c60e8a905ce290c1e3aea904c8bf0eed457e8af8300a40f0cd48b252058e721cdc6e18dd30c1e43bc6e850af8db21d0485788a2a2e317b436c917110f1480e02c80b0a40322fc3e751c1a3821efa8ffc06923c547f625a91dea3f71dfc45e8774a3f3039c1508300a3ef024c02780b0a3eb00ec3ac807d048e1da400a874b1042104a3e6c4a709563aea3aec82b01861d743c447598f7a1f0c3a587590ed220a43e651f38ea247c63c180c2a3df030c3bf87830e961d443b488250f9b1f3403e51ed915a20928f5c2b5051d47a63e1886b1051479e034806b1c4947960fe8292a2d345a474351e38406091a8f0c3c90a3e10628efc7390b5547760188292a3b701a439b824522ca07f471d91d985d60a4a8ebce6521de39828eac67b0792159c23e5163812a458a004c08f0532039c00451d3a1de3b0a8e8c799026d473e07e810522ce37128e6cdd121de374a8e5c079000604da8e4c4990605471e3bb87df917e1f7a3aac755018547164568798a3871e648e0c8ad0f051d563aa87848607030c3c383030fc71d643f151bfa37a37640e18d8ea37b06ec0df8db48f9b001c209400985a61ce439b82ff22c21f74004806700d61d2c6cc8dab0f9a43bc13e91bb8cf636ba8dcc08d011e37128dbc059046d46d604981b122b146ce45e8794a36301e48d7c0c322bb45743b451ad8a3e04fa8d3c2ef00e20d2412951a59136)) (q (ReplayFast.packedGroup 6 0x1adc3018a79048e1f0c435878725b529e613182671b3a1ae46dc49178012365c0e68db52586071c6c787390e6e245c6d785670cf6330248bc303038e363c04680dd019e019439c873721de122c6d583c1079a183c6d380410866104c41188bf0e9a005c0808d6302b63682181c0db019e1cdc0fe820305263662004c6f10dca04d4181926100120e1419e8367122e29e48ad91e501ca0cf416d80db019e019439b8b3f06ea0e5412281fd03fe0a4c6f48de51a7e49f40ee8b4a872b06e41ca51e583720cf416d891722f5456e181926100120cf409a86f10dca0e141b3891714f20b6c03280eb23ca456c0e68ee7011a0b6c91b8e4f06ea293a91bc1b901ba036c06787390e6e0a4c1478035052a122c8b084a71d9d456e03282db067a245c07591e514f202340e381b901b6033c59f915b095a4b42901d2cf0185456e39b915b256a0a5414751e581ba036c39b86b70c0637be875824a94f30b6c0e381b901b6033c8f283958f7e22b44018394922f0cf416d81c703720374032826304be29e49698dcb1b8e37041de929b01da245c95c8dc4980f0dd459f4a7984be098c19e80db167e0dd46f48a79077a2d2a53cce3f253637ba004c303026a071c06d81cd25ee4bf46e6808d0012098c12f82671cee39741de92368013071c97e8dcd0606498c09a80db039a4bdc930806525f239dc0048c071d4e29e496080eb259529e606e873701b61adc39c86ed0dca1ae453c8636980f071c6e6808d24c604d40dc80db00ca1ce439b82dd095a480c96092ff048e1f0c43587871052030c98080e51d3235242b392ad180e19ec72052ff8e721cdc3078e9514f343bc74c856714f1480e16e806501d64b22004c1c71b9a023493181b90192036c06780650e6e07741de92c101d60b3c9658ea7095a458414a828f1c82002414b8d49240637ca965c2cf01ba036c39b86b70c06091c875d0eb0609498609a81c701b649840e692cb241a3732965c08d24c20e94181813501b64bdc97f826304be099c90692378372032406d806524c639746f98ea3062e4a6c91c86b925960a547208d491d4e0b5407284ad246d4bfe06d813524c24bdc18180dd019e1ce439b92fd25f24c1416782d525fe4b02982d263011a06e406e80db01aa019439c873701da127c061877f0f021e0c45e88bf115a1da441887bf048e180c35b8ea70c1e3a548778e990ace11dc1e080072607108c215807ca603037406787390e6e43bc2458e950782147c2548418914b231445286d8a5f3498c0dc806526024be4122530181ba036c06787390e6e0b3c16a8e5d25ff390414992ad006a122c24952fd826a036c90652fba55a124a97cc7c310d61e7494852f7a41a3a7a930c3a5060604d40e386f10dca0e1419e836724c24b4c0e68a61011a0b6c0dc80c901b60194131825f04ce39b47028ee5062e4a6c91c86b9052a393c6ac8ee704060dd407284a1245a09ea97ac29504f54bce2d684c8a5a707346ec5261867a4b4c16d83a525e6071c0dc80db019e019439c873712462dcc28f85951ba243bc07680c30f0622b424987bf24c24792979d2d3167e05d44e981df1706163c5b94303826a071c06e80db019e1ce437886e50e6e370c90681cd06ce387c718830325de159c71490ef0916389401a851f052638441ba8bbea5df1ce4969838717890c0e0e68e312446036c09a920d1c3e071c6e1808d0372037406780650e721cdc9778e1105260a3c01a8295091638a42b392f10622385407582d106054bc639c8c08a5df036c09a920d1c3e071c6e18375173a036c09a920d1c3e0b5c0e68e31244607749778e15077a386a977c1c71b8602340dc80c9019e01940758303052a0a6414b8d3b24063782976c06504be00fc03c52eba4561f828d7d1af0101498e06d80cf0e6e07f41019262a5d3180c35b52e79caa4a6c7065261838e036c131825f24c2371a972c2d7059a3972971c0dd01b61cdc25184a71d863b9c970c62d0d6d493601d803d1a7649346b652df80ca0104224807aa4471ce439b9222a5bb0b7c72a52db81da030a6fbc0dd019e019403a87390e6e37fc877848b1bf60f041e6851f1bee104296cc51f177d4b5e3018254a5ab037406d87370c3a1ada8bdc065239621ac3e18245002200148bd51cb80ca1dc43ce91caa2af12b48ab52d38e722dea968c0c3072a4b3e3c292cd91362012965d29b1c82037406d80cf0e721cdc91c86b91d4e19ec74c921909154b26061877f117a1f7418252c7874a0a5418b52c5a55a34ba961c7390e6e12942548daf21de36aa960ce5d067a367295fc2e524a54af68e287a4a577496c5cd518d802e030c8c6874ca32f21ac3ea4de98e6e37a471d8097232d4ae610183950e6e200c40388ad10d61efc3c3824d0186180c2569157256f0b9c35b52b5a56a377294dc20b25354ad61ba8e54903722b440d52b3847208f4958c20b05894abe404882aa55b024c39b82b3051d4aae8fd80c2a553016415a92a7841608da952c7810185463e1ba80c3231e05f2951c2e70d754a8671d83751cb94a7e04b8d66a53b49e41d6529b8e6e025c1578290a5330bc435e529786220b128d3c209234d4a5603280e5013a01ec949d22b0ef14a460828136a51f0dd413d528d8b0213542c7856ca517163c665528780e21d9a942c1d124d70b941cf521d815e0b1a4c3c08f04f5) (q (ReplayFast.packedGroup 6 0x4b6639b82cb05a2038414980f51c754b1614984391c52082c16d8dff218b030c12f803f1bef1e0c915807c801303b40044d2f9dce147c6de43398e7237da004c009038e037406d87390e6e34bc19c8dd121de4b4498843399a5e071c004929f237206e406e80db00ca0ce40e481cb039a4b6496280c30f021e1445f889b0f461f3c4188869262e4b4439b8739262e43bc98d930b25ea04140c1837521894c2e6de930b1d4d4c6e39c872f0e6e39043a88d991c9e39541b98cc0a62f36ac7238e95261704141ba8182a61305fc0c0810506ea368a97ec00700f54bd66d18daf23de4c32971c4770ea14b5687790c5922e3a62763c7390f130dd45e2466f8f12030a19ccd2f038e002494f91b90372037406d80d5019e019439c87370392072c0e691d525b24564962837501861e043c288bf11361e8c3e78831100a3b1c33790ef25aa4b8419c810502f90ce61ba872f0b0a4b1c7678565218a0ce41cb52e19b6a159c6d752d59dce159c8aa466fa53e45641ba87390e6e3b0c2b38ebb072e122c19a866e9d8f071c004929f2372036c06e8d2f03964b640dc8065039a4b14061877f117a20e496a92d11d8e113c26252d9a5b20b5c16c8e9525a23a9a96cd29f1c82391c96892dca59f10ac21052b9a5ba4ae2963d1ef25c14b1606e80db0e721cdc96291571d864b8c96752c5a5a2127c76151558e721cdc8aa51d58e721cdc74a8e9f21de159c74c51598ea2159c7274d2f838e002494f91b90372019497e849d1a5e37746e2932105b2030a697d1d51a5e4bf4004929f0e721cdc0e593011c823a9c8ac8da30a3e3a6433d856719194ae672082d91d4d4756697849d25fa071c004929f237206e4032813503aa4b147208ea705b2030c3c088bf106245648ea8e98a2b3071c004929f237212740dc80651a5e4bf47538e4105b2030c06e80db01aa033c39c873709164c241e68e909bef36647278d4d8a3e3242697c49d25fa4ae40e38009253e46e40dc80d500ca0e1496e80c30f021e0c3c288bf115a226c3d187cf104a21a499081c9039a166c6a68df702fa4c940088101020a09ec6b182952646492c6c9829d1a5d37de0e681c900124a7c06e80cf00ca1ce439b8375261636647278e490872147c24583c10821166e39c8bc506ea3664727851f0b3535360ca81c700124a7c8dc849d0372019497e92dd01864c840e681c90f0a226c4028783115a20943c088bf0f9e1e8c95c80d502ea4c946a69159258e4b6491e829504f637dc1008d92a47b037406480cf0e721cdc91e52d9a62e4b6469752c7a53e4b743b38335072d456604d8197262e4b646b14d4d81aa036c06481b90012071c94f91b92572127497e92dd00ca030c0e481cd264a4b1c3c188ad104a1e0445f87cf070a037406787390e6e4c8c98f92f51bee0a548ac8d4d2636124a6fbc1c700124a7c8dc827b04fe08047068e050cf637da98fc03b263d4c966cc92d91c9d4c8e37886e50ece056c1b05321893a4bf400481c701ba036c06a80cf0e721cdc988848b26120f346e7531f838e002494f91b9093a06e403292fd25ba4c76061877f117a1da4338c43900f50ce6338867906714bd66cc8d2f1b26456410092f4a6370f34245531984b20c5c19a83a507254b1e03280c30f0a226c4028783115a20943c088bf0f9e10cc1e184130c06095412c81fd066a09ec9638392a62f36d46c48d59020a065c0be53158e722f145df85672627147c6d7531180124a7c0e3930f8f2a491c6ee530d8cf611f2985c1b9039207346cc8e4f0a3e159c2cd52dd85ae4b72984c783115a20941e0803500ca10cc96b8412a60f0cd412952fd893a037439b80db0d6e180c00481c7253e46e40dc80cf00ca4bf421c84c50e721cdc41e8841115a202441287890826030c1e083c905ae4c162458e48a5fb4ae400481c725fa37348bb8dcaa5fb037439b80db0d6e180c00492d503724c1475181d503b210e46dc92fd1dc94c1606e873701b61adc3018065087e4c040e581c91b46147c20b9303a26a2082980c1cd03963a7a92fd25f09914bfe8bb8e86a5fb041497b52f9a45620f297bc0650a3e04e48708416a5c319ec23c52d18e6e4b828f7c2d706ea004c00a818308ea0a02337c03504a5148603291ee868300fc134807886730d0419c90ae86e704142b386770cde060c0bf85990b360dcc2c485210a3a42ba967d0ef1d9d4b2e28f9220a5734ae435f47cd8f9a3b2c2518ed6a58b3a7c0eb8da2a5734ae400452c38efe030a95cd2d50d854ad697282d11c8100260e48008a4c346e46e2820314f1473639c8737094a12a48e65237a3021dfa738ce710c3639828f2c6b91bb5474e35c8ea2a2d745ac16e82df1c3d45ae71b82db1d4d456e8e98ece9b4f1da49814da18e7239242b38cbc922f19ec23d433f8e721cbc39b8375178a0e5c5ed85670aca156c33c86711c520c0e19f8337215d00260e68009038e06e406d80cf00ca1cdc6c78d971b6a023418192c3122e366414980350416364c12f8da11b7a0b746d38a7901d603949628d9c9b4f037406a86030c1e10a46d54da18012071c6c781cd1b6a033c06e873701b6245c6cc82931b2e082c6c9825f25860c0c04681b900ca1adc30180ed14f20b6c9068da294f345ac1234917801207346da92c31b2e0c0c0e38d8f011a06e406e80db00ca1cdc16a89171b7a) (ReplayFast.packedGroup 6 0xcfa0b8c0d30046159c76b9157037e023403287371ace0a4c714820b05ba37fc061825f007e48da011c7390e6e05ec011809921de12cc2458ec307820f3475880410866023403280ed093a05c416582e705e20bcc7368e311d3e098c0de8df682e3127407687370d6e180c26290bb25b1008e0bd8ecf0ac215a4011808d00ca1cbc076849b02e20b2c17382f105e60bb47368e311d3e393c1318203037a030c3c08783117e22b43e787bf22be0a048b2829b0cfa0c0a0b8c17b1d9e126c076800900ca05dc0b88e4f248602f40de91bd1d3e0e8c1cf918b066a0d5c1d28e6d1c624bee13190eaa4871cdc35b860302f63b3c24d80ed011a002403292fb1d3e0e8c92191351d864b4430d8e311dca0b54101826714f144d624d8065079244d297dc7370d6e180c24d80ed011a019416b80c30f021e0c45f88ad0f461f3c41287bf23de4b6476192d10c3638c49888ee4a5b3019489ac439082505c639b817b01da008c046800900ca1d0c04b8d67051e0a4c7188295004e082c0708e050626097c73682c9059e457c0528171132d05de0bd8ecf01a612dc76183c9087244d474f81771c9e4b6497d91bca1d743ac8b252d980120e7c21c817b1d9e03b4046806525b20b34736931587623a1a96cc49b2189490e19a8ecf093603b40468065104a209c456889b0f061e6c06182d51c6248d61ab929125c105de00483a3066a03b404680650e6e359c1498e3103fa082c702825f007e01f43b488bd0e92005c0bb9234a26b05ec25b8ec30872034c24d80ed011a01940de8d431c9e0b5c862c0c3226a1dfa6a1c0650e6e359c1498e3104160b6c8628e0493fb03ac0728d4282f705ec17982cb01be03442b387390e6e27f48ea8e9922fb122c1e092f493fb05ec17882e70596037c068855b0aca159c0df8023011a1ce439b89fd22fa43bc24583c1079a3aaa6fbcdf701853aae0df808d00ca03b424f92f501863aac3bf8445226946462198520a2ff098c53c517d80ca1cbc7328e2901da127c1018263018629e43bf87810f0622f445f88ad0fba1f3c3df83010502091434c85c1060527f60bd82ed01ae159c0df89fc82f705ec01180090e721cdc8bf91910d6e45f404c90ef091600d40148021079a038424b80a901ea1b0c32b865f04764ca421c8ba8a2fb1cdc8c886b702f645fc2b381bf1d324c7c9708105231600241d183350d86399430e82cd22fa38a28c8c02302f6159c25b84b31d764c7c98a517f8ace06fc04680090e721cdc8bf86b72322026498d848b1c821d4401483c1073e441c97a86c31c7618748e7519180121cdc74c8e49073e03b424f80971ace0a3c71483111cca098c8b9517f811a1cdc069849909663a6472480ed1ace0a4c714820b1bfe097c8b9918b1cc905ee00487390e6e05ec04c84b3091600a4992417b82f60b5c96c8567037e008c04680650e6e4b8408280ed093e030c3bf87810f0622f445f88ad10721e8c3e788250f7e05f48bf86b70c064c1475d92d11c520cf4101824ca2ff127c06980d9019a12dc75d84392486464413d417b8ace06fc04687390e6e05ec8bf8099096600a424552d980de008c00487390e6e45fc16b93270ace06fc04680650e6e03b424f80c30efe1e0c45e88ad107220943df92d90d6e180c9828ebb25a2186c7148ed32623099c8f15305893e03b497bc065087213242c78416a5b302342b380ed037e019424f80c30f0622b44128781117e1f3c3d1877f117a1da403780d3019a12dc75d8439248609ec8c8817d25af000c03d524380ca07f400a820308264b5c7145191832a0a5424980b100b6123a8bfc567037e02340bd931b13fb4b643a8417b8e6e392424f80971ace0a4c96281fd04164c42011c17902f6008c4fe82f324863a7a4fed2431d3e45fc74340238046023439c8737260a0264259848b078227f416582f3232247524fec737260a026439c84b309160f3424b83c1004200a401a931b21de008c2b3932102f605e400486b701c2180c05480f5014e1b0c32b865f04764bdc4fe9329a3aa37ec730930b852e244a97bc7511b3212a421c92f6a60b008c2b38e9905e645fc73f40238ace1ce439b83752616009c011802901ae03641499304a64305ec0bc932124863a7c17992fb86963a1a91ac08d09364bec72782d524694bee24d8473011a45cc97d8e6ca487023439b83751c9e025c6b382ed26360a4c7188ecf03fa082c16d8e0504be00fc032873701da126c53c80c30c061e0435b88bf096e1d349218ec2a64301bc985932123aa0bcc00485670e721cdc98f9327813212cc245932581c20f340798496a643159c037930b26421ce439b931f013212cc24583c1264a0b2c97a53258e6e159c98f80990e7212cc24583cd092e0f04037800901c21adc07a80a70d86197c4fec17508724bd413c89fca63f3a64179931ea64301bc00487390e6e4c8404c84b32636122c72083cd05e6125c991c0f301c14c867248e9905d64c7e1a58e7ea617159c0bc808d0e6e0dd49859159012e359c176829303fa082c988931b812e1cdc1768293006a1ce4259848aa623019439b8ebb1c5237fc25b80ed093e0b6c12f86b70c0629e2985c37502f24b662548567011a002439c873725b24b1603287371c92025c6b382ed01da4b1296cc0990966122c01a83c1079a125c96c92f5811a464607684392321)))) (q (q (ReplayFast.packedGroup 6 0x19439b829304160d046f04d3780ca030c3c188ad104a45ea0b9c097011a0194061802300121cdc170929b0c1a0a3c149829503fa05cc8fe877f117a1dd40468da71aa105ce046806501861e0445f874d0efe22f43ba8d37007e490c7148d3b079205ca921c0650c1e097c53c4d378f0222fc3a6877f117a1dd404680651bfe34dc1e4803b02e705cc04e51eb85be02340de806501861e0c456882500121ce47248e1122f647568a48e46a2f7183c89a4d67804615a40048d671c1b47f43e64d679caa025c6b38e37070a45ac0de808d0012019439c80c30efe22f43b491691ce6098c70691491d95383621c80970012019439c873700fa00ec01f85ab1abe383406f91eaa2d31dfc45e87691caa025c6b38e3725da4b9a758c33d22f5381624e849b1d75356616882db1c2919e639b82ed0d6e186c361460b80ca1cdc7128e471cc2025c176829304c607f412345698e7200240b845618e7205c625c85aa80471ce439b802302e215848778ec30ad203b46ac8e9f0c1645a48de460b9dce19e416c84ab011a0194101860b0c1e381453c4d5981da02340de87370e7243bc6ac8ee71d8612ac16c87bd80ca43122b4c02302e23b9c39b87390ac243bc76184ab013202347278d671c620b7430780ed0ad23a7c0de80991ace38c46ac87370e7243bc76187bd0a4238161318e6c9ab31cdc39c90ef08723b0a3dec7370e7243bc761809905c210e46a1456181da15823a5c60f17ad183617092ac8ac3008c0b88ee71d9e158474f85691c9e19ec30686799c624bfc35f460d82e21cdc3058e6d04c62b2a305c00905ca4c541cf45698012019439b80971ace0bac8b78e3105260e8c1cf829505ba07f41058335074a381412f82450f7a22f43ee82ff231639b22b0c02302e23b9c253808d00ca06f416f80c30f0222fc3d187cf1062158494f92c71c9d158601181711dce129c04681bd00ca0b7c0618781117e1f3c71885611c9e19ec1ba8203050115860b88e3100463b9c253808d037a019416f80c30ac215a433c8e6d04c6025c16f80c30f0622b43df872f0e6e457c14a829103fa082c53c82451c0a18343058337054642ba33cc0970efe22f43ba8171011a1cdc17092ad051e356414a8da682e705cc00b417181da008c35f802322ae02340df867902e21d2c8ea8ea705b21cdc39c90ef1d6248de032923581861dfc45e883923e710e426251d5837e02341ba830301da0b5c8ab806501861e1c435889d0f0a226c402807123e60e5c19a91d50d4947ce8ab806501861e1444d880500e21cdc39c90ef1d960e5c19a8eab23ab180c12c4eab80ca24d60618783115a20943bf88bd10724c123a5c1710e96026439c873701be122c1e683c121de0b2c755474b81da008c35f802322ae19e449a8ea70e6e1ce40b890ef011a06fc16c806501861d2c8be51919d2a0e7c1d88e7c8e971d2c758517d801242ee70f90bb073d1d2e3c3886b113a0b643a54eb7866a0e8a758d18b1d2924d601181710cf206fc046837505ae03b48ab806501861dfc3c288bd113620e44028935072d3a4607a8496926b1cdc372873921de1bb431d8bd922ae3a4449a8e249d2310e475b84c8926b090c53a4679804619e449a929f1c82462c35f4935804619e475381710132455c0df808d0e721cdc758893501be0b2c17582e10916475470f8e5d079a183c075826323223a4249aceb1004619e47538171001203b449a916b05a60b741cf8e1521770ec470d49358e721cdc04c829304160a3c14a90ef22ae06fc046806501861dfc45e877512693a9e1ce8ea69d6319e439b873902e243bc0119157037e02340328e551c22390416e90bb01da47cc75850bb8046395470882dd22b205c404c87390e6e037c8be4eb18f3200241d18335235a36641a58e3e8cf319e475882e100461afa75bc58f177d3ac60b880990e721cdc33c80df09160f0416592f522b119e601180ed0cf24a7c8ac87fba53e10e48ab808d037e019496e90c48cf3008c1c2916b0e6e1ce40b890ef0132455c0df808d00ca030c3bf88bd0eea19e43fd828f05260a5410589358d7e4ab449a8da78076028249acd3b1aa234dc21c860f04be14823fdc02322ae02340df838522d60194061878710d622748ac8e110e97183c35246798132023400487371caa0a3c14982950416383475b803f0142357a2b2c36702a20d7a2adc0c30f0e05ee435889d0d4905de0a88e7e82e3008c2b38ed722ae06fc046806501da05c416580c30f0a226c402817b1c9205dc74c82ef05ca38a4732833f84c61d2a0bbc17706070b8c35f41778ace05dc76b417b85c21afa0b8c56701da008c76b855b0aca455c0df808d001201940b8817b1c920b6406187810f061e1445f88ad11361f3c3cc87bf100a0c0c038833f1d320e8c19a9234867f0dd449a80e101f61afa181c2d9001238a41818e9907460e7c19a829a860738a410182d9037e0234397837504f60a041cb86990cf20c0a0bdc0650e6e025c6b382931c52009c01a81fd04160b746ff80c304be00fc3bf8a79117a180c6d3920a82e3159c07680231dae455c0df808d0012019406c84bb081605c472482d901861e0c3c288ad11361efc402817b23aa0e8c1cf8335053638a41a48e7e853701948b282631cfe0ec4732417b8ace3b5c16c81bf06ea0e5c19a81770ff61aea0bbc1bf05b2) (q (ReplayFast.packedGroup 6 0x8c04680650e721cdc2cd878722b6245c74f8e1f1d2a06fc03990ef1d32474c8b580c30efe1e0445e88bf0ed21e8c418847707824b3c6fd51d380120b9c35c91911d46390422782d50f79456e39c8737093e126c8ad49178f0e166c0118009122e45ac94091d2a5c703ec07052818e6e1ce4877808d037a0194061802325c64c943c48781117e20c4011808d25014c96215807307821082971c781117e1e8c3bf88bd0ed206f4011808d00ca4c94971932786ea4b5e96b8182a5c701cc3c088bf1062008c04680091da64b8a992c77f117a1da496351d38e722f144b883751c8e3b4e1709190922f008c00487390e6e475417386b700e643bc35c86032322245c76987891c213b4e0de8023011a019416d80c30f0222fc41887bd089e11dc7694e0980ca030c3bf88bd0ed201f40028a78922f06f40468065000e245c719844f1c22382416b80c2a3231cdc04b828f22bb0c4c0704e0980ca457248bc015037a023403282db018629e43c0826704be22fc7698e090f461f3c8f7929b1ca11e1e2cd8023011a019439c873701a6037c24c87871d3e3a540df90ef096e3a648b58ea701861dfc3c088bd117e1dd44188477000e464448b8e40a3231cdc306828f232235226fdc7370e7243bc011808d00ca001c009807d02fe097c0ca8df324fa124a3c3c4990b36008c04680650e721cdc0de91d322d6030c3c088bf106237ec87787870f124a0623b93210ea11e1e2cd80650046474c24c808d037a45ac06192431bf64a04215878710d6227406c83c1084a180c35252438f0222fc3e787a3037a02348aa916923de490a940c77f117a20e424c84c4a4871e0445f88310932008c046847722a937ee01187391c4a2f141ba8e47253637ec12f8ab2a3a706f424c80df01a6023439b84b3096e3aec71282db01861dfc3c088bd117e1dd43d187cf106211dc00391ef1aa3391c306828f1aa2464614a80a09dcb06f40468065000e47bc03e8e4704be4a6c6fd459b80461ce437686e50816166c8ea863b2322387c7728ea6a323102c2cd91d522d612740468065037a48d26c9c40b0822105c1e083c922ee482c76b459b8816008c39c86ed0dca166c70f8d931d4e18ec772c60f1979364e24e8023011a12cc74c83c91ada44d430491d29adb208c6a1c8bf106211da415cd490c1a39022cdc439093a023403281bd105645ac061877f0f0622f44568769104a3b942cd814900f6001c01e92d91b1a183c6b6459b811a06f403280c30f0a226c43480df01a6008c39b859b1a5e350c94d82930a3e364c0fe92431b2d3b963c188ad104a1dfc45e876908721274716c065232120ae0de849d011a01944158ee501860b6c718851f0a2a365c0a98e2c9dcb20ac2598439093a102c01180750e721e043c188bf115a1e8c412931f25b21ae46dc81531dc920ae25981bd01be034c21c849d011a019439b932501860b5c16d92c51c220f24306828f082234ec14a882b2502369a992c0650f021e0c45f88ad0f46209498f8410a64318342494ee588de30f26dccdb90c1238c428f8d969b733b9428f8db8a63f06f4011808d00260f240c183752589008e07680229bdf030c8e1813882e70024032873705e60e7c1d186b7074a0cd436186030c7a186c7388e2504c637ba011c0230e7200240b985aaa623030c3bf8783117a22b43b48825232301ec0038410a2fb0d5c1d151778e721cdc75bc099091505ce01184b90d7e002406f8173004612d48c8802309721afc0b9802309623adc8be8e9922ee39fa8bed17d02e6008c25c8ea726221cdc98ac67b17b545f624c808d02e6008c25c8ea726220b640328179018642ee3bf88bd10720d0275bc17300464c4425880df00123adc85d8e99073e0ec473f50bb804612e437284b50dda18ec0b98ea701be002439b867b17ae183c85d4eb782e6008c25c8ea726220b64258849901be0234004806502f2030c3c188ad104a1efc8be82030c1e44d41268eb71d314c4601184b90d7e05cc01184b126224c54306918b1c814c560b9918b1a914c4604d8492a60b00ec04f8777117e20ec1a0417381da05ca97fc33d0cf62cea968c07105c603828eac6ed0dca1cdc8ea525f85e2497a0b9c739004600248ca8172a55b1114261517b81321ce439b8e9189160f3401482e31d2203820b9c02300121ce40b984990b55383617892d09acf1bb4372873705ce1adc8fe8e0c82e705cc16b81bd0046023400480650e72030c3c088bf0f461f3c4188d6725fe4ab48bd52ff9ace008c004873925fb4b9c2d552f580ca180c53c826304ce39c2973c4b509723b2a963c06525f94ab60de808d258d497e92286b6a3ab0b9c35b8e0d8d7218da6b3c17305ae02340de806501861dfc45e88390682008a0b9c02302e61ce4004919482e7008c00485691c1a359c16f81bd0046023400480650e72030c3bf88bd107205cc94f91d506831ce41a04d378012477a1a0c43924bd05ce6b382df037a008c8f58173068234da8bdd1491d7534de01181bd011a34dc00487392292389269bc2df00ca030c004873922f6025c00487390e6e0a3c14a91490efe22f43ee82df1cc2098c180434185be02340de806501861e0c45687bf0efe22f43b4840b068238a49058e6504c6091c00280788683023403280c300121ce469b8e15068245ee06f85aa8683025c3bf88bd0ed2) (ReplayFast.packedGroup 6 0xb440618783115a1efc402860b1c8e0dcc039861b0856111421183cb1c85182e39b82ed0cf21adc301860a900b008c04680650e6e034c06f84b9096e37ec7128e9505b6098c061877f0f0622f445687dd0f7e457c182829525de0a3c19a91651c8d0d2e1a080230e72398425b867925422f120a6c3410d7e053421c834100461ce439b834b05e61adc361865f18790d2e1a0814d0eda002439c8ee506951db639b925e869710e41a0808d00ca0d2c97280c30efe1e0445e88bf0ed21e8c3b6880506ea387c1318080900b008c046806525ad1db6046806506824b940618781117e1e8c3bf88bd0ed209d401192a125ad0d2e1a0834b0eda35641678e1e8edb0d2c0a68439011a019439b80c306e64c6c17692e91b250dce046806501861e0c45687bf0f0222fc3d1877f117a1f743b480231c223904131807d000600140c18245070e0c121a5c3411cba38ec98d91b4829b0d0435f814d01be002425c834b1bf645f48de434b896612e40a6929f01be10e41a080230012019439c873706e60e7c1d183a5066a0d241ab876d06960b344108c8d04f22eda1a5c4390682023403280c30f0622b44128799100a2084743834b26252086736851f1b391db62058e4f1c9236641e491ad0a3e1e7c957841086e710e41a0808d00ca45a4259814d253e0d04011808d00ca390471d8e4905a2350a0a6c3410d7e037c1a0800900ca12e40a680bd037e37ec7188e6d073e0e8c13183a5066a0a6c8758e4e8537037c069873705260a3c0fe82952345053625c80df06820234004806506e60e8c19a814d1c6239b413182cf018647048b0414d8682053413a829b239e0c1e16a8e148537053400480df06e60e8c19a839f074a12cc21c8341011a01940618783115a20943df830706960a6c714434b811a01940618783115a20943c088bf1062008c1e4913508fa180c8e482770ff50c1e06f80651cca0f242088e590a3e0d2c6ce414d81be00241b9839f074a12cc069843906820234032873722f60a4c14781fd04160a548b0814d059e378401f826900fa1db445687e1060d053606f8341011a019470a8e651bd20f2401f825f00fa1da445e88210e92104400b851f0a2a04046ce8e69029a35d28b0c73701be034c004839f074a45ec1478295096601940618783115a20943df91d3239245843018263226a38a28e9c00901be0e8c19a80d31c2a37a412f91daa2f7019471d8e11059e098c96443738966037c069843906820234032873722f60dcc149820b236a387c72e8df3059e098c01f8df6a36b0d04011808d00ca35649628d4381860f246a1517b88720d04046806522d34b948624373819a0d0404680651c76390470882d104c6030c3bf88bd0ed21f7403e8301007600f414a8d3f236a35c21a0c00906820dcc85dc499093a128424d91551c1a45ec75d4d439a861e02772c5ab1bf539f60708e4d812637fe04c849286e70d04171837300e2008c004873901f625d40704373a3160dca6f2c4b71cf921a61e4930c900b104400983c9027e36ba3fdc7391789166628f813886e71fec1b981bd1bf612d474a43738ff60d0494f8de52572008c04680650e721cdc0618781117e20c41b98e411d2a4b54753437386824a7c6f292b9011a01940618785113621a43c088bf0f461fec011873924860dcc3c48e4f096a391a1b9d29f011a1ce43978737178a33042cc83750b5e1d441b98e4d02a636623fdc34100121fec0de81bb1bfe368a3fdc341253e379495c8023011a019406187fb0f0222fc41888051d3e12c474c8ea3879211da402c341253e379495c808d00ca030c3c2889b100a1e0c45688250f0222fc3e787a30ff60334171807100463a8c1ba81830026004496c827b0c060a5498c4ea3a53e42ec72747fb9bca0d0401180090ff63a8c6ffcdff1ced3a8e39c8d4d1b451fee3fd83409bff01c41a692590062051a6f2c341253e008c0468065097212cc25b8dfb1bca3a547238ebb05ae166e0618781117e1e8c3e788310b3537ee0de81bf1d3d37966f28341253e38fc73b80231d8d379625984b9019a0d04171929f00e2008c04680651bfe030c35786b904b209541a682091bf61ce46f282d71b463a8c7728df29bcb1ce47288d991bca3b9628f826d154137fe1a0843905c64a7c0388023011a0024032877f0f021e0c6c988bd117e22b430188390f461e6412c8335069a13242d683bd03f6065494893091b3137ee74f82d71c9d364e3c188ad104a1e0445f87a3226a4b6498f8e988683462c1a04d6785aa45922cdd1ef08ed0d062cd8341093234da1a0c3411c3e166c00487391ace16aa6b6c8390991359e011808d096a12e42588e951d4e3a6430783c91ada44d26a8c823125722fc41843418b3600241a08499093a128424d8d6722a90d062cd80090e720d042d54917812e0b84070478780ca10e46c9452186ea24aa1a0c1bd0b36023403284b5097245ac061877f117a20e429083411c49148604681bd00ca030c3c088bf10621dfc45e8775096212d406f80d300461cdc290843925ce3aec23d84770cf6001c6a84521811a06f403280c30f0222fc41887cf0f461dfc45e8769097212d425880230a423aec77284768a4302340de806501861e0445f87a30efe22f43b48023264e02340de806501861e0c456882522d247ac307929b0a4244d412f8dfe8b37))) (q (ReplayFast.packedGroup 6 0x1cdc6e88ddd21de491c6e9929b0c1a0a3c0488dc11a660a54061803f23f6028219cc0df01b2034c23a80230f2a002439c87371a9a458c0c9803102120a4c96e818104aa180c19c84b11c8624d621c80ed0932037c06980650b3620c46c2808f007a49da19cc4751a9a458c0c080d90e72034c00481930062037c12a9259066a180c39b829325ba10e40768499004601943ae833900461d7406f873701a61ce40048d4d032600c414992dd01fa458c076849900ca24d404780c30efe1e0c45e88ad107220943cc92f7026e36d249ac0df0e6e034c39c80091a9a064c018829325ba03b424c80230eba458c7278d990a3e25ac755418181be1cdc06987390012064c018829301fa458c01187950de21b941b3893509620604721c1c11b7a36bc6fdc67b1b31060696e80ed0932008c3ca80651bf6379404780c30f0622b43cc818100ca183c6de8e05867a04da6fdc40b0dca1bb431d80ed0932166c7148db99b7236ba49ad1630de21b941b380df0e6e034c39c8009032600c414992dd087203b424c802300ca1d746f4893506730ce404790c49abf46a46af4de988161b94376863b1dce38c46da860f1b7124d696e80ed00ca24d46f2808f2469379672a860f1c2124d620586e50dda18ec96e80ed00ca378404789349bc338446cc8db9867a2e2a6a6c43901da1264011879500ca377416f8d4d253e46e492384b11c0935360118ddd05be10e420580ed09321e5439c86ed0dca18ec6e1860f1b72491c2588d4d197936e60118065253618346e08d3304be47d26a6c0231bba370c307840b0dca1bb431d82df01da1264032875d1bb2261449a44758046002439c82e701da11d46e6809503260094971802324da37349278065093212cc25c84b71d323a7c74a83c91bc111d66a680091c9a37946dc91d508ea47f48ad44758e6e0b9c6a686b90d6e180c23a80ed0046002403286f10dca475403991fd2322441c3ae837306ce458c6e18ddb05b6099c9304de5881647546dcc0091bf535366a6802309721d7425b849901b2034c07682e70012019439c8d931ba2023c16b91630326030c6d580fd0f0622b43cc81371c860cf47124d4d804612e425984750e7236e46e98ecf22c635346d74db99b724a7c01184b90eba126406c80d301da0b9c00480650e7237948b18193006203f412a8603226a166c41382d71136393c6cc879b0b3137966dc929f004612e43ae849901da371416b860a9b73008c25c875d0966126406980ed05ce002439c8db91c5220c46e98ecf05b6023c6f44db9804612e43ae849901a60b9c00487390e6e37948b1819300620a4c6dc82d705b638426dcc3c9012210e407680650b36030c3c188ad0d7220946dc84109bcb008c25c875d093203b46e182db0b3618248f2447581da0b9c01180090e7211d46e6809503260094971802324da3734927879500ca126425984b9096e3a6474f8de51d291ef604a8193004a4b8a23ac0ed08ea008c00487bd1cb238346e880951bf5396639b80ed08ea1ce48ea90ef1cb239a604984929cb303b423a91d500e60b9c00492e28f7b03b423a87bd05ae023c0118065093a10e469b8e058eba431223ac02309721d7425b84b30932036406987bd05ae023c03280c30f0622b43cc84751c0a390e011800900ca1ce46e89163032636ac01880fd026e0cd492c4e058046002403287390c16374c7679163032636bc07e859888eb1ef404782d7004612e43ae849900ca030c3c088bf0e9a12dc25980d31c0a023c01187950012019439c8dd11c4a3aec0c9820308ea03f40848017007a360a702c02309721d74259849901a6002439c860b1ba63b3c7148de9a2c6064c6d780fd067a4b2a3dec2e70046002407687bd253e371485d80951bd237ee07d92d09bd3008c6e291631b321ce404a8009032604246b8803d0f2a019425984b9096e20c47278d931bcb11d46f0c4390a3e01ec2088cbba3261da2402c02300121ce439b8dcd1c82025440247bd81da0b9c01180090e6e32ec8ea86b700e6102c30d91910ea23844728809109360b6c22791fd0eba1ef265dc0ed05ce008c06984b3097212dc65d8d9310621d7416d84990c15364e01180090e721cdc6e888051c8d32ee01180090e721cdc6e188051c2120c601180090e721cdc6e98e49100b47740c9475d838207146da91631bb1182e04892368b370194048875d2269008e07680228ad3387c75387390dda1b9439b863b1d2a183c65d447b9cca12947364373a5de4bc21a5c499263619e47024341a1de18ea14dc06504c60a6a183c2f307460cd41cf83a500ca4bea0c0d2271c6d008e011849d0942126c8ad856922a905ce1ba833d1665053639c873723ad008e1a086bf029a0d04004802305e60e8c0b9876d069237920b9c34103020c1c0b991cf059e19e4712430780120bcc1d18335011a019425c84b71c4a3b0c13182cf037e45cc06191c11c8d060673084b70cf238340b983071c75008e0a6834100460234032834b03024a7c3b692b5097212cc25b8dfb1d763a542cd8e46830305341a580090e722014772814d069620141a08023011a019439c873706e63a5470f90ef0cf2098c1678e991c82030c101878125ea22fc35b87a310620344065915f052a0a6414b8d491be60164058819508f609dc0c0437380461ce43c483410d860234032814d0696) (q (ReplayFast.packedGroup 6 0x8c03292ed00f2370401c8041041600dc1e58dce89770cdc19c80230f2a12ec94f8d9322c627f47218d930e720254004819302124b7420587cd00ca16643058e491b0a023c01e931c8c174b74032809101861dfc45e876900461e5439c80950012064c0849187032a19c4982867b1abd16666c98739012a00240c980fd22c6102c3e680230f2a0194305809101861e0c45687990cf2166433d8d2f0271166603285991c9d19e66fd8dbc8c1701947248daf1d9e023c28f8dee8ab3399471d867b1ce512ee19b83390ab212ec0c08a5489770ce419b916b0ab21ce404a8009032603f4018916313fa166c2d5833722d60ce42ac809522c627f439c8009032600c407e859b08161f34032867901861e0c4568799126a0cdc19c916b0ab2458c33c8739012a00240c980fd0de21b941b389fd08161f3425d860b24a219d614a86748cf31b9420586ed0c76024476b8daf1d9e482c28f89648ceb098c032915e8c1739949608d9d1042024491044bb8ab202548b189fd0e7200240c9803101fa166c20587cd00ca1ef425d8d4d1cca023c101920b22fd166e39b80df052639622acc40b0dca1bb431d80231bba370c30780231b8e098c563447b812e019439b80df052607f4123847588721d6219bc33908ea1db423a8a5508ea002439c85ab067211d42cd8337012a458c00489fd0e72064c012860b05da00cc6ac806508f638547088e25249a38c404784292446186c0618e330efe09bc8c0447b867211d42cd8337012a458c00489fd0e72064c012860b05da00cc6ac847b04c6156433c84290cea3ac46d746799d6236aa33ac203011e019430192f523c612943e18db510d60cf48e5447b86723994730809108f610a2305cd590e6e1adc361863d0c3639c47128a550ac734cc6d545599d62366223dce3b08f6080c97a43379ab2008c00487391ba6370c2d580231ba219e46e282030f2a19d433e80911b8e098c07580650e721cbc3ae8dd9239a29e40618783115a1efc8af916504ee1c2c19b8bc50ac61564857459b88ea0ce43b684750c16458c52a833913fa1bc43728d5906ce166c17687bd1cca358e7148daf1a67098c7584a558046002439c85ab0eb927f600491a913f91ef61e484a30122356439c80950012064c07e916300ca030c3bf87810f0622f445f88ad0ed21d343cc87bf0f0e1ef449acd97243e04e23dec739012a00240c9810901fa458c0328203002e00f46ba8d6304c60cf48b247878e7202540048193021238ec6b8920f1c21166e39c80950012064c01291630e6e1adc070860301c616ac6ac80230eba166c7328e291b5e3b3c131851f067a29522cdc4a30b35182e23a80231ba60ce40118dc700121ce42d580230946024416880eb00ca1d7491a44758672008c00480650e721cdc06980d901be126425c84b701da1d7423a9163032600c407e810905261d443058e611d7636ac6c1809101861dfc3c188bd115a1da43cc920f026e4c1c712460b8672037c39b80d30e72002423a819300620a4c3a88109004612e43ae80d90c16095430189348ea34b9495a8e3a8ce303b40328d71007a19c2305c0df0e6e034c39c8009067211d40c980310526042407e9163004612e43ae80ed093201946ac8d33011e030c3bf88bd0ed2182c7328e29241e3612305c4990672356401184b90eba03b43054475804612e43ae80ed096e12646e38dd31ba20b44305433980461e5400480650e721cdc23a83391b9a49b475380950326493c0198751011e0b6433d8e9921de122c74a8499096203b474f8439038649da3a8c339100a0b84720433988ea002439c873706721d4494f82e30f7a364c04c8e908ea30ce401180090e721cdc3c38751013243bc2458dd10066064a3a8c78708ea45ac19c80090e721bc43728de922c61ef41b385ab05c2458c01187950eba35343cd87511c5236bc19e8b3f04ee0c2c570479b8e720254004819301fa458c011879500ca0244253867b1c22366419e81370f36226c3c280c301ca46a469f4d4d80461d7439c80950012064c07e916300ca39547738d4d011e455c3cd889b0f0a37840614de9804600246e88d9300e63b4a3c3c33900121ce42d586e508ea1bb4205863b22d60ce4011800900ca1ce439b875d0f0e11cc04c848b00660f041e6914b1b9e377490284330956104c4c28825115a1e0c96d4de181ca357a3c3c47508161f34011875d22d60ce43ca800900ca1ce437886e501da378404a916303261ef41b380fd05c212ec6f4808f01861e0c45688250f321e1c6a6851f23753786076840b0f9a008c6ee8dc31ba6183c2cd47bd8e721ef26c9c023261d1836047922089771b94376840b0c7637946f043398932037c06c80d308ea008c00480650e721cdc07683391b261d74755929f25ba18348b18193006203f412a84bb08e643bc3a88dab011e030c92c8783066a474225dc4bb0c421aea755c0230672364c3ae847522d63aaa6c9c0df01a6008c3ca800925ce47f42588d930cf63aea755c0ed0932037c069800900ca1ce439b860d22c6064c01880fd0526396423990ef0ea238946d5808f067a1d5272cc49900461e540328d33011e030c3c188ad0f32353433d8e291c0a36ba6a6c0651b7a381471b4d338932037c0698065106238446cc8091067a030c8e192308c1b03b424c80df01a6008c3ca80650e72) (ReplayFast.packedGroup 6 0x147c2b38b6b1542090c3578c8a860f0ce41ba87fb25c20c1c7148ebb1d9e0cf428f8b30860f4b842b38e311d860cf4598851b02ce3b6a0b9c6f10dca0d9c004873919f233b468385a502e505de17386f10dca0d9c0048cfd1c8239247088d9900da03e419e8177096e0a6e73480e082ef366439c83391c8e393c28f856716d505360a68177261e053c14d419386ea1cdc98a81931dcd0a6e00487390dda1b9439b8cf91a0e344c69283750cf62f0c2d291fd0c761d2c6874177829a01bc00482e701f605dc8ea80e123fa053c67880090e7216942908d0682ef00240bb814f19e105de25c800902ee0a6c0a78d1c853705340a7856700121ce43c48d0683270dd42b387fa829b00240a78cfc813b1bb43728e470c7637946d040238ace3a1a004c09d231600242108022801302740118009253e05342fc91a92336064c489880b2421064e011809d0bf21afc004814d012a0bbc0389187073e0e8c0f680e109720d5c19b8d9d038639b20a6c09d0046002417783a306ae4a7c19b91bf1b26462c2cc4023813a002439c8737067e02640119163032600cc24580df2419008e19f8099029a0cdc05b80bd013a008c00487390e6e370c6e383071b8a0bac1cf83a305260e9419a80350536122a183c14d0046371c6e182630e6e1ce419f90ef1ba211cc19b80bf016e02f404e8065060e0e74902847523c50c1e19b80b7017a02740048306867f027400487390e6e0cfc04a81930062476439c833f012a00240c9801d0062053404e80230f2a166c2ac91a92336244c11b92108ac7226c3c8433f829a0cdc05b80bd013a008c00480650e6e370c6e38263067e025c8b782eb05260a541cf83a303fa290219fc023066e02dc05e809d0012364c1838dc4867312e48ea4337867203b419b85f908410cde19c809900121ce439b8337032600cc24580df0ac50cde19c814d0e6e1ce4877809d0046019437686e51b8637446e38263059e0cdc1ce863b0956183c93088ff22e50ce6076809d06720024177839f253e0cfc33881e9230d19c604e80231b8a0b3493d433f813a0ce400482ef073e01c40328739067e02548c3819301fa07b407084990ce2030c0478091106119c604e800905de0e8c19a80650f0622b43cc8137013a002417783a30692008c93445f9a316027219fc09d0672002417783a30692008c6e54339813a1bc43728339067e458c4fe9285257e0ec41b1433f81d60274011927a8673027419c82cb067e458c906433f813a0024165839f0046370c167925d1b8d0ce619f809d067212841ce43398672166e04e916305e6483219fc339013a158c175833f011e0244724433f80461e540a6809d0672158c17582f30ab20e7403280c30efe22f43b487870cf60cfc7144563a2c6483404e4339829a008c6e38dd31b86126c13180231ba6024404e800900ca030c8b987831b26371445682f30f7e481c1d1414d813a008c00486f10dca0b941cf83a30762499c1b1409d8046002403287390e6e0ce404e8dcd24da02540c989fd006200cc0a68e9921de122c74a80df093212cc258880505264ae474f808f038648d20a6c023013a49b46e68739012a00240c980fd004a00c419c89fd0f2a02440a68e1f253e39043a8867b1d4e0bc42b184bb03863a7c2ccc4b90ed912ee03284bb0185158e24c84a31c1a3a5225dc0650f0622b43cc9307026d05360488023013a373439c80950012064c0848d7d230e065419c89fd249e3974907876b117e1ddc8d4809f1a91027619c809d029a108635f818189661db20a6c739013a008c004814d232a1d720a6c3391ab21cdc39c809d21de11cc0118181029a374471280eb22c6158a0c0c339013a356419b87370e7202640048421032600cc0c0848a88f7147c5b944219ab20cdc239802300ca37746e38dc3240a12ac075826324c210848bb83cd1b9e10cc7048759001a091a210c0231bba12ac239920508f6370a19bc7370e7243bc011800900ca12cc98d917700660f348a58dcf1b8e37446e191b9008210cc075826300fa1da445e877f093a030a04ec0230f2a0cdc04e929f1b26458c7218337013a4a7c6c98739012a00240c9810901fa00cc018833913fa458c96e84bb00ca166475d8daf1b0a392401e808f0842030c24c91570b563b3a210c07100ca1dfc3c188bd115a1da43cc807b026e10ac19a84208b330cdc04e929f1b261ce404a80090326042407e803300620ce44fe916300461e542ac92dd0976019404885990186126425284a70bf116660118795253e01c4032877f0f0622f445687690f32166433d8e471ae248c401e833500f610ac210c25301be10822ccc77f117a1da403880651b1a3b2c01e807900f609bc2158ee90c42109204ec4bb066e0ce401180090e7245ac2cc9163013a07043ae91491b55027619c8337097645ac2cc89fd22c602746b1814c813b0cdc8b583390976166404a916313fa1ce40048193006203f42cd86710936494414a80910e720254004819301fa461c0ca89fd22c60194061877f0f0622f445687750ed21e643978675249a027469d8079056a490233ac0910ce91cbe0328d9d1c0a3852338c79b1a6e35322ccc023001237746c98dc71ba637446e18091094e16648fe875c8b3303ac03280c30efe22f43b487dd04c603ac04b87370b3200c4148860b852a0c022ccc073012e))))) (q (q (q (ReplayFast.packedGroup 6 0xda2cdc7ed0b3322843ec459581d6483a2b4c37d0581158612e83008ab306f4034833d252110a641c84c6883b107409f879d06720e5a20ec59524060e5a1cec07308510e560e685aa86e716d41a5c1cd0b510cfe3e987a6867321ac403427f901220da0eec8bd0f4105ce8c5802382e6008a0c9c73724e505ce0e391a9092502760048d0480470d2c0118e770672008e2ac8023013a1bc4372817303ba05940a7836104fe064c746427f85e201c437886e506c2491412c41dd82e6008c19f41738ab20dd4011809d253e00243a187391a021afc0ee827f14d62e5417c8ae5058208240b9427f801216642d241dd813a05cc00f929f092603cc04980091a0201c43a1873905e205cc1048cf505820a5c0588ae503ba43342d2417385e201c492282548047027494f86f10dca008c95c855902e6053c0b283611d1a09fc0c9c1931cfd09fe04e929f00464ae42ac817302ca39fc04e807100464a7c95c855902e61bc43728743072a09fc163804f029e03ec0b2836124b207f41718259010e024c0f092d10932107433a427f81f60b8c03886f10dca0c5c1b983bd003e166c92c417386ea4a7c8dc80091a2605cc0e691fd1a1e0f240048d250cf6129c07d82e30ac20c5c14a827f0faa21ac41a8478872b05942fc4373877a03ec17180710de21b940a7836103c2496412c802d08424a24968402380120e7404e86b9072a03ec17180710de21b9424d85590ad2124c049814f02ca0d8492c825903fa19d41b9928901c20734011467582ca0b5c0de809d253e46e439c81f703d216848fb8295251e1f5443587a9106a008c75193168ce3072407045f980e21bc437287670b37053c1b04569872a126c0048d0f09260f241ca80091a1e1ae4690843700d60dd416b80fb05c64a7c8dc86dd0e721bb439b8561062e48e414a8cf50bf6080494787d1115a209420986030d6e12e42d28a6b0c862f022b0c009077a34122acc09d00124a7c67e81651c7d1486104823c8917082411d447b819203342d54475a45a0a021cac4b71c19027604e834b9b9600240b28cf0866f025c856409d813a0cda19cc00902ca341a183c2ed0d6d09ee0368053010d064e39b8375060d05ce0048cfd0b4a3b1a0a6c0970e861cdc8cc828e813b027435f8009029a064c1ce414d8e86027439b814d012e0bb4147829304160b2407981fd004e356437886e501ba072435b83670c0605cc23d81cd0392002467c85a5245e33b403492ef048e0cf41ca41938e86027439b814d012e0bb4147829304160b2407980271ab206f4046834b01c212e425b91e704f6064c0b280230671064e1768737012e0a4c105828f052a002467c80ef245e457a0b9c027003e002423a8d00829b1bc4372814d02e638a472481c906ce064c6d741738e6e053406e80db0d6e032406a809d0de21b940e481cd06ce124c245847b02e5122e0e681c90c06032406a8d59001233f471d8e111c9e366424580690ace0cf472892ef072a0994125448b809e108223dc04f08eb1b0c210c65f010d0536004814d073b344c0b28e7e867f1d0c0b283be84f70024680833f1cd9030e3c280c2829b02740a6827b02ca386a13dc09d029a15840348d59037a124c1ce837504060cfc24d80f7011a39b407780c30f0222fc3d187cf04f60a548fb924b032a3624080817c873b393c19fc56702ca0ce63a186f10dca0d7c1df8372829b35640de808d001233e467e8d0100d203bc24d83750406030c3c088bf0f461f3c13d829505320a5c6728cf50126016492580f319d202c4080819502f9027600486f10dca053404e8dcd19e2370c96981c902ce0d9c6c78dd7067a145c5b9409d813a0cde0048336860f19ec95d4193867a301a04ec14d039a1bc4372830706ce02740a680dd01aa0024249819306e61694247845924fd064e0ee831124790276046814d01ba479c8ea87cd013a3a6470f8ea71d2a498c1e4860f0392368c08281930cf63904415929b1be6011400b874d117e208c8f09300832703748ea85690ace073474f409d8dca053406e91d50dda18ec378809d1c523b5c90581c906ce36e204ec14d039a053406e91d503264c8404e43078392053204ec09d1c9d0a6e22f8086829b4c840a64177a55602820a6c009029a05dc987829b060e0cdc37886e506ce0dd419c8e291b5e0cf459f433986ea102c37886e506ce1ce439b8339073a0cfc5e186790cf60cf471b433f88160ce439c85ab067d0e7625a8ec7067f159c970833d1c610ce61ba87390e6e2ccc59d85670cf64bf4773430780120c1c19bcd0702ca39da183c6e502ee1bb431d829b261e1bc40a6836706ea0c1c7148daf1dae482c19e8b38860f0a6c0bb930f0de21b940a683670326477c1ba8307066e1b94376863b0e6e0ce471b867b24b6386c1de8b9a86731cdc19e8dab1b7a19e43a54337819a036437286ed0c761cdc59d8b390cf638dc76586090926123c774804f217d0c1e004873719f233b497f8d24853705dc98786f10dca05341b387391c8238446cc833d0536102c8a4873922b22dea14dc6ed0dca391c31d8de5171505de37886e5029a0d9c00482e702ee3734678806d01f20a6c25b8e7c8537370c6c7833d0672374423d8dd882ef05340bb830700e612dc8fe82e702e603e414d43078de21b941b3873923aa0ce40b983071d32387c74a8e9f1b46) (q (ReplayFast.packedGroup 6 0x2184459871c9c0b16f43424dfb899e15ba6f9c2eb24a537a6034882923da45b48f8800d048d379604993229bc3007411b4dd9879611548714dd7a4323ada6e7d209104537361e4843f0f47104c65d807c8ae712d40e387a30ae607bc2d1488f80ce147c44790e1027d372e37e823c9b8f0104075826f089201f26e0c5d10d1936f60208433082636e665d807a9b6b073c087818a8f4715cc3d14daf8c0a1a826d5c0f91b4f01548604da383820cf409b4da181d2011c0504d9d8316461408a85789b33014c23380869b2f1da403e48a785aa080c1ba833d114d17e62eb85f88c4700cc085810d073a188c31486f89a7700ec69d47d584be1f521ebc3d707aa1be26c9c08f05ae463a23ac08f05ae0dd423a4d8fa28a091a2acc33d0ab21f0412243bb87761d1a453c8a70501363617280fb076a0c5a3bdc77b013d36260ff92ed228a09126c2c4a1093a41c4832861b1b07115c2114d7d80de075407043b7876e1d1a6a6c03b088a35326bac44d1ae301ec3b9882b0991359e0cb809e9ac7172c87b4d5f8b021f726acc2e7062d19c603786709a9b22a403d4d4985b247c269dc775013d34de1ba81bd02f934ce15e87469a3b076468e47bb840209f43dd82309a5f0f0c2084d258d560382690c107028d347617990cc9a3312d42134d138b961a4a687c78f0ef1342e1e58d07896a438a682c1dd02fd340618e837699fb0cd41cc4cf9806a08f267ac61b073933c686f875299db032c064839e99d30afc3a34ce58796438a645c86d0cde1da4957807d000e1042603c6fb0e8d2f0609c91b30f152e6e28f813e96d713dc09148a3852a228a59dc1d90b452ce641286a295cb048c2b1c5630ea529e61e5839c94ab180c1ce4a41a45601f24fec4b70796108a456c0eb089a22b2453c8a70fa125961e18412926b12dc07048ff8796115c20448cf80b203cc15f88cd836602c2465c2f3074123261fc910521ed231e2fb8408918b21543ec48c3874a0e6245fc3cb081122f63a0881307510f461e883cf0df122d60df886c915b128426248ab86861fcc3f347df859a0a5c10087df04f91eee3dd87d091531dac904809e914f48cc3ea48a3832a02c21b2c1b30e8d0d761ae86eb06c922868f48412897701c425d441d838a107244fc4ad0d4905de0458176913b01a453c44dd8e0e492226dc4db09b9226e07791f28eb301ac3ac4897811e4a3a44ac0ed255921a60488868911f12948f0488d81164a52445c63d21d910860368420853701cc14d4889893a4b62442c08b1b4d169600485a490ff1134872487d8e72434a03ec06500f901e6032807880ff019403f407b80ca01ea040c06501011a1e39886868d071cc434146858e621a12340c7310d0119fe398867e8ad71ccc2b5417d811a05f2122c0690489028604580a08147022c051427d811e09f20bfc08d02fd060e0468182882b01ac20a441380d6104a23cc09108f110460358410883301ac20c441780d6105a124c06904910936034824c848f01a4123424b80d2092a09fc067027d04e603381388277019c09d413d80ce04f209bc067026d11de0488476813f022c04f4281811e0a0223ec09108f90dde39a83768adf1ccc2b7456d8e6615b21bdc73506f50de639a837890a722d44294877916a21f2402c8c510091eb646287ac8e9f22b43a74875915a222a3ddc8ad0f751e3e456878e90db22f49614749917a1d22417c8bd112d205645e882e9027205440947f1902a1fc23edc8150fb51f2e40a87ca8f6720543d9486b90ee21d2431c87710c5215643b8854909721dc42547b190ee1ec242dc8a1112921664508888905b22844164843914221fa3adc8cf0eb5081e46782069083233c4474837919e2212404c809113d20d6404886c9063202442d482b9012210240fc809103d2096435889c904321ac44644df9136137a40cc89b10b11d3645f874c901722fc40c47b9917e1ee23a0c8cd0e81201e4658740900b230c3a047fb91921d023eec8c70e811b6645586d88fb322a436c47b5914e1b623adc8a30db1137e42184de840f1ed410340178eb6005a3abc757002d1d4e3a980168e9f1d3c00b474d8e9a005a3a4c749002d0e4e1ba81bd05ae0e4a3eac0691acd1f4e082806723551f3e03892588f9b1ccc94647c3812e44023dfc097220517ee37e85fa8f7b01c4850425380e2094a347c7370d1d096e038825a84af01c412b425580e2095212cc07104b10a4e04b82928517025c145428d812e0a32147c097051d1e9e04b90aa8523025c14847258df61c92285c6ff0a1515ee39c857a8d271cdc349457d8e7215f22bfc7390afd15e639c8578884701cc211414780de051a058c0930161180637e86008bfb1bf42fe45ff8dfa17fa288c6ff0a21143637f850c8a131bfc284450f8dfe143a348c7370d211a5639b86948d1b1cdc346408780da021a393c6fb0e4d1cae37d872a8e531bec39447a3812a427a0c6c0950319062e04a818a832302540c8442580e61092213c073084d1e8623981728327025c0c9479b801248a23ccc70f22211e561e990d48f23014c861478980e2424a3c3c0091a491e160048d1c8f07002468c47818012344a3bfc0091a1d1dde0048d0a8edb00246804767801233f23aec00919f11d460048cf48e970024676472f8012339236ec00919e119e60048d068ceb002469045f98baa) (ReplayFast.packedGroup 6 0x343e21684390dfe12f425f80d5018e01c4037806d00c6009400c809d1e1e3bec79385071de6409c68788ed0e8e0df41bf80b103163bb47808043032e027c0dd92aa9a1f12fc036806f1df63bcc07f809d0dfe13b4864819506ca3bb4021809f1a1e048a813c06d01160244776848d1e55235e46b8dee91db0b741678f330d723c72391c8ed211e1c8c846854b085601cc03680290032409c8158f28a04f10ac0368029003210e42169026a58b3d5479452c380e601b479484371e614a3e2c385b28f47005400287a2a2630c5c361508fa11a3d2695a8f48a11b25242a988eca05710e422286630812417a813d0271e4d3d5621c844520bd3d3e6e7809e86d71c441b587269e9301cc036893f927e42342278f48927f10e421b8f54923301cc0368f4f0872421a476d2b5123201cc038806d0032009c7a7902b210e10e4476825f04ce401c947908e91db01cc03688ec923301cc036891911ea23c429788ed9fb623b248cd13100e601b47ed893f00e601b448c8435089a403e95a8f48927f403c49f50278cc61022807c07300da3f6c4a14dbd878636f249fc07300da24fc7edc66908dd3ee67ed8269201d24fe96080d901aa01cc038893f1f72405c96190269f73036406a807100de250428d8fb51f724b0e2d1815b1d3d4b06039807100da10d42268f1092874b044a1852b12b54b06294853512814afe12e825f1e414af68fd832ca5774bac180494586fe3b3a48cc9190f32251295cc80b07cd4ad606c80d50b514ab612687c1027d4a861c080af05914a6e1578316a52f47849324fe984c6097c7f449458486251294ac5c90c6d4a46039806d1e52098c82351338032009c11e48c58e122314899528f8cc608f2716c76f104e10e4716528d859e22723acc759048d4a1637986f704354a061e1842f082149fe0ff927b85ba091a939c4c31483290441e481b893611dc1f3881b106549b625b8422a4d318848da517d85de45f2933c0cd01961ada931c0fb076a07ec2da816ca4c3159c0c1525f838a0b7c1cb525d80ce070c937525b81e606a4058525987b61be2928c2d50499493e0888146a49b06b4849524781e2021a17dc0910cf6080c17d8247248e1f1217dc2fb249309f43eb924790121a8217dc2fb23e747cc35052459c861c7a47cc22d044623e2921c07104aa00b40705241916221ec2f5485d90ba06822a3c5470ff148f61f191e58b7a17aa364c6c90d96479291bc6cb0e3548d62438494a44717249115231870202bc162522f8a8a3a7a3e5c8830f9609c2914d00b203219ec81052278fba44241964d8f9b1e01f2906c099012e4832911c65b21ed3dfe1508f7ea43f1c3c3935155a2aa16ca90cc5510e5148463ec920f909613ea906c6e70d25482e35486bca40f0fe487b520591621fa49325203865e1fc445d871ca3fb17b48fdc8430fd9474e1be91d2a3ef0c6c19751f5823206da8f9c82524dd435e86b9254a3df1bf43a351eb8b7a17b28f4c4cf09f9477e04c809523bd479627e91e3865e47863f8884ca3bf13842bf51dd803600b411b51db8ff6210c2f551d990b61a026e6c4a31b99475e16391d5803600b411e51d38126025c94b51d18e6a20123b2c7651175473e18e911aa39b00ec03d92931109472e75384faa3930ba41088254a3874b7c8e0d179026d46fe17191b4854f1fa440282a70665230634c8277118246f690d8376a377085c10c86f8a373023c166926ea36b082412a51ad80d207fc3a44d838796360a8d5c0fb077a0c5a8d4c60f082d468e0828deea3330244252886ca32b09bc80f519185b607148f8518f83a2062a8c3c0fb2303072c070517f81f645ee0e680e0a2e711148305171896e109a8b5c2e1055e45a6105828aa2cb411c82a81cb05ca0ed41cc5163a14e1c6a8b0c5bd0be145764c5909a9b7336e420847df8cf61f7a8adc03b013d456633d847882fb06ec082817ca2af4be4262515590d6201a888c0ed093637ba5b5c04b16d51a8e33d86a2a207025c17580e0a2031a3c877478d888e13dc3c6807aa1db03fc0828f588f1b1e3409150eb8226451a6f7c0671bdd43960dd817d257a04e286ac5f70479434e0308036a19b1c4c37c50c3839e043c0a34ed7895e3b5a860c1d105d60e6285fd109101d42ee2dd85eca15b133429484fca15720dc43c50a18b7645c284fc7110cc61c9a849c109031541c61fb85109dd31bcc87b4ee789c21fe2772c4e10a113b6e2a18e9e9daf0f4c2114ed38a121bbc3a34ecf8e721d1a765c87711253b1e37d90b69d871bb43a34ebb8e4a1b9c2fd4eab86361fc41964ea79096201a751c5810b653a7e270850a9c2b1a5c70a4e9989c2143a74ac7370e8d3a4633290f69d1b138473fc4010a1d210629d871c8d071a6446088410d0539f61fe85109ce703ec2db81cd219d39c620085fe9cdb1ffc88492649cbb14b472e84fc9cd3172c3464e65890e15e2730c5cf006d397642588b90e393966175839e9cab22c438e4e518b9e173401b4e0d8b123832727c537227613ea724c4e10af1391e185915c9bf7160c6fd4e43a4f20ea20f7c1ef03be0382720c5450b6d38fe096850a8347047c0d147aba4361eaa71dc7410d8a1c7271bc5cb0bf538ce4c587189c630c4435f4e29863a0dea712c5472219387e105828c9c2b02440478e049c23262c38e4e0d811a022c0d04e098f9a))) (q (ReplayFast.packedGroup 6 0x127c47580d701aa031c1da81fb032a23bc67e813691df028c014807308563ea401e806f1f7e03b407f8071202e1e5c86f91750ede048c97684ed118e3fd2475c06f00e63efc038901700c60d7482a82db067a234c3aa43ab805201cc0378fbf11b218f42938071202e163439188eb12ee23bc1d58385067a0d7448e43ab80e6411c82a83b512720eac93c871e91df028c03980290b1a23ac03888f5202d23667d4806f005201b408c816c8053028c7d4807311b205a4014844d20a100a60b4842b11de4b9c7d480a3007a01cc036877f018e00a400c80eb1e0603fc5e08f1b2582098c16785950ed61dc48ba87b90fc63d2496981ff12b210242ec8231052a0d940584959818e00642768123032a256278dc073259d2f0603992cf01d600f403992c10b2a1da43b591b324123d245e0844d1f192f06039802701424c7414a829917821efc7f24f0380e601bc2268fc6978301cc0378fb31ffa03fc6d148ef814601cc0b488ee91b310ac0398bc111b13bbe222844f210523be22692da91b33bbc1de807300da1dfc08c80d901ae035406380291e061d1c35c91ab09260e0415882b903f605a496092d304be236408f88ef245e142c75b86f30d1d3c0e0398f029e2f07048324f0382d24b3a777c07300da1dfc215930d17834b9c97f49598c1602c24a1c07300e24a4480b492984be3fb21dcc0730032009c6e58df8814701cc0368fa91e523c6c039806d263e01b4039892909ee3cf44a1806d00e634343bf874700da01cc06a802507724cac999806d00e601bc77e80ff02721e5c904801900e23c44063808d01463bbc24680b11e8a0adc15e849b1e3e3c5c07791a28147010c0cb80a3052a0e0a4a1c42b125207ac4a1492980da01cc08c80d5004a3d1c5e08eef12523c0c0d4818c925304647a3931511be25640ba8928a62b01b40398bc11dde01b40398d0d0efe0d925e0c06d00e601bc77e80ff262a3c0c0dd8bc126613d1e2938e9f129d3c6e7d4806d00e601bc77e80ff00e23c4479480d5004a4c9c7a3852b26524cb479a8da30f2e45d49978f1b2667062c7814f1b80da01cc0378efd01fe01c47888da30f2e45d4997920105b6031c00c93311dde233c05882b71e120a5478d81ff112d4cc6021819702454cbe036807300de3bf407f81950366048c0218eeea65b0ee406b80d5073d06ae06a802503554cae036807300de3bf406a802503763c0c0d5c1ab03154ca603680731a1a1dfc3a3532780da01cc0b48f28a64b43dc991c6f30a1d4c862009318a63f05a47a3514b885a3d0a78bc2cf1e2d1d2e2c680d901aa01bc0368029004a1ce43a591772296147c2d289589e2f0b5478b531d8542028298cc5c921ed4c5e45b871e906b165c41a879ea61b035c06383b71a660c5a7d4d30d02d23ea298ac0d5004a451a989c7f106654c3e77984391f454c36986806d1f5210e40ae8ef2a61b3ea4039815d1f454c2e382871ca6131c6c983d137065d4c160758263059e21b46f78769000601e2980c76900f14b2e3c18d150e8d3ea69808073259610e42268fa8a59701cc03692cb1de94c060ad92f180e64bc421c844d20cd4bf621c843525f94bfe2228ea8a5fb01cc036888b1ea14bee101889ca5ef1a6c116833325eb47ec2f951ff85aa47fa6c4c25f1b114bc6039806d1e5210d479652efa466091a946c25d25194ba690991f6a5cf00a400c86ff0dfa1022972d30b0ecd4b863d08780a3d3160c8f452df885a3c9a96ecf4725b7111484052d98d960cba96bc8b125ab1fa48fb52c180e601c49609024a5a7113480052cf889a113c84448f584c623d2965c4351ded4b2641391ed21be47c4005813884e71fb43af8272a4c716f434b85eca26717242fd506585b63ac231cc7e9066518d631c86e70c69231e0148019118d23ae215872300e601b447388eb1e5211347aa906720ca3e8c2838554a0cb23ac03988e700da3ca422690671eaa113c834806f1f7e01c480b84bd097e10ac39180d5023200f407f91330ed21dac3b891b3241245d43f18da320aa4b247c3906524c6065409184ed0aa9419603780731f7e01c480b80c700c600648239291059e0c0414a80b1091a4194048886d037606a47e852c980da01cc794803d023203540378027013e22140ca82950f7e498c81a8299208d44ce03680731e5241ac038901725da3fd47a4c5f7226524662fb82bb047523ae7a484bf11ce056c0b48445089e113421588eb01b20354039807100de00a400c8ebd123242248408fc7204a3ea42d1803d01fe3a7c20485f720024bb43b4876b236648246d1907b076643243a381950366027c7c652ab8dae1b2c291508d91a221b2807c4870d193d26473806d00e6403a7a0c0af092d239e4738f489e1b354423b48e7885a10e421a872301b2035403688e71e7e3c9c7a08f0d0b4613840b1850e9e1b01b42168439086a3cfc215855491f30f2423b48e788561c8c473855511f1343e0dd91a2920b0e241bb48f9886a23e2473c43511d6239c47cd2b5123123ae06c80d500da1ce42d3878491cf343c21c85270dfe18f43918747211a4aac1c08f0d11d624144738401063a1c7c47c8f2391623c563f4832c9e1b036406b80d5018e00640138317046e16a4038806d1e2a3c3412e8f22a5574234864520584524952847d2050e3d423637f83b90e8d40ae116869b0be5) (q (ReplayFast.packedGroup 6 0x11ba9c1c4b30d6d4e0634b8804a6ff1cc42de869721b217b2791c31b1e454df60b48362a6f70bcc35f47ab8f5643529bcc0cd1d6d4dde932832f06362cda9bac6510c8a2af29b9d1370e3d4dc63838b72a6df0ad424b536d80663ada9b5c37d180d325e29d8533192d4da61c392f0a6cf00a44a453658a921fe29b1c403092d4d860ba8e28a47b1c1491e535f806200cc14980df1d6d4cfe06d80dd267d4d760b78e28a6b714dc727871ea6b30464197535786360cc29aac3f91e814d4e17a83aca6a34a7438e534f8a62316a9a6c52d1925381634b8e04a69714a465053498c9a2b2a9a3c1db01c1393e45888451c9d4cd639885c10e06229499a51cf8e6a473a9a2c84b11014d0e25982ed267d4d0610c820b0bf54cfe14980351d6d4cf62968c96a4470fe491141cf839e043c0c6533b8e3a4a3645887e9108a4a3299cd1e109f94cde791871ea66b22c438d52d9900a1f74458910925b21c6a999c6590b924cca98cc65926313a9e75384fea6671c3c31853318fce0cb260ec5310a763072445c639116121fe445887ea65f42fc1d6532d81de431293cc3ad24f21c6a98ac4cd262945ce8b98f2c90df4454437532b804208f2994c4b30d7d39762668e5ca1f343e438f53279c52447492a531f8cc617ea98ec11f11094c6e1f190f4a62b047c72ec7051cb94c460308496a61b1fc419752d7a5ae426a983c84d0fe247da97ec31b023e4c1c84d52f19c86426a973c40525b708d42ff52d38cca0fe423652cf880a125a885d10b06654b2e08f92c38a02478419952c184220ba41494c318a6a14dc2948c30a53f071c0fd5291838e0382946c4fd24f71b5c197526193161c7a928c1c70315491e1b88e80a47b14c470851a981da49ca6c9c1bd1b2511d60de847489bb1cd426e491b8c7e246a716c0ed1c59206e1e2881aa32301a48c8488f8386223a6d7c4ab1b5d156616d85588c4712dc311489b8942226a7d9c0fb1f653d1e3828f46a30f0404998517d808a4c728b0c1bf24c1439634b923ca15b12ac8d4508d81d2027a78dc2e5230d377608290e49a9b03a46a6489785ae225a434c4a310d1223601d888c9ba7018478d4977893625da4acc1d312b123ae0e988ea9ba31a5c8b04dc583aa45f2465c1d9119522162c390ac853703e414d487d81ca2212004c00910f9370e04687370e7202446e990ef1ba2023c6e2929f1b864c6c6ee86ed0dca4232920c739032200cc39b918501ba3adc0e880228e97035403680730efe1ce406c874b0b561e128d1c04f248d1e9e17487a6a2cb183c3ac50d5811a023c714509389720bb4070508d8c1e18ec4c25027896a37627fec5410b6d3fb610482529fcb190c112869b21753f1e17182589f7f00c400e823c9b734c44000800f1b713ee612c82f10605233607988cc9f670ef40fd4fa98412095a3d1c7a304913e3637a86368eb31e8c3ac4b3b89722cea7a6c20324a13d2602e81329e8f14b426685249e8b10e47774f2f8e261724318488b9e5e222a43fcf2f10fe3d424fccc21023e27e2797c439259d3c6e15785f71e0b082c11d4f0389c215ea77fc1d321253bc607484a102ed2f0637c83d10ba600da4bbc3c508ed256e30d926c8f8708443e14577822a15dc8a349299f72098c4944959896215d42d349538baa121434649439286088c11489b69287264c11689a292730b8c12a491d80b602c248dc7030b76490438d49199232254c298894e923314dc296895a918f16ec31f871b116221ec452873b0bd50eae307927a805300a446383ab087201bc03684351dfd23d62c184cf09f5234e4588583099e234a477c1ff251923b6158831691d715d40c648e7846e17fa46cc987232e46e2463c8c7075705a41d548d787620e82469c84509f5231e0148439118e00a428d8968918f0eac0148fa900da4bf4216849d1e7e236446988d7118e03fc03680630eaa022c0488ef1091a3d32463c06d03763c140d588c691a701b401483ab1f5203fc24e88d300e23c4c06b80d5066a0cf41d08f3691b301c40368f13059e0b7479086b91ea5235e0368d150f0603a40778ef1261a3c82469c07100da3c4c03183bd07663c8479b82cf01de0cf40e0875506d2234a463c06d259516563c18746875700a47d4806f00da006401383ab1df603fc216849d25863c9c2ca81c30a3e235c78e88c70086012477689191e0d231e473806d075610ac7d4806f1df603fc9788029093a10b479385950386147c46b8f1d11b21e5c8ba92c300e23c3c03188eb118e3c1c0ff874d07923cac2468eed01d223b46f748eb80da01bc77d80ff00e23c3c06a80c709da048c0ca854503f60ed41ae8f25067a246a473c3ab00da00a421690271e4d235e036806f1df601c478782cf01de235a2cac3ab00da00a42ca92f091b30eac036802925e23ea40378efb01fe028c2cacf2f0b6a239c4bc43ab887200a2051c1c30a3e04e2014c073014600a47aa80a300e600a41d5844f20d50eae0398029014601c480b8019004e03b41d5876925da43547fa43ab8052028c7d4806f00e63efc07f88d901da0eac2da90690386127c4758385236604dc19a916500e601c480b806304c60b3c84643ab814600a40398fa900de3efc0768071202e018c1d590690386127c477904712860b3c2ca908d0ed123be01480a31f5201bc0398fbf01fe03b41d590690386) (ReplayFast.packedGroup 6 0x535e42290f49e3b40347f48f1c9b7301ac6dc54d597522efc87a8bb4a9a7042c08686f8a68f154c39241e783ce4d1aa68c1cb073d5306a60900d04ce3c72a67c36d06bd53369d48b3ea9971bf4a64c3811d29531e03780d5073e0d72a62c4e90af5530ea0b871aa98309941378f0e814b029416254bf8e6e439aa56d4ad092552f66298533195552ee5ef853317d152e65fa87c9153d4bd697a832ca96b09d4a5a54b782b211aaa5ac4730d0919fe2de867e954313ec2668aa0a9670b941d054b18e2618caa57c73119052fde26784cd17ed4f2e11693caa7671c449d954ad8962375aa55c92b107519863308724a27f154489f520f899e483aa53c31b294e4572a54c58316e9529e293850b0232446aa19d4330bd952961fb848ea92f1a5c398822d0fba442443b9496a947193455d54a187e2143a2f8c69b0be14c5e98b85eca57b161c5494dd1a57a37422f8c22d0fba21dc8848333065a046436a85f10a1d47ae34b91ea9c1314c4704549f8c9a2932a4ec0ef09894c5e4219316a937193452950a7a14e1c7a46cc2cd11b139563838e54a933129c23b54979ba213dc19951eb8e32429e85391eaa92b213c45754938e1e197439354918e1a326aa47d1e109fd51c6a3887e6a7cb4f9463953d5845a4f52a46c5870b0231a2a45c66928a5522611682f905514ede38793b68be30f742f854878b0e2c0aa42c12d0a96142a340c5bd0d01520e1149480a1b31cc486c5481a75247ec8f5547f845a51f695e91ea996b1ccc3988cb4a3b31fec2de91d88c27090c309547b87ee513292cc4b324b23ada49ac073126951e61169226a7d716049f55477a68a17caa3ad0f700c208da704c7051c1151ce23983dd091d51c688a856ca8a7154ca29546f84462aca275c031006a13aaa36c0cd0b5151ae3988ce0a8d30bc4129546784021d3c3e88986a8af082ca2b43e98e92205c1f4546595fe191459350cd8dfa172486651f58e6247d271dce3b0fe20cb436886cb1c214fce9f99464a46f48dc19654659846194454c54638e0e1c0c5b154618b9e08da967c0ab259d51765c0853516ad310e18d8707068530c617c83a698572d7c29c8b50983b30ac6188c1d28b930aea308c2b1885518662c8c710a66307aa2fd0e30c69310e621852b1931517662f852f1849516e38387031715239e01a80210b9a239aa2cc095012606da888c091222138ee45d8e3aa8af0b8414654558e0a1c1c5b6545386de1cb2a28c5310a7630caa27c6590e55513609685490a21512e2938510a6b3132c36b9358a8931c142998e10a88f088c19654458c6e18cca21c4b721c54d669ac850e841f083c11b544182de15ba8fac73319810aae3ee87fb2212166419882ab013647d2a1fc22327514fae39993eaa87b50ac0d2543b85420ccaa1cc707171950de3818e32a86b42a445886d51e2950ce36592bca863015c058542f8232149c445c88b0e3d50b60968510a8571ebc3d991090e821b441975429a3f642ea0cfc589033d30be298853b185d3aae34d8eaaa84f150c2db542589aa15aa95bd2b70d7544be388854b225d3aae1168eaaa8471c4c2e986f8a84308b41148a4aa83f015c07a80b09447288c65885851455288e2c085891445480e18d9202a83b2df42c08b76a8371c1464854198a7630b2a0bc7030e0a329aa0ac12d0a1d504e2c48cb2a823459c38e540f8c9a26aaa06d0a70e31502e08c91f6a8132c7c1118abaa80f172432b90f6a80b026c24b54038f2a18d2a00c53319254ffe1118ab4a78f4f1c6e84af18d2e2bc29fec22d163d4fee25986c0a7f3046474f53f78e262f029fac53118b9318e5ae858116bd2c0e58185811609281650285810b0a281a502cc630b1228123b0c7610e354fce3228c26a2c71a5c8b191e4a41f135462f50e587c643949078880991f13346474a1f8b16287a86cd0d923c942be129863a8bbb177485750978fe2425a50fc5830b0e287a9f8c877101d4fbe0308408a7db1c0c70853eb899e472a72ac31b114a39529f4c64d15654f9e40683aca7cb160c2c38cb2a7c714b464d53e18cd21cb29efc0f301612bc634c8af0a7bb1b6c36f8630a7b74a8c9c153d99d6e12cc35d53d784462a5a8f1d1e30a014f561148a4ca7a31034322853327a14f4e2c389caa7a31c7445b88590c214f3e18d870b0eb54a7617c929ca79b0eb4402880c9cc318042fd84051cc14f2e1148a3ea7934e7c1d6534fa69e31aa9e3d1fb06654a8e95186c2a56f4adc3615307a60e22129e2c88518014f0e2669339a67247da9e0c885109a1b0c4099352a13f0db484f4c2b8a5a14e461553b58e224ed29dfc22d1e473c8c84d53bd8b0e28b29ddc11f23ee2b829a6c11f0b164e649a6933aa773192c87253b78cba4ed61b68726a767153488653b18a5a2dba9c3c703270d4ebe34e86bea75b197c35d53ab845a4ea618d832ca4b30f6492c5313a6261d029d3c6630d754e9632b938d0c6a1b047979286a74714b429b8c92a74308b419943db806a00841ed4eab9d561d029cfc2f50d854e7625980e0a7370c5c99443db87b60f3447353998a6e4e5e08f933aa72b31cc2c48a0ea72747ec198533b8d924cea9c8c63d0d754e3e2aa901aa71b172432b85faa71708a485d53898a5a28529c3c63f0e351b3e3f787f110961d0436784fea4f749ec27f534ba69633229c2c46900aa)))) (q (q (ReplayFast.packedGroup 6 0x501a585c6a90d1d086e10d81e918362cac566822305f22f74997925491a740b47bf8fe08d0740dc82582991f1118a693386c087b702645d1421b843607a40d7868311a62c2c249938d280e101411b8209005a3b0c5d5821d07e617249b386fd07b6500c39c951117824334a6e862906e254342aa843720cd2c2e4698683043606bca328b0b0aaa414c7c982a105324024769903e87b70f6c9fd8eb69833161c54f48d38d0618f438f88b10fd2195c0d7884516164fb410d8f7911a6087492a832d17b62ed45e78bbf0da23062469c5ff0aaa173c14888d3205e3e0c14e8fee9ef30f747bc92552812088c54f90f515553de65da8bcf0b0e5352469c8d3052e0a847c048d39ef20a647f3423f8eda008c11f87508d07086c36181af092607a431e871f1176204c45888450fd2195c0d7848722761a0a3afd255179d1a0e469868324aa4fac58688f5162d1a0e5e288f5176917d639b91ee843707a484681af0dfa086ca03938d0cae17241f98405043a2eac3c88ec3046e009c016820928be124c8bb951117824fdc314855510fe543210dc1af092607a410d94ef22de1aea10dc1e9211a0f6ca7793670d0653cc8b982f5035e18f438f8497259e22c445b88bb0bea17dc3f487fd0ebe204c1d3821b04822c2ca5c950114ea2aec5658aab0e6a30662c386992479086e75b80990b525314a84803702de086c1928c19070e38a4a828ae098332bb453a822329991a0e0f4908d29de06bc9079407271a195c1f98405046e0824a2f869d092611cc6088b9d18322fd457a85870e6a09dc34154dda7ee0dc42aa9074a41f53bc0f48c11173a53745fa85870e6a483aa84d4c50af64a1401b5465a8ca4fb4a7ec6510c8a2b1aa62c187298953ce170828ea9e316a42be508d81be4232a77c1e929db172c88794e585c20b9c34754758b964e34354916b0d1d50de170828aa82b172c2fd94f325cb018487b520b8cae482a8c1c647150d45ce06d9182a2df499c6ac508d819a0c5a489d16f12260a643b35033808e4232769c20b05213b0e37a820d28e9378613b9326975700c46f04ba3879a00da5cfcb9f174614e45d54b9f8a6e2e7a615ca95048631b2589c0ff0271230618882c886bf0bac149423f8e6e08fc972427d8cf609f20d7c1e9035d0aae8bb8022835f06bc09682ab035e2c4c2a28510855706bc58981b306be0aac37b941486bf1bf476185fe855702bc954805903662c4ca0386fd046e00d42e790f722e606a434786fd162606bc02c8237273647d4a0381b30b9e43dc10e82ab070a23041c2863d298622c43f48c2a85574e6c8fa821d06be334ca7c8bdd19c22cac661831d0d321604155435f8c7a016411b8209006a4aa410e91a3084a530c45888bb0fd21ff44099509286e3b4c09681690a1e132c37494ef06be1f248198a74a7371384a0a51738d7253b43a3932922ed23066698bdd19c22cac6618581063a2302615d4372a112d36615853b16991fae3f5832c835f07ac0d75039a1a2123a819d505206a3c64819843329c9239e1af815706cd06be60e9515273602bc58994070dfa06bc02c82370b9e43dc247847f1dae18f402c823704120834954821d23460d2c47384cb0dd2155481c503b85e61ada81cd4ef27da45cc1b8903929f21c7c45887e92a12544c1c294fca07340ec216903891cf1ce4a7841af96264d9c9cd88e701261bf42ff86f30b9e02ac0d7847f006e1bcc0c3857b0dea16a40eb8125022d06be39c81af0afd547625a8422aa370d9c1b854f9a9f22caa9cdd51511ce02bc589939aaa33147c687539b814e123c75b80df2735545e5ee8387171d53ee07a94faaa2b2c4c37e85cb0bfe1cdc4678746aa273074a1b871f16562b345ee8c31217f42fc92a5437916222ec3f48813074e495453a82f915d94e962e58e690d26082ca7b48e7815e2c4c473520f98322bd460d8c170d3250da647c6991595319e9078c8f18cd44c60c2857a96af183c6de4b4d969a2d4429b8b56962702bc5898657271a016c11b80a7226200d406f86b121c64e92a88c6e92889543e38994e90df154367918b58aa1700f403d5509a4aa2e729f6cc2718a6314462285870e621a649f68c54aa0f31443238a8eaa0b0e1c13b8b8caa07298453a838714fd3fa611193269e3b3c747838fe91fb152e645d8813297154061118270973f14ec5cf548d844649529f2d48d27c953fe54f88f5156553f60a88366a1eb161c87a53eb8f920eb4a5c8abb15660a8c9f554fba4ce1afaa7ccce104ee2f72a75c437089e3ca2589d1a3015e016c589848d25c21bf4a755465a8ca2caaa7bc6930d5a0a2aa7acaf90a6e2bdaa79c5cb0d264a9c2fd4b13891a2c4aa78c57b035f06bc3a354e9864a53a2a76d1430e8d2c4ea7686be96172c34a7784cd16252bf657e8b1d0a6a2c2aa76c0af29da1bf402d94f301be03741cf94f0a9e7016c35b82f329e3008ca7554ef95da2cac5948b27063a4cd2a76c0af00b61bf439b94eb919a1d1aa71cb1f162e163c5894f1da9c63c72a74c327006d539e1788254a287450c01142fb85ba0bea982c069260953965d4909516b1538e134825d1e1d53864bc89710b1e25a2a6fc9550a5225a2826cf31209a098c80f54dd94fe305c3248be6a9b706dc0ed9146a9b349545da545d815e124a89cd45d16cd234e60d8c1717ce2fd460488d32271) (q (ReplayFast.packedGroup 6 0x162c88d45718dfe42da1ecc3d90ae23ada9b9c11924ca149c9b94eff8afe3bfc2bc555f845a50caaaec2292865556e2008508a7f712e49fd55098486542277ec0651df908fe3a182c1047d3bf6033806b1df9556603280eb059a030aaabd53504d20bfaaaac6ff1d9d554e57382291479554615583cd0045553e9dc85392819553602f850896171744585554b8d523702aa4d0550c12404a8b2c4ab22c9551e072807caa8b0bb41495257a12a0e1c92b55438b162012aa0c22904462b6a107c053041d54d601f9534aa7f09bc040553d807e01eaa9dc10502710a2635a82890d1d44de29987050ca21c6489b9446aa7310e47d555378aae063217fd2eb05fd54d613480788dbb490436e55338a3614f2a98c3c90946104aa97c03b00f50de619183788317074c0c548a79eca3d5c7ac8f5d114e3d7a9c9d393205554b61668304aa57207c3be552980a643dc11e552784220ba41295525998a31d429b8cd4aa4712bc1e9839caa4337a4209951f801e005444e551799061514668551580ce01a41a24cf1868a0d0c0338cf0aa27121c2bf550598f6151466554e185e20962a1ac59d0b6d50cea1a86c7286550d6a1a871aa9bf047c99dc58b26754aee07592bb00f93a8e2c78ea28ec71d8c98554c7893613128aac58922a90d0e1a18345038204e2a5cc739180d504699486ab0d194ad61159254a51f1614402485b8b7a210c42d94b90bd9462603083daa22f445c2b651418ace3f2a451cd371146225a864c1cb231137de0328df6a04b085412b4fb78c42360a6cbc0ef0602131441587e49737070c28b8b1292f312a49404971893a146c940496987a643bc88085d10739255625183c908210866147828b04321a324a0c10f11d51e3601e878c875f0ebc3a3493b83862e6a498c3c3085e13dc1f349218b961a3a48cd5131019238e93288d5a3c22212426c0eb00f91d2e12f8d9680c7018c3a5896902d2149c426930b1162211401488e3129121364268921261622c43f4870500e201b449d93a9043a4d4417a8f1d1211213606b8071298d1d2e4c780630aa64d9a06cc3f708d5018e01480d900c625243a58029129225a44bc807300da14c4382930b116222e4422886b109a538474f88d512a921362d994110b02255474f897081b3056c06c474ba21a263a06cc84d12d2018c4bc80d90a62263c8a0812d219103664b480d901aa16a4812874a909b25a408c897912aa221442687f124ca24c23a5c07300de3f0c839851b20d1018e37489190e9652144bc94df00c51d2e3a590c8923325e40318941131d1c8e2938e3f1231018e0318fb70e46263a7dbc9691f6e018c4c7502580e601bc833851f1f813ede388870f124200a44a48553130601c403790251f6d018e3a58063127523562c3950521e5018e94787010e3a22ec40983ad01de018c1d482d1038a127c45887fd11aa00a4862528f92f21c0438e88b910d600a43a586e912924ad49478954a56b152471f90c8875712ac0ff83aa8e971d2c4bc92b50e025454374936526cd544e3fe9512aa2b50444aa47cd82ea1f324a0c5311281544608f91f691ab435446a4941805225043749510aa270c741bc48e38a9225e44aa8885023e07a447155118a4e1fe448c550986460d0a95ad2b5131d54161ee846aa56b1c8c3a5d2b529c21b6c374874a9f6f3edc484474b8e9615ea812c07300e2147c28b89831212090c812550187fa3a423a5c74b01aa00943a3837f031550462c38537282153be2c58500a9cb01cc03890170a3e4072a6ec21d1115535639a831d0eb553363f48735063a4d643ad54c59e1e183c7944d97807e46b46cb54bb86460e1c1a154b98d02087413a82c0a8cb0c44361543b80e601b49695343916221148794b4d8e262d3437a8366a6474c8c2ff51bb85da46ec14952c98c5a539a716c49d1c59287e05784948cff1a5c33f46818d2e1a02502ca1f140947963449342a2fb1a5c8f240e781ce45f290cc71106da486220ec0670839227e16f889e8eab019c3aa4d8589363612450c06725910eae30788a107554f9e222804100f5343e0468d0ea65f0a94a1d42a7a65e4992152c73b054a0a9c9f3543b900a1f74406910928760eb2187c30f06120382a16c11f24c950262a2850a9c87390c38d537b85ca4dea9fdc2e722fd4fde2c485b2a7db1a3c3d3863aa7d716dc0ef90cea47b024c04c8494a41f025404c857ea2df1ac4360513b8dd21bac08b51398b9a0fd487b50f5995a31542958c84a01318ac37c4b4d8e2618da10dcb4d227106be0d78f7f043516562e782330bf5086e10d8381035e40249c686570466165416286c1219b1aa43588292a0a7071c8a3503f8c122a2a81bd517183540be809825f1e4940260d78497043606bc1c08595058a40242fb945d0d824fec34483068b2b086c0d790090dfa07ac3c883810aaa30742ca500987021bf41649009062617d420280871fce00c43a38739013a056ca6d5009858e0b242ff830b0b9e172c1494fe7858e0b24185829286a30d4437c421b83d6086a7c9c6ad29ca1afa154c27705512f86a5d852d0a722f8210dc21b0a4e3074200942c843707ac10d4f83a2de1b0a489c76d12261cba7c0c40d19593dfe2008496844f089c92a4f79852e0e9a769c7350e622f6a10dc1af092e100410d4ec38e661cd45e24bc187ea138c2874ba38802) (ReplayFast.packedGroup 6 0x53c296dc2d70ea94a4e37586f50c6148de2a7846e917b162445e4eef8c7a10fc777519f81a6033c8ef85430b4515b626a856ca223162439a93cc9f1b03948e64f4f8dd63e3278ac099012e1a4a139c27306613a761fc8665092e1804747d27d0d850ca601a8033065139be20093229c871a5ca414dffa2fa458c44186cb261936e6325870518b9343e01984e7031715fc0c58578992b2fb42c489e298bb50348be4bff8c96553a580c73f12cf1934aae49638b12161c504495da82628924a7c47f0b3a15e2478c0970132344a470c40725b5237e2e782331ce11c8e190811b065d16c62c4880489eb1bf4ab942ff85fe347a277d29310f90bfe21c8ec483e710e475e41399b5236940768dbc810707cc47088f10a4e046437e86ff05fe4444041816d1b3e3a249ff80f708ca117c27b8e7b2ade31642d78deb092e3a1411c80af027107ce47086fb0dc2237c39189668107020c1de82f511e21bec37f81f318be55bc5f483ad101a203c3f488b3246d07ce04183bd05ea23c437e86fb09ee07cc29b8ca117fe2aa411483ad101a0c2643d82899e2a1b542f741f391c2020c07d816522220bfc29386fb1932253c4ae828903b6258ca8d40839cde020c47881f309ea1bf437d828919422aa411486fd0df6328436f937f282232a2144c4ef09ee444447088f10dfa14dc9d193eb0cbe32520f9c6fd0dbe1bec37f8c5f18b655bca19869728223172041c8e10dfe020c0ed894f1c8614dc63040839cde0594888830905fe1bfc144803d01da01ec3b491b30106115c2d88c6081070c2401e80ed00f61dcc415876923660bfc47080831b52127426485af0b5236ca041c8e10df603fc5cd912302760cd41b881e903e60ecc04181391d3916c637d84f7023a369409d9123066a55ac747428999fe03bc144849705fe33ac888830911c21bf43a284571bfe34342d8919f129e33cc0f3823900c208f414182c48b63338c0218cff11c223c408c86fd0e8a1bfc2d885af1a363d3c09c8e4303e614dcab48a9118b655bc17c8cf326fe2c04030823d18ba0a1c162428985fe33ac888830911c2149c08c80f31bca0b2c14484571a1a12746878cef03524a7c09c894f0b5e36e2144c8e111e2149c37e86df0dfe11ac68484f718b655bc62c8cf30b62016411e8035073a0a249bf8c5c9d434bac1824e6f82ca0c2417f88f10df6347c6db8e6f007a03fc0758ea0a22323848884ea180f61da48d9912302763a8419a956b87660dc2a8dc6db0dc61bec78d83bd25a2546a184c8e10df61bfc1844951a5a218ca3c6c0ff027508160ff8205065909260ff825f04910bfe47086fb0dfe0bfc184c42b18390bfe3c681f302a2053c681803d039201bc47085270dfa1bfc076807b0ede206418483dd09ee14f42d78e85222211ac25a89512ade03846f582ff0471444637d86ff18390c260a8814f1a0600f4076807b0ee620ac47088f122210bfe16583a50e8a0a5418483bf1cae0bbc0758e1700f6098c17f478d8dfe238437d8c1d085605440a78d03007a072447886fd01da01ec3b58773241220ac88884f718be316cab7878d03f650cc079869b1b423512888c6ff0df6307421591111cf64ae624e84c48f1b06540a8814f1a0600f43c6807b00264ae43b549f598f208a454e495f946608a44d548e18a4e07ac46f88f11c8655e427b84ef0a72047c4af93eb13ea2384ab58a16aaf307ac721852711be07d40f188f10dfa1b7c37f8c5b12a255bca19869718ba16dc7c980e1096212e434655778e0e484c9d4557581da01ea9ffc16d1cf211947444d7181da35c267cc06119f210229fed3fd27fe2c628cfd19f154555ce15d8238aae31b54196556f8dfa1bfc548822918b555b637e86ff18d608a454a556b8cbe39ca65dccbb12a9557e34d955ea7d716ec381871b118e22c4195887b0bdd4a0665d807e9e9f06546718f4f250234427a7c0e91e9e2552940c74512b206da891c1c11625444674484571cf1436607693e692bf1bf44af4f0d8df61bfc612811f13fd3b5634b90d89c871bec37f8c5f023e286a638c7071c8528ae515811f18e13b4637e86ff117d3a4e06e90ce826b04d40b649638d7612dc237495f823e2852479d3fb0d7523c631e85270df63a4c4af88f1155223cc08f8537133a258c551495f8df6257c656496383ea4faa4afc63d0a4e1bf429b864d1926258c4af8e739ce61b0a749c6fb0dfe3a4c62f4eb9823e2682756c11f13313a4e37e86ff18b619345484db982da346c1d98fb31d3a39ac0e080eb1b7104e60e69123039a07ec88886ff0df6307421588df01fe038424c84b909623ae42d085571d26070409c879f21be4abc940841712aa3ab476a8e2d0c0a34442328ed09d273a5c1e48f0d12a924c602589308107237c76081cd2222020c58981c11d2651b40fd8d1d1d7151b60e6946c81071bfc37d8c1d0856471486f876f0106038c07b950b1a19020e0e6911111be55ac04181faa2231b84069920f0b45020e0e680e1093212e425880831d263ae61da86be81073ae40488ec90dfe1bec60e80ff00ce1b840e082df23e244442d080e901de34342bf8d4f1cbe020c188925aaad70734891494f8dfe284c08f8c5891bf1bfc4a7811f11bd55a637f8be9023e2792ab3c51b0a2e3b02ab2c71306cd0dee18e827706f5184e3858612aac753847e386bcaac3))) (q (ReplayFast.packedGroup 6 0x111409c93e6817b1b8c3708117062203f437e813b02be0c2c012802b1c8e03b424c8033003a00c437d86ff007e2a9c20480bd05fe01ec09cc77310564bcc2aa40bd89321bf437d86b90cd604e405e87692a7a4bb49f384391c42188475440bd8df61bf43358603093246cc4178249185a02f4257848e817b180c36f86db215e0cd409b80bd0d4930b63018eb51c6a36f43108ec8849346848d9825f1b46092493f91ff066a3a948608e528273180c6dd8da502724f9c31087691b2a468412f927e954f04ec01f849913eb10ac3a6d15700f5057e0af813b00ea1bf47df80fd0622380401f83cd066a050c0b68db108c604dc86f876f2aea04ec019801d0dfa1bfc2158409088a3aba231c335017a02dc0e08d891d360d2471543cd8df6491a0afc13b06260c2c18885270dfa3efc012802b052a057c2d685b722fe12641d58d69007e09821d5c03d04c303b46ba415f8df61bfc60e842b0dfa3efc37186e102be045c0a88deb028235da0afd29f032a06a44468d271a6a05060e8808282771bf47df801d00620c4c185813b010e10ac0a086b90536197c2338dab04aa05940a7815e83a31bf437d81d12ada14b466482291571074637e86fb0dfe14a429889f482bf1bf46f58e791d163a046cf8e7b1c2e0f0c28d860f075608a464e41418626007409d808706221bf47df802500561b7c36d86fb0dfe0c2c35d874d0d5e03840a081d1079a18dc0af845908ba0dc46f58e791d02385c2f38261152e2b042968aa4879b1aec0a086af00621b6c37187cf079a05941b043cd804a00ac78d41d18372180c21580fd079a36dc19a81370f3e4abc0af862d1d8a127420b84130a360f0c76e84631d65057e36d86e30dc255941b181d102be045a3a6c31106160c4c09d86bb004a00ac01886db0dc609543a683cd02860d9c1b18db71a3a057c0b58ee31b163b7428b80828e9b0c2c01882550d761bf47df80330e9a2a9c6ef8609153237e2553c74d061600c412a831102761b6c3718aa7194a30b40a1816b06c530b6188830b006209543a6831302762a9c65286bb004a00ac36d86e3029e0d9c1b18d1d02be338c3048d951c5635ac616808299c736a475e8d812ace020a652c6fb06e239ec3048e16954f1aec0198a988e9b1aec019874d153312dc1ce474d82761bf47df874d153205ac6f54a998dfa3efc3a68df90276009401586fb0dfe39cc7009525029e364428d8aa68e9b0c4c09d802500562a64739874c9533007404386fd08c605ac0aa81612afa39e47428d9f1cf6179c28f8c9c8e9b0c2c0188255062604ec37d86ff029e1d3475e8a991c451d363a686fb0dfe2a9c6168d951b622a661308a99156e14dc5624c2d8d760094015851f0a363b6471590cf1a3a074c0ff82611d3615646ea4aa7994a193455347b98f72181c3048ec88f7338d43028e228e9b1bf437d86ff157a54941308e2a898314b4616413b86220074abf814319d600cc01886fd0db61b8c37f830b0276102426088ff0cbe118468682551a2a0d8c28d815b0106339a260c6ff0dfa04ec00e803308124df418883132afe050c675833501fa009401586bb27f6346c24f81c3026e1e7c41584c5098203a42d78ce31a2a02bc0ae957282774df418883132afe050c6758067066a1bf47df8cf301fa0094015803106160a54684804d0276347c35d85e727f6346c0e181370f2e48243dc8da119c60acc67d808f04021d3411883c304c234349648cf682773424abf814319d6009401580310db61b8c35c8d23094204ec32f825506ce0d8c78d816902b611ac68a8ce7096a020c28b8d1a827755fc0a18ceb066a03f437e86fb0cd6180cac08d0d0786104c41188272412437c6d087d30276028c6718cef0a36346c0d4929f0b6a3452ac0c143004a00ac36d86e30df61bfc310836706c63c6c0b484b51a2a16dc60e537d86220074abf814300661bf436d86e30df61bfc21582ff081219ac684842d0882343468a862126f955fe37d83711a0555f6012802b0dc61b8486781d703a6045aab9c02500561b8c37095732af707240e38116aaf34a0c262557383f655be2a78e729d5b3ab454043cd8df60dc474442ff85fe110c22084451dba347c0b58e8885ff10ac1e691a305fe3b44759844f1a113b4602d8ed085ff0bfc21b844f1a190f3635d842b0dfa1d1437f830b2ade55ac24982c70d120f34204801f052555be759844f08963424757816b1cf155ae37e86ff00c255a624983cd081155866f788a12abb004c208554faa9e3fe480f825f1e61553eaa7826704c23c1aaa7cfd904da3c3aa60cfc72a4e2c2a826d4c12099520e56c822d16f948362c385891335169e2d3930d01c1467e5b48bb5070e2fd2476cbbf16e60e1c600401ba6ce1aec35592a30d86006c392920d22fd167e39a8ba88037154400d90fb0b41006e35d86ab25461b0c9b3801b11da074c07080f50b3e2564249459f91da074c00d86bb0d56167c2d548ed8d76520c24385510d564a8c361873711da301a8a5c4392295006e00d802f11e2467c204551b81f253c602a8086a90715442d0459f8d864d9c2cf90cf01ea121c24948ed8afe16a437486f301921c9c349836f11d9504e00f803508114f3638b93cd035d5036266852d09f94ffe08f9560a227426c8899094a7d7100491e53cd8132024c1fc8490a61b034c0678099012a) (q (ReplayFast.packedGroup 6 0x3d5c12b834d1ec50e8621c84ab111244d420b8af51ed6164c1d08f6e9acb10ac21b8d649b030b6492443d989620f626bdd5271adf0d247b14d658f2a3da26b0c45929e1357604792fa9ab743047ac4d579a6e1f926aacf6d1a7305ac7b14d3781de0b741318d3188724592696c2cf00d222748af81fd04060a543df8f5e9a4700040068d8e99df073425a80731c9a1ac407081cd096a07d42d44aa781023baa245ceb11ead043e0dc848b1eca06f40e08f591eae15d40879146891706e46958d27075e0e7a1d0c49d154e0b4c24e86a10cda122c0dc8d2b1a4e0f0486885751eb206f40dd8f651eae0bbc1d7835707412d5e0a88f6295eb003c16980ef093a01ac8624875a3923d7a00ac01504de1f9677587c382ca3d8a00ac605086e127400a848b882647b42454015886e127400a848b907a527200ac3c31ece005400382d301de1f9418082950c0a10dc24e922b246621d403e82470ca63bac7ae85d900aa122c7ad82971ebe1f0c3368daf154f20bc41c949c8fcb10dc24e87e510565272520d0c31eb127e61c087be93eb115c4ad47d5885a10e479f44ef982e2f641c38b8a88c72e2460a838717a90f3657a8ae1070e2bb21dcd09b17110cfe19f8fdf05a23f8a19fc2cd05ae3faa09cc0ed1482531a05ec0bd067e0ee40ad816902a2339c68a8ceb0106146c28b8d0d1a3601cc09c43b9817a0cfc68143ab8cd61aea19fc311067e0eac0b383cc87570c4437d833f06e2053c6cf81591aee01b4041851b0a2e39ec7428139839a04e219fc165067e059c740433f82b235dc0368083029e1b6c3718d9f06c2146c28b81cb1cf63a1409cc4b502710bfe02a849682bf12dc964862d006a0e720a0c2dd1de102f618886fb02be0dc419a82ff0566024c1dc80bd0db61b8c189830b052a056c0b48151028216b40f181eb067e43241b392d109320eac6d884631d3603fc0768e4b0853023c96d433f9ade358419f92511ac90cfe10083350fa61e5c3ce920122da225c214414182be1bec188815102d2056c1b8833505fe0acc1dc8313052a05046c38d6f1ac20744100833f032a06a46b287d31bba1e741ba916d085335ec1a487d51ad50cfe7d9929f0372072c6b2813d1af61e5c90088968283057c37d831102a205a41b8833505fe0acc1dc8313052a05047258db1040203fc23181370f2e48040578fb3253e072c6ea88971d35057e37f80bd05fe06c415983b906160c4414a8e3d040235dc0af81950352076c6e48101073e39d444b833f1a6d057e17f8093077200fc189830b062210a40a9867103923a0424c815f03f510a637f80bd05fe06c41598e3d01260ee418983111aee367c03a816d0402023c032829501da10a40fd929f037207340e58dc91d0a39d424f82d7245a225a214c0650b5a16d4742849f08523a140e180ff011e46cc4368b1301460b5c16a82d929ca39ec73a8e8b096e3c6a0d8c1b11ae90bfe1dc803f043a02f43a2831306220b1c17f80ed00f61da48d989f51a8a05a40ad8d271aaa020c0e881eb0df60dc419a815109de34b43e98d3093eb03b417f8b5689df025c8c781c7253e063436d86e30df60dc40b4815106ce50d496842ff8df61bf421582ff0cd61ae41dc80ed089a10e44fa84ef0df61bf433592ed13f2188475e81691cf527e670b81691c5513be14a84ee93eb180c6ae8d4f0c4234e412f92ed228a49fa1dcc9f9154e27d407689f9154e1bf48ea830b19de348c6a593e70ee620ac2628499093e12746ab83b922fd348e4fc8aa719de03b437e86ff00c208f41048d391a46357435d84a111fe13146a7883d0c1e47b49158d47a58e2222691c9f9154e1bf4030823d041234e4249802701da4754189830b0d7212cc6ad867102723c6c1338d2d037241946a34cef852a3e325abc29523992a9e4fc82951a6a03948e689f91a6a03940458745058e019437e86fb06260a5421582ff0cd61ae47058439094237e41dc86210926377c43e84af05ba1dd448b81b910d927e615d89f9154e10ac2228ed11be92a9e05689f900e603b415d82b31bc6023c03286fd0dfe0c2c5538e070d7223fc705848f09420b6425790c503723792553c9f900e603b415d8093017a18f467786bb093e4fec70149f981da0aec03a80bd0dfe37e421c8b570d72381c691846d154e27e46b48d7580ae04ca4fcc6fd0dfe3c344fc864d1d592a9e15d8df9061603b424e82b31bc601940ca81a9036236fc6b481011b262a9a691c439093a0aec02d8cef8dfe02bc2628133107a35a4915950a96af0aec6fc8439093a03b41598de31c162d5c2468dfd0cf60f24616cca509892d5e15d82b31bc6382c16c8df908721274076808f01260c2c6fa80410786338c6fe8c2d00e22d5c6ef4c2d985a12c48bf4ce3a98e19ec652c83b125611e2616ce03154e01940e29276954f43246f849f5885655ac24b455980be04ca124c49b22ad04ee3048dde82731bf43a283131c8e245c04991d6817b02f40ad80bd02760c4418986fd1f7e37ac01f8139004a00ac7238499024a05740fd8e8102bf16b4130413981ba02f408381091b921bf47df8deb02760094015803106163c6c6cf86db0dc60d8473a82531c2e097c0ff8558817b02f437186e12af502f60af81530dfa3efc09d815f004a00ac72380ed093200cc00e80bd1ad200f44fa84990dfa1bec37f84091bea) (ReplayFast.packedGroup 6 0x99c12387c510123c32705c42b08b6117c22b8f6d1dd63d9c2d783c5008222548d4883b04be24ac7ad84790416359633d8f5e898b1e542494027806201dc6c784a11a52180c03380271c163d7410886211ebe3dc404782d924de21b441288390d4219ec7b58d650989382e0138d2903fa00b403b82dd1c42023c0488f5f1ed60b8410584af1eb6382c775825f048e46843b492ec9c430b7403384a11a5207f403b91f12466093419e8f631eca0b9446b4027805a009c0e181c11ede3d9425a8f1a90eb0b5c7af43d18382019c6948e2107a21da49159193236604dc00580131b7e3dcc0af8f69093a22246ee860310e90f466948d2b1a4e4f9c7b383d100f610ac21c844f1ed23dc431084249c4307040338d290002001c001803f026e3d6c3cf91c5237e4abc30188891ed218b47b98dbf89420b7c8f84d479eca07040a88f56909b098c4264351864e04441a84d398936130a3d9c439095634e40e281c31eca3d5c6a386030f65351e21c84ab1a8e1ece69481531eda14542d787b29a8f183c7ae83571f8d34e621c8d29095601ac16c808f018621b433790df0ed24abc69c8d470c1e3d748df8fc71eb60cd401f807d1dc63d5c28f955d1275351e04782d9095601ac694866f255e21b43b484391a8d34e60358d290cde4abc43687690872180c6a3427d85b209f2697c08f052e457a450c8a10821227e9f38f6680ef01dc24f8d3880ef34a403b8f5d037207240e381cb113e3d5a694c0ed0fc9104e03d80070825298e2168d2e913f3d947ac90ed05b60cf47f547b3a17a105a21dc5d10d1218ca06ac44f01a910a607587e4882b03aca9a4077839201da14fcd6f1ec904f6310825480ef01dc7ab40d5893e37da03bc1cb1eca07347b781c71eb201dc06d80d504aa094c20a8603066a3dcc3e9879d104a227a06ac1cb1eca071c7ac807701ba036c06a80cf1a5208241088f5b1ebe0dd40f181e703c229b44cb8a630b1206943d987b10e82204414f8a3d26a60b0a03bc7c30372036c7758077236a472412c8f5b1c423d7c19a8dbf1ee6023c16c8f571ca603b40e390ed0ea901de03b81c91ead01de21d8f710c3a3dcc3108f6909563bac09e80771a7104f621d8f7101b6094c1048f5b1ec604f432e8370827b3bac7b18269077a3d8203bcf690a3e3dcc30181b9066a04f43cf92af207e106403b800f00261d5416f82d908523d9221dceeb0372036c6958d27039a09b41378f6f1eb63d8c7b08fed236a0d341a48347066a0d3c7ab8f65038e46ac7ac90ed055e1f4c5858f5f0f2e1e741ba919d067245840c1925f1ed6155c92c8f72882b036c12a861d25923da421d80db04a605147ab84150a3e34e60e68f6e882b036c12981451eae3dc419a82550c0606e409e879f21be4abc3b78d391dd610fc03f8007082910ee06d82550c3a3dc49648f6904a60cd430181b91eda10ec0a28f570a3604f43cf92af093a105a710cf5b04da09a4710503f8a3e105a7f5c08d0ea93f8ea93808f1ebd3f7e19a8252913b2274436800526013c3616e84990d490756018835703a935ee3168a988f4703ec7b041d583aa051a214cd7b1ebd01d619a807500d6127407684290ed248ac8c991a11fbe3f8c7ab87a31eba0d248e48f651e1a3d7a3d1c43f04ce18243d14fe380ea10a43b491931fbe10fc31e840b069a055c7ae846f04ce40fa214c43901da54fc040953d1ec2099c7ad8f5d04124a1c1a684291ead3f7e24e8eeb01da180c21c8889000e1d327d9c51b02d23db2214c0ed05c610dc7268071093a0cd41a4834f068e09547b28603038236f47b384291eb654f43b49193236622240098136885307046958d271b76018411b80fd055e10a47af4f0d83823772771c2e3237e09646df8f5a8ce303ec3384ed989360f1423c4eb58856112421183cb1ecd38867108f6082f7180c1748f5f05c63d841788f7300ce0b2c0bd91b89d670704033833d1d6247c4910923300220932758c00b001a4ab2757c2ef1d5b355c7ae42fb894e0bea754cf5706ae3d92752cea501ee3baa752c62d1ed218747b880e3007e10fc136807d0ee203ec3f18f611d370b3414b83009d1720ac97985a89ca7126c24e8f6b2a463da2465c3b11195230e16682971186555a725c51f1b1d38f60e18f57029e29065208eea9c6b464c6b787bd0f123da4301861d082e10fc7b84e2b9ec6469c7ad4e218d723dc2705c06d01f203826dbc5151b6d377604782d723e1375624e849b093e12847b48f6b1ede3dcc67795229b7f097c7b1834d1eb936ee1e890d29b473d8c1a68f569aab1ae47b94af5859e03bc25c84b31ede3dac048849d00d6226457a91ed23e2070c6aa4a41913201ac7b080ef04d200fc03e87692342368c7ae82cf03fe34dc1228f73066a12e42598f6f1ed646640e181bf14823d5a6d1c8991ec203bc134803f00fa1dcc41587710fc61da48c98da30c0636bc7b984b909663dbc7b589550a3e14547ab8db782a63db26d7cf6104d203bc16991c906020a5c7af4da3893203bc89a8f6b09663dcc1d0c3a10991364e07b8eeb113209a401f807e9b1f051c7ab4d8b896e1aea6c3c3bd1ec52bd64aa8af51aab053c7ab4af58a36355244cc439086a35547754561852e1582417cd571eba0824077882f107222648f68825095601ac21c84c90742180c8e491b51ebe0bbc8dc8f650382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45e5ab8f5701723d7408a8f63067a3d9408b82eb80ee235a08ac0b7022a3da208bc0b71ed212ac5ab8f570376023408880fd066a34a43aa40b9806202e408b842912723d8208bc16f0172045c0188ee30225045e05b8f6916ae0094015803100ee126425584a91ee63dbc178825b01c20c9c08b84e908f502e601880b905de030e6b78252817334a47b280b91ee2186430e80c3016e3da47b981158956044e5ab8f57011a06ec07e81110ea9030e05b8f691ee612ac5ab8f5703760234033811101fa00cc0188077066a0e5c7b0842904a6549c95280df1ebe46741ba81830aae1a3c75b8f6b22c2388205cc0b71ed212745ab80b702de18f405c82f11a5218947ab81bb011a3da4033811101fa00cc00e8025005600c403b8d2b1a4e030c86f833912763dbc25c85ab09d2543c12940b9a2764a4c31886f3022d02de3e18eeb0226180c05c833516ae3d5c0888033004a00ac08a8f5d067a3d947b182eb016e070c0dd8f6f1eb212d41d990c11e363d7c7b0820304c6091c8d087691c150bae5ab8f57017204547ae8f63067a3d943e18eeb1baa044c3018335022201dc17582fb11ae3d8217dc1110852375408986030f863bac1318d5d1ebe2d5c7ab80b9067a3d9419a8d2d05f602341d28d5a85f710a46968305001a4bbc3f042eb85ca0bac7b08f5f0852098c6ae41158f863bac6ea811301720cd45ab8f5700ce00c431087cf2a4e094c7b88f611ebe0bbc214826f1eca070408a91b9070e1f8ca96411380660e745ab8f57022203f424c84b5095e3dbc7b581c3012234a46f78d2916ae3d5c0338499096a3dbc0e18111095e3dac048886d0ed200cc28b84251eda115422e8f6727ce3baa05cc0b9096a3dbc5ab8f570932070c69480fd022212bc7b580910ea902e601990e30856044c86f876f0f863bac05c8f5d05f63d8421493e72a7e3d9c23acfb71ee10bee01882fb05c611d205cc7c31dd6044c86f876f0f3a45b421581110c5a1e947b080b905f51e9621581110c4e099c7b88457113d189e313807c8c5b098c4268627800a0912089c42b16ae3d5c3138f650c5a02dc05f81c305f63dbc7b087c31dd6044c7ae8263022200cc03b839d0c06092c74587c482270bbc089462d96ae3d5c07e81368c4f2d5c7ab80fd038204da20ec62d0d810bee5ab8f5700ce044401982fb05c60b941708f5d1eca3d7c0e0808f083a34a48f845678f823d3217dc025005601dc97141138056009403b80e116ae3d5c0188d2b1a4e070c0dd8f6f1eb215cc089829f04a904560478b571eae044407e8031038204547b082fb1eba0b8c1cb875508eb12847b9862d04a90e5e171833980623f7a17dcb571eae0704047806702220cf41cb8499096a12dc0618f6f1ee64b3492f411596ae3d5c0e0808f00ce044401984751ed604547ae833d05f6107424d91f085f7126425a84b723723dbc19c8f72822b0bec7ac811502262d5c7ab81c100ce00c46958d27053e159c06f8499096a12dc12d91b91ede3dcc19a83398672497a2b3cd271a560bec7ac8113022a0a7c752447585f63d6408a8113006634ac69384af08ea394c7ae4475895e0e5e5ab8f5703820444019833d083a200c1cb441da46629547a642fb96ae3d5c0e0838504ea019c07e803302de1e940c185570ace189c7ae820305f63dac877866d114e11d413182650f523bac7b8845f12b50bee07e8b571eae07043d281830222023c2ab85670c4e3d7419e841d1ede019c019839d0c060bec6778f728acf12d42578f6f0ace3daa313c11116ae3d5c0e0806704ea25a48dc88250066225c7b98ea50c06189c8808f6b0cf61a82786d2211dc70cd412b4969806612643d488978c5a0e723d4c4991ee6129c4b48f6a8f4b2d5c7ab81c1011e019c08891a501860e4c7ae849900660e7431684a11ee50e4e3d48339232e1e949198203067a225c12282f907253a96019839c9ca70a7c1ce4e0b810210ac8714dc59ed6180ca914d7b8f8622648b28eea9a8706fc2b38d4290eb12c47b546a78aae16aa2bdc57b1d6d18be24e8f6886b72094353429f8c4e18bc37c4111859600c4705825310ea3dcc14f8f6906b6382c06080fd00ee34ac6938335064e35ec301861d0d66394c7b8811109d23d5c2d58f6f12761e7c9578437207d35ee70582cb0062095243ace0b059600c412982df1b8a3d9214fce0b10ea0a7c705803305be35ec7b94dc59ade382a43ace0b059600c4129435b9c160b2c01882531c160d6c7b982df053d04fe43a813e86b7382c16580fd00623a9425b84b909663da47b78f6b1b8a096c19a889906b63d5c28f893b10eb43844aa435b8062382c1658dc504b634ac693811106b60d5c7b291bb10e93716752860309663dac25c8f6f096e3da470582cb01fa00c403b82931ebe0b5c7b283a31b8a0cd4447c88f1ead3a9670582cb004a00ac018807701c20a4c7af82d71eca09547528e2a9ca718948044e218b563dba705cf5d059e3d8416d8f6505964322652c1c310732d5c7ab41d580ca16bc24f8d2910da20e444a40d5806a0e74a918a99084a126425a8f6b1ee63dbc0488e0b1eba08447af867b01aa116c22f84571eda3bac7b385af078a329444a40d584223d7c16c82091eb63dbc6948f710f863bac136803f01aa070c0e28f5703aa3d92705c4b51ede12640fe8e0b1ee21f94404c60705ba) (q (ReplayFast.packedGroup 6 0x3d5a0ffc44d0b5e49ca0eacd29004e3dc435c8f7300ea3d743078f690c06035c76b8f6b0f863bac7af81d522a23d9a0eac4a703a9035e03a8f5d004e3dc435c8f7305ba115c7b380d700ee01cc48b8f5f0c06548c2508d290f863bac7b581d5878a19ec23c883324564f9a06bc4b5095e3dbc7b5809108ae3d9c22d8f6d0f863bac65281d480eb180c06b40278f863bac013860300ea0f4206bc7c306ae3baa03ac0271c9a01dc30386091ee63da41738934804f1f0c775802700e23d7413388fd004e035c389807300e218f47a7806f06c63da43e180751dd5035e7b1802703fe035c17541ff8f863bac0388f5d04ce01bc6948f6505b605ea013ce4d0f863bac05b80771a56349c013826704da3d747ad8f6325a24a1c104834f09320d1c6948dbb1ece07fc6de8f6883ff12bc248402786aa3dcc726863d0f863bac03b83b3004e3d7431a81ff122e03847af8d2905ca023c8ff8f65246646843b480810f863bac22484511ece3db481384a123223dba013c3b306aa3dcc726863d00ee4b440138f6925261f0c775843f1c9a02dc6958d271a520f047ad928704121c4c6dd8f67022201049404027893202dc20f84110072436c127802688231f0c775844f1a52455c03f43b38f863bac1d983d186ae3d7210ac21504a90f063e18eeb087e00fc24c80b700ee373403e8f6b0ed212c48c98f6f082e40fc6d18e4a87670d547b987c31dd601dc16e81ff122e3d7c69491ff23421da41e08f6909560eca1e0c7c31dd63ad43e18aa683ff1f0c775880904063d7c8b581ff1eb50ece21f875886ab39343e18eeb00ee0b9c0708d29089e12dc2598f691ed644d4957877306aa0f046e6803f1eb646fc1d98f5c87831f0c775826704da3d748df8f5a86ab39343e18eeb09663dac25b8f69226a4abc3b984b91ede113c69483b31eba18ac03d87c31dd602dc6958d270006010401f8f671eb64a1c1048dbb066a0d5444743b38f863bac133808082231274216896481873da47ae81111eb60ecc0614111859e01ac6948499019a02dc03b8d571ee612cc25c8f6b1ede02441e4889902225484937886d23e218248b6876923da3dc42088e4b0a2a0cd47b686271b323baa088c1c31eae1f0c6db8eeb022225521d9c2f515ea29021cbc2f51ee612e47b7806b1a52126410482111eb63d7c1668e3d1a5d09ae7b08429096e12bc7b98f6b04aa08241088f5b1ebe09ac3ef43938386071475440d581aa04f21b9c4b5073a0dcc7b6844d1a5200d41e083d31ed6126c8e494e71ebe338c7b94373a04e0dcc68c8f672a46116c0208f6b1ee20d5c7b0826f02710dce215844f1ee2188468c43579f8e0c9e7b18335069a0d241a783471eae0f447b242fb816e01dc28d8f5706ae051a174c263085248ac040417b9eae070424541158b9617fa087c3cb13e902e68c787bf13f20b2205bc0b71ed2127405c8d29016e3da43e188991dd6043c088d2af0ee60202087c0b71ed222641938f73022a3dbc05c87c31dd62d5c7ab811100ce05ec1748d2905f6322c4aa810f1ed502e61938f7301723d7408a8f6f004a00ac3e193fb1dd6098c7b0432786e60ba408a8f6f004a0c9c7b0817b16ae3d5c05c8f5d1a52044405b8f690c1e3acc7b2802b0f8645fc1da88991dd612c484690ad04be3dac4148f5b104a0abc6b286a086e702dc7b480b91eba34a40888d7a864f02dc7b480b91d590ba60bd80b91eba02dc7b48b571eae044469482e91ee6183c7598f6505ca3abc7b042e982f602e47ae8b571eae044407e82f305da3d947af81c1067a18320bdc0b71ed22d5c7ab8fb31ec5030e6ab8f728173030c05c82e31ec210a45ab8f5705de3d940e0817a8173030c1748f5f011e04441718f6108522d5c7ab806705de3d940e0866f04fe0bc47b980df022a3dbc05c8f59016e3da4193851b1eda16d44ac90cb1ed6155c434432781860b8c7b0842916ae3d5c1778f6503820ba47af808f022203f40188f0c81871f945ab8f571a52044407e8031064e12ec0e08f650062030a19cc4b906e50c9e05b8f69087204547b780b91eb201dc04880011ed601ec25885750ee6168c41592f2822b34a408a41178c06095208ac0b71ed203f45ab8f57022a070c28f811112d6488208ac1151eba0e5c7b08429066a2d5c7ab81c30062095c0bd8252822b04547b080b71ed20c9c7b9860f06722d5c7ab81c30a3e044403b811701663ac475983351eca235c7b14339816e3da45ab8f5701fa0b841728f5f1eca0cf42b3893a822f34a408b4327822a3d845ab8f57038602dc7b4851f022203f41738d291bde0bee018808f01223d7c17d8f6a822b1f942148b571eae070c05b8f690a3e04440188263022a183c7b98117011e02447af8f6b05da0bee3448292822f2d5c7ab8111038602dc7b4851f01fa37ba08acde92a3e1062089c4a92a3102e608981151ee602e47ae8b571eae06ec04680b71ed2044407e8d29093a3d8ca8c87551ede0cd419e88cb1ec9044e5ab8f5701723d74089833d1eca0cd47b0811700ee0e8a089cf610852044c05b862e822f10a408a8f7301723d745ab8f57037602dc7b4811101fa01dc06f82f305da3d947af833d06ea0e4c08981830952155c710411581723d7405b8f6905f6045c05c8f5d16ae3d5c1728f65067a34a408a41179a5202dc7b480b91eba045c17dcd571ec1) (ReplayFast.packedGroup 6 0x3bac13182531eb901fe00a80e30f8601e4775407580222d5c7ab8f650f863bac13480751eba0cf447440759fc600467b280111eba01fc0618f67016e023c7af821101223dac00a80c723123d6c005833516ae3d5c0e080e30f863bac03a80d51ec1035e2da895881ab04dc8bc9534818701fc0058001066a2d5c7ab81c1002a038c3e18eeb088a470403d407f96ae3d5c0e0801501c6032c3e18eeb00ca21b48f8876923da01d40618f611ece01fc6e382691ee23d6c93491b51ed2180c08840c396ae3d5c0e087c31dd6019400a80e310da1da406680c7018a02dc6958d2700ea3d847b18347069e02fc7ad803f04d2364c6fb8f69089e11d205fc2091b7501d63e183271dd5004619a8b571eae3d940e0801501c603343e18eeb00ca41946c4826704c63d6c7b88f6100ea21b48f887550ed248cc001801127ce01ec1268f670872180c6c18f6880eb00545ab8f5701c61f0c775808f00163d7c09b8dd321be3d9c3b793e6807314c429b8be8804f03ec00ac0391ed201d400a84b5194a3dba00ac0391ed21f0c7758027002a3d74131807501863d5c0e08f6500ee01cc8818f5f059e10a405f87690ee246843f191ff0602158430182951eb6453c1ce40c380723da401380151eba0b3c3e18eeb04c602dc03b8147066a02fc3b491a1048a092c00286032a4629e47b580d71ecd02fe01c8f690f863bac01380151eba098c214807f01023d9c2158ce480eb01d401c8f69004e00547ae82cf0f863bac1318429017e3d9c02084451bee348c0488dc4817f03547af809700ea00e47b48073004e00547ae82cf0f863bac131842900ca01dc1e580bf23e202447b584af01c20bb47b980c30c06348c09cc42b0f29030e01c8f6901223dac25780151eba360c4c286071ee102fe01c8f690186438c06180391ed212bc7b58091084a180c05f40d580ea00e47b48027002a3d7416787c31dd6098c2148065011e35748dc91f10c062094915807f1ece0f2c0618ed724da3dac3518f7281871f0c7758027002a3d7421582e880ff0104222807e817f01d401380151eba0b3c3e18eeb04c610a4032889c80eb127c7b78027002a3d7416784290f863bac1318b5702f63d9401c8f6900e6128424d8f731ed6026468e40398816009c00a8f5d059e1f0c7758263085201dc69b80c3087212747b980391ebe025c17680e100de3d5c05f88d100e902fe0e080d51ec900e600a8f5d0f863bac0138263059e127421484390eb2180c69b8f730816030c10180391eca0bcc05f80d51eae35f404a80991eb23dac1e4903b05d219b43e88833050205e423e40d585e601dc6958d2703763d6404a80e103561d1a05fc0151eba023c24e87c31dd610e401382cf04c610a403ac065235d00e600a8f5d011e12743e18eeb0872009c1678263085201948d781c110710056013801505e248ea00ac071004e0bd43e18eeb00ee00e47b88e4d04de113c070807504d63da400a8f73072e12e4259825b1ede3dac19a83931b46147c09f895500064abc3b9813880eb3dc401382f500ea10747b440758c061f0c775844f004e10a400a8f7309663dac89a92af0ee654fa01cc0270f863bac03a8f69093a02fc301861d1ee60b4c06a803904d23d6c41786a4807310a43e18eeb027200e40038041007e22247b38f5b105217dc10487e30c1608ea06ac49d0f863bac21c84290ed21dcc8c9882b074102fe03a8f69004e0bd43e18eeb00ee46d47ad803f04d204e43b887e31b5e09541cb924280eb188406a40278f863bac7b080271ee2075403a8f5d0c420d5a03acf6103aa01cc03b83b300ea128424d8f731ed60b9c04c80e080eb3d840138f711aaa3d8403a82eb1ebe0b5469487c31dd6019405f808f23e248cc7a683350766075403980b700ee0d547b5809901c20b940ff8f6486ab3d8403a82eb1ebe0b5469487c31dd601941aa80bf87660bac7af82031ec63d840ea807300ea009c7b88077017e351c17283b101c21ae418b80991ee60a547b5867b1b010ece1758f5f05aa1f0c7758f631a523d840ea807500ca126425a84af096e3dbc7b58f7306aa05440e18f5686ab19ec04791f285d71f0c77583551ec6097c7ad8f61077a0baa1aacd291ec20754039807500ee3d8c1d9891706aa126425a84af096e3d6c7b78f6b1ee6024493f82dd22da0f421d9cf631a523d840ea807300ea009c7b880771ebe023c16a91ff246645b41e083b301c2126425a8f6f07a3054492e8f5687673d7c04c890107663daa1e0cf5f011e34a43e18eeb00ca0b9c1728f731eca351c6df43b38c2e186c34a8f730cf6240a1aacf6103aa01cc0138f710f863bac03b89171ba612bc7b38f6b04db010406b41d59ed201d43e18eeb1a5210e424e81d504da3daa0ffc33d1b1d07560ea807701324b447ae8f690f863bac0138f710d723dcc16e81ff04be3d6c6958d270e8e0ae411c85f7092d0bae170929a84db4c0c89a41ff8f863bac6948d3083ab3da46958d2703fe075484641ff852a009c03a84991ee21f0c7758d2b1a4e1ae47b9874705620ae47af8f5b04021ecc6c08f6f0cf621d20eac3b71ec504e621c807e81af111409c4075804e3dc46c386b91ee601d47ae860f1ed2180c06b8ed71ed6129c048807305ba1f0c775806500ee34a40ea82e1122e0c5c25a82af1ede3d6c12f803f03fe3db48d881c302a6))) (q (ReplayFast.packedGroup 6 0x3384a2190e3096a0c642058cad101219da33ec54b0c7a1bd434a8e4916f232fc65b8e431561101e31e854b0a8a32c46678c99170213543868407271a3322203c3190dee1a5c2de87b5108617ac1ee87e50a1d091e2a48795084a552c20385450a92152c03990e301a6200c123429399561e542058cd109aa1c142c7852310aa22e438c8c530c9643fc66c42478f2a438c25a80df01a6510c18c86f709da102c03990ff0a1e05e41ee94e9052619f46708cad0a4e202433b824690131c345c7467d8a4e19f4a1c871d115e213c65584d50a46163c668467d8a4e19f4651937118ba192c619467d8e66149c38284d50cee4c2c45888a50b7a541233bc4d50e66163c29188510fee229484886770cfa4102203c54921c61e5425a8e49084a510c2a58527080e30a461d87052a9630e487f8c370d7618f48f582291509101e2a585490f2a510c21290e301a612d47248073100601cc6488cc30a4e1bd437586f72a96330428783dd1b7232e49c68657080e18cc36094e9250d200e093812f006d1f96283848e8fc310dc8a544838906343a154c69905511f7e04795588347162c0d141a18b1206823eac26323291f1625188f887ff15241ff46278dbe189a0d5c36d03551f0e24e8a628f83466c48947bf8e6e3b1a3dec0e52a5d15a618885688f6700ecaa347a98a2a25e23d2c69728f91e8e38293d08f3b1c0c463478f893236123acc69928fd1cae34b94808db30df446046cd8b5a521a352c32528451a8e2c593988d43192c9ba466f906a2c4a31ac05d225118c60dd953a8c5f517c211462d85da1a2470f455b838a156a315c62b086a1f52315d2dd0882113479e46278dce1bd4376824a8c430bbc12c4619825a06bc309c5491cf9183685c94848a8f151c3748e248c17199c1fc90f70dce4d1a2d1c64f0e1a10342dd82430c2915ce331836a8acf19741b7921e8ac3459c985420b84165512286c70f26664a5489982f11fd914062a48ee689770dfcaaa43ff825e0ffc28644a79fca4fc43e444958a8648649278d210a15122e1f7850888eb1e54247445d8b76184a224c473091d10fe2dd86410c2110ee3248243205102fe1be80be8853047ca77441f92360f749c388b1299a22ba20ec48307e6125220ccbf5023e27c220bd545058510462e581af07af0fe474843d191e61b0a194c32907ad0f06250932c876716244d843b186c20d8c1778214874305d41bc43978e0e48921c9c22906a90dce39a832311490d6602383e72a56027a1aac7fb0e82210c3f8835486af1a6c116887b0fd20d56ab885ec86a7009c3799512869f14c4985434798aa31142988c32867317e434943278b761c2436c4301863a4bd217dc4e1090e3bfc28740158b96009c08a92350416016415a801485d71874a7042e987f21802002c4a700090a7e1eb90e2852300c401a8e6108110a362c592ca85030e1c5f3426f8fba1b342f5426b86fa5552126c1090319092e1eb8424848f152c6694245951e1934625423b8b6621bc2b54211806a0a2c14882ed12a507fe1148117066507b629b8e3283b3175c01341d5a1de10ec58541ab8aa61c44395417b8d5a34920bcc4030a1d04fe35493ac822f47ec2f7411184522aca06ac2c323ca124a038c09900e20bc49ce40c7813212c48bd40c385be3bc2060c6e90dee0d8205fc311077d02ee2c5811f252e140205cc42b035d02de3c7812280ff19345514077a946332a03ac1d90b51009e2438692802b02c406590fb051900461799180801b42cc18b400ba4fa42cc91c4005878a4562001c4811b810006000801501f63d841688f65059a3d7c1698f73059e3d740608b571eae1f0c77580031ed200143b48e3505f6147c7b683391edd001600a80fb1ec2000c7b4800105a23d941678f5d1b2638aa001c00105a23d941668f5f05a63dcc1678f5d1ade1ef2000cdd5001a00147ae80011ade00543e18eeb229a3d6c13487a28003000403f87710fc61da48c98b571eae06ec7ac800d000a3d740138f61016e000c1a9835900163da40088f5b00ea3d7c10880b880eb00540718e9a8023005406580c7018a02dc6958d27041202fc7b381170221002e00a8b571eae070c7b781bb1eb21f0c7758d2b1a4e0dcc2b9829e800700540008b571eae06ec7ac800d000a3d740138f6101c6032c3e18eeb016e01dc0018f5f118638aa001d18f03da4302000c00d000a3d740008b571eae005407187c31dd601948d88003007e1d547ad833500e900065ab8f57002a038c06587c31dd601dc6958d270176000400580790ed246cc09b83af19f90016008801501c6009c7b080c3074a3a84008801501c61f0c775807900fe000400240c3801a00540658077073d01fe00a8b571eae070c7b780e30f863bac9f380811ece22642268f69204e3db2002c0271ec200445ab8f57002a038c06687c31dd6019443691f123624c143b49233000a0204123842b081a180c2138f68802300543e18eeb04c61e8a006c0150f4600443e18eeb001a09a413180c31eb608247ae400d802a038c3e18eeb16ae3d5c7b281c1001a41947ae400d80221f0c775800d007e3d6c03ac209002a032c129400d96ae3d5c7b281c10f863bac032801501c646c40088f6516ae3d5c00a80cb011e00040068f5f00ea3d6c10580c300fe1da48d080d51fda3d7206ac33d0489030e00a80cb0f86) (q (ReplayFast.packedGroup 6 0x1a5c2de871d11620dcc26593bf294e2bfc2c0826b187936fe3268a8e9b7736e45ac8c4b183a3c8c1148a8e90b71a5c42d4db983e20d1a6dbc2750ad10d1e5ac8ba917ce07ac1a393689b5f549ca014b41823e4c2235ac6b30d6a0382140cda31682368c1408b909b472ea41c38b588bbf177c6e04315862a1afa2b0c5310ac136861c18746883f16ec381841e9b33191c623485d90ba15ba5a8c3dd0232512a4e1c9c30b122d426c9c0cb218d363e18e87589b133eec7d882691df5361e9d4821d1b0136161ee93591ca936069a992a09afb0e0490e48f98de61bdc47c4d7b8e0a4892290d1fb11e5006600c852093d300644f44b8180322e02589c019162508f600c823c8c6b006431a48038032200a6b7c0192add0f4600c83d08673006419c40c78032031a148c019052107be00c81ee82f700640bd4011803200426b3c0192a1d359600c8e508b4f00642d34d5d80323a4a6adc0191ce50c3e00c830e9aaf00649fd41e78032079a1edc01907b5355600c94e89aa3006473049178032245a6a3c01922fd34de00c8f1a9a6300647234d2f8032379268ec0191a3934b600c910681c300640704037803200da31dc019213115862c785608bbf1e5431d45db8b16161c4fb43239b3a15f2037c705099a0c8c2ef806f0bb6178c90845df8e0a13347198719116221141b985df21e534ae1d3827505ea48c2694c3870751349e1bf8c069a4b08a42dd831b279e4cc2691d20523f63f92690c381015e287c0db84732881343eaa5866a99fb17449f647db8fb6498a677c3730bbe23d23edc7db1105338e326863f151533562968c32997f1be42fcc0190bf132de39990b093eb00640498d75006e42644c7c3f10a11260e28f89f492ff006405792a106160c4c0db8b8128ba120423f8fe70062414a4bcc24f29610b7616e897892930f0c1f34909843a3c8a2eec11f260d018e12e8cf6803300640314073899a4842036c58d284900660fb801880530e1c7bc90948033006465b93668033242400c802906da17744c7936700e601b423583dd12922154458887b11e625fa2eec5dd13052526a1d93668bbb4d9c039806d0cbe48dc0314029805217744a44c498a62158244bc31b112d1d8e2dd81fe8bbb0064039806d06e2154c7ed40d98a5a1d8c2c58c4880df17748e5401980c601bc9b3854f03d600649b3807300da036265bc54f00c5313e6278ff499631c3c3944c4f8c1e3fea624c52d21e52b161348f12951b2a345628cd50c9e313a562c6490c863122546ca8d1582190456247e19e8a1f847a54ca5a19a19aa64cc40126491b3e367832f0da21b5c75344538b76193c22945fd8cce1c9437385fc992b03dc0b394f10a2108262e782090bf51d961c395090eca2152645c31d0fd24954452821d0b7217ea61cd17d1d9619fa61bc051010d30a68d18490971f19ec8244b81812a4a423edc7db055124e68998408885342142169088848f10a408f824680a7014c43448a19272131a007d561001e22825bcc70526e12a9e24d84c312734a0c0504521a132143a089c08d0225014e2908aa70412014c10489388a4319942904b5789aa2faa589c7390df208f627484e7006d014e029823d0b9254a249cc93929ce1b0257ac52d0a6e2a8a558c0431acd132625084c8954f082402983f904792a16029823c8a43014c2904a63839a16da416cf490ab217fa229c843105a21642f7845304be185252fc0590479295639a8bdc9483175c143868e93f3162c08f931293eb1f0c6e78da093d3025c84948b5811a22d24ccc5170c6125e607291648d171a2c4ef48f38b7608a447949698b1e30ca4b2c5390a6e2be24a9c4b90d7d24ee04782cd23e124d652b8a5f0a6e294a48dc7c51aa2255248cc6c3092603d4489c493123a123a481c229240a190ca144901a71a195c47fc2b90d8523f610e925491f30a7c31d48f38c8617ba46bd55b0de639c2468c16f105d231629784d50b1e2312465c3811471231e2a49070918747848f448c182ea2272453c1d32309227e8fb911d0d2922761c391250d29226615b82bf0bfe123434948978e0e4c22447c9f70b0a30d243ac0e7238e47e206ac0d50d7d21a607b827a90ab1c0c323871a90a328b429b8a0e9073503c519483593f6191c4cc482f92320ea2414c093058504ce9bd839e804b1f941994019803200940368132904b05d4a38926486f3445c1bc4809937e047c59747e593be047c5da46f593a6047c5b446eb80c217dc47f4133826605b2345c68b13e11a561c383788d170e1c4e943b18dea0ec233bc31d0a4708a43d24407992a162c2c389e88663276c08f8bb085b71a2c37c42d785b60b5c8054293859a1eea123d1e10661084e63d934d1465083618c85270a8a15243ca90e3096a392412383250dea510c10b86950dd6109410994450c7a101c1068293193651548fa84ed1966545c26a8719116222942de90ff2a090a4e37a86eb084a5114293938d0c7a1e5487184b51c92102c14987050a461c6445888af19822f143828c3d197216f433e8db885271e5487184b51c9247d49b887e50cee0a4a3f2c719115e22c45db8c89191a16f462e867d87ba533233bc58119461a5c71945238e0a13542c78719292a148a203c5490f2a510c21290e3096a091c10b83250dea1bac10994451c92083434a91f5080e149c2a5938d0cfa) (ReplayFast.packedGroup 6 0x42ca03bc3ff03d601da4d2cc110b0e2fd203bc9a500ee161c71e49a5934a07ac1ff49f9970614dc5b449a5848a488c9d6869d134a1c1c7698e3300ee38f429b871d22ba22c458a8c8e934b3b4c04289a513f229448ec8b888ab73a9c5af8589138912b6256855a94a3294456d869715bd294634c869b170d27ee04284630c9a38ac4fd838714c1293e34c8cd893f327e44d2827716a927ee53a864d17a927e60428a4f0c9a2cda4d0c5491dc9176e3988a3687ff0914911824507fe176c4fc864d136e162c2c48b0713422c624fcc9930b16162451f8a43134315046ea45db848a268432689f90bb6149c84d8963962a22c22edc63d120237544b185db18d527e604289cd0b1616242c289fb16fa36e45bb49a1848a27e44d089a30b1616242c28a97156a36e455749a1848a268429393be934318f46ea89011342483454a49f9848a021431e89950b1616244fd8a570a8224021ffc24513f229445aa870707fe19344db8abf0a4e480c9cb8119118e2c1a55fc2450c7a37544808b1927322c1a1ffc3ff14892946122863d0d321a6c4d28a31157e088c79185271baa2404663939918ed27e64fc8b550e0e091431e8a511c22149c6ea890100fd2d560428adb0c9a28ea4fcc2450c7a29443ee910916aa149c48089f9287e3aac18d911b1346047c54b49f9934a27e44fd490187ee5294773890096ab0214708870716aa2982610cc21156927e6398808518461934aa089f91399308ea4b8a5896ab0214aa08e3a94a31cc49a48c1e93f70214a4d8b60934b02145c3864d14b920d65aa869915a5091641a8e53048920d67588cd527e6308c62089a513f6191c5288cd5106927ee4d28c2319aa27ec62094de9847269466a8c229d6b162c08f91e2934b2694758c717035e09124d2ccd527e6335404286510c8a14e452d87070e3a22c43f49511134920d697e883498474fcc1a388352732460c61144bd8a76426c45d88130e0e0ea41c6838f26a212fc25e915e9d533bbc21b84431e79335631e8245264209149c6821d19aa3ac461386511d51335675a853919a93ad6122938d043a021475a86512a193ad60428eb39e462982758c0851d5f3c8c5b449a18b16161c4d04c8f991e2932756c58b27793aa62998a909d4f162c9e94ea5847a06242bf4ea18a6614e462d4a51810a294274dc39b08c6415a749c27722252c563f4943e9607100430046cd8d9a2c0c2c18b149d170fcc87b4e7d8152124a720c3f9092d38d620090f695eb05742db4901a1de11a218bc7311595083e57a8e34810b021431e82bb010a18f448086bb25461b0c10783172446499c6ebc5cb07ad083e31e8085041e24026ccc8032811246625c8e409203021431e891905771bf435d86c30576240425992b71c6e0ae474a49018622124c8a18d3285771b0c18886bb0dfa501c9c686af12020fcc3a382bb055524660428717035e36649c6914f280e4e3403085c90e261bf4726863d288a355412786bb0d86246458986a90d5e49f46eb42518e261ac412886329ce731cc2988c60807300e45fc852d17d918a6058927d0c51083e1eb86e70dda1bcc1fc8d6305d2488c37e94650d764adc10784b725a530fe54c86ba984730fc4fd9399184539862008ee92ab5354630083f31aa1394e726863d1ca344e42008c9921ee374e2e788029b3353f4a834d2d819a03740fd42bba2ee04cc3618493057645ca671c6bb27b62462620c5271ba92d362a78dd4810b0214544ca89169930be0608214969b2b0c3238cd6951318fc3268ac68d431a8467186a11b322a2210cc2190d211f0675c8a94810b02140f08e4d010a18f436192891a5918966178c408837138477f43ff8d2e29221cfc6ff0e72138437c4085810a072c1cf43efa5c21f021cfc245010a4eb4358839e810b09146e985491c9a18f49c886af010a05141ff938508d22d341f79551049e18946b34085848a374c9c886af0d621524726863d01c202141fb847087ff106c0af95650dee0ffc6aa4e4b87ee11a2723d3e91971359e37f863b1acd3886a6f8a329ba7374c31e86c305ea38849a88e2a9c7f1aa435d4c599426537c62c4dd38c7a01fc9448dd29c7b2a7c3268c7a80ff01fc71a864d269d38d65488531152901fe9d1852d0a6e01fa6e9ce4d0c7a07d435d81e31ba538cea4f8b249c5729fc3268c149c431c14651864d1555382e12783f18806142c28483f11005100e271863b1006100c2884de98b52074c2bf4a5f8582297c1624245848a19446f44df7817a45ca6f4c64b15853796aa6850a9bab393431e8d5a9ba71ac407045618b0215826e7c1f5002120962c288249b8b162c98a4dbf8b16160c5104db98a823b9a610c5311549307e3988cd88bb7258c2c58a26868f176c1a389f2913b01bc62a45718e6e15c21a3c5db0b12307a037cb590e0e01bc1a3859f1896280444e81f7188a162461086ff0d2e1a6c62994bf15fd22765008707184e07dc60e871d113a22c2677c4cf19dd22763f4951080df0d1c140806f16b22ea45f38a011b72149c44e4c219b7e489244ec3a9113a20340ba87e9187a502c74f44c189823082037c06f1b773354613406f868e01ba6dcd2f117cd01be5ac859f1752312c6138a010b1601bc6194347868e0dfc6dc8dbb1b8a149c71f8dcd8dde44f26e2c37f0dfe3a542cf8ba918962d646228c530e0e)))) (q (q (ReplayFast.packedGroup 6 0x1cc44ea872324f20ba41d493f71c1a0bdc17e825d043e0e3c2c88345231a14742e2875a93ab1c1c38d88af0fe622c43f489a30ec20e1c4ec493780ee36123dbc7070f171c6c45d881311621fa46c34563870e31c225ec01706770ceca0c8c92867714cc62542e99c1a12f20f6c58313cd046e9f588df0806556a036cc9506e500e60f68077007201b4383871b11621fa438b83710ac60ba43c587070e36158c17488af109e22dc42c88b10e62133429687b70236162c19d89d50cae322a3dbc54f0cca41d2174c8b710b222c43f4870717d24ea410e938d02620ba22b1c7070e3622c42a287e90ac64ea22d8c48f0b6e12c41ca44e5aa4611aa203cbf716ad01b603681ed00ee1c1c38d88b10fd213942038be1191d13964f5951117dd101e21587070e3622c496a870722c61c6c458887b24c601344488e150b7a1a5c45787f30e620c6c11083972a2a229463684f10206135c87e43738a8a142c0b684e503c6051a036c03903da01dc1b987070e3622c43fb85450e62225c08c922f0a16144426583dd22c62fec5f28c0319aa14cc8ae8e550ce601b42db43738e0e01dc38d88b10fd2502c46342e997be2fc475c8a7684631cc42d84039807207b403b8be306e60ba4203811b8bb21c1c38c88af109e22dc42c88b10fd21cc48fb93a9100a08740248699271a0ceca88811b17be2fa449b8bf10b82103411893ce867727844f289e3067627b2174c37300ee1c1c5f1871905d222c2118c61509ae090c8d682050f6e08c21b9c0770e0e2f8c38c88b106e601dc5f18c86807307b474e80388f1754444f2403983da1c1c03b878b00721c644588373880e0dcc39893808f1701dc2a487f91202132c32f831b266a305a1b9cc0b17de1a8c4f541ed83d60dcc0f68717035d157e682878a86e707b477d8039121204c20f6cefb03da01dc38380390e3222c45f68bf9181613342de8373172d07b677d80391e1a01dc383871911621fa4398855f17de07b49d48af1043a25fa2afc7070e3222c444887e90e621a5c74581ed0abd3c3608c92d69df73beca3d8be29df73bec09689091cdd3bee03b8c879b0a3052509cb0114a51d4e74f8ee502320f746ff4563843a235a26fca130b0a321a00bc7070e3622c43f491f72aee012445787f30636545444887310d2e16f470a91630442158caa18397114a1c8c2c283c70ea6005c26f881f0a660f9a2b1c0490e3622c444887310b7a38548b18221114a040c1e3856316d53bc638d88b111221a5c2de91631cea42a2777c2330bfd2ba69d480771dde1d84a1f8ae89ddf29240148a7098ef31dc54d8eeb84524ea2771ca592abe28ea758c73124c22d347718a571d622652774d355035d3b8e2de869704524c5a3b0c70727521d8412e8c429d73170475c4ecb843a39ba75cc243081a1852174c7e927522a348fb41318cca0ba2094c13102523592245c26309153ac62c49260991f1c1c38c88b110f6498c34b88af0e620c6c114915d09e229da528c07714a220145a6955f191d3aae2c3948295df1a5c84d88af0e621c1c18d84f11c211d5e9d5855c8abf2fbc9d58aee8abb013470a85bd0e621c1c18d91f704423954a8a83c702061d5c3a9919709be15742af867f1c0a1a5416c89869d171a5c7454ea796c2557c56a433b899a1c1c19d4e8ba3d616f462e8e75843a0f742df433b8b824cd4206861506763d1a34fc4cd266916c634c85b0881f170434f840f0c212ac65b7955f15ad2a3610e81191cdd0f5621283d50a1101be38b806e92ff0e044bf46a18d422a324bcc0e91561132607784c88ecb1c0c3b24291805a0a422e9c5d312f12b3e0668ace9ce717347454e5389c65282727c58726b538f62c38e4e8477160411d41ed8b0e07b21e0c2d30781143632c850c8523007c1484afd8e6a435a4b2c96515f9357634d9488959f034c6ae4a1f90f6557c2de917d15ae2b3c1ee8705299916fe6be94b5143d0f7e1ef85bf0bd52ba61c38ae88eb30c6c3ac4d858e3e22c43f4887b0e6216f46c2917c960b418c216906a92cb53d44b2853b160923e637488f89c6739346ad44f18b7a458c278875a9b7738cc6dd4e3b9466161465c4e338a6614e46304e2b93be16145e24db999a2161c6414d2198f6161c665495d92ba16042c28a2c98af280c2c28c56944316042c48a2096bb2d742c5858313912d765ae8585138933564f585851805331e5b0858716f9323e4d6858915b1318e6318587295131b65f4954313c931ae4ed858b17612d5e5ab8be898831f7491288770d8e1c1438385eb16dd308e1ee8d20970f2d9456a837b165d171e2c38ab487d3171c2e283e896ef046474c4b19a23e2c625aac9c50a5a271a514cb550b0e162c5144b5598da16245054b4d96fa16244e649fba7622d82122c7050e0e2dba03bc077048a18f42a4890089170b3c95d407f8a92142c2a4848b100501de122807f00ee4d54042863d28ca0e6c4fd871706e239dc73a90b6962b49549d48b3695bf14dc9fa48399ce614dc9f1407f80ee18f415d8245169a01fc41c94df1c792a8647a8aa089234e8c9a7407780ee1244122863d05d22afe967946107ad01de03b8a8894f718fc3268a7a892301dc122863d0d864adc35d8a8909661242314c0590c51124617483f924fa12421ffcb350a622cc203bc3ff00ee51ec1224077848a488c03b4aaf8dfa) (q (ReplayFast.packedGroup 6 0x1716200812d1cde3a6410e85c50b02186692a8b348b8b4954599438d844a0be43ed437b881e1cfc00b8077071a0dec2e28cc71d4e3aaca19437b871a103c39f80170e6201dc38f88b1115e29443ac837b198e3a9c2de8eab262d0dee0ca837b0c311d6639f85570b025074a4190a686f713b43fe87e9143e2b6c59b937706f64ad413b81011a02157e091838b0abd186650f8b46871b103c39f801700ee1c5c1c685c5198e259c49a45c58a4e14742ae8b4d139616143a98b748abb14ec2c085890a3a272428089c28a3b51ec5a7438d8e7e3ac428e871f1176204c45887e90e7e15746c0838d043a2c522aec7051b022dbc10e94328a3b1c7c458889110f61cfc5a28b470b1216f498b917d1cea2702207c40f0b8a005c03b87170a3a2d7c5b68dc50982272a28ec4d70a3a2d6c35189c68a3b135c4fc871f115e22c4422870516d2371472e84cd21e60f74a0389cf0b825354404440f802e17142078527169e1994730440f802e17149f584010e6201dc9308699081e157456c440f80ee005c38f88b910d622bc42788b710b222c43f487310b8a498434c84010e2e1d6456b8ad1121e1864a0393590e0a14744d68add24f220d439193f70b82103c9e8840d05a6164c29284bf0ea91d6603b93eb0802157646f855d0232049c0978d6529ba39c22aec55d2645171600b873100ee1d642e28b7d0d2e515491245c58a62171434b8b6e8eb3005c398807724c21a5c5c4474f87ba3102369d5411dc5171639887dd11662de438d42938e361c1455840178526005c2e28017063601dc383871b11621fa41498af3288e29f2340c9a7023e2a6a33dd43f134d171638380770e3622c43f487fd115e1fcc45d881315d1136638d88b1116621ec13742e9908a33ba149c4d9052a005c383807706360ba42ec85c50cf64c2419887070e3622ec40988af0fe622c43fe87e92aee0c6c9848049070e42541d38761052519ee00b84d905d2171418d870700ee1a044f745c586361c1c03b811b0a4e4c245468f2285d3005c18d84d90e0e01dc33d871b261222c43f482e90da6047c63b42e98e0e01dc38d88b10ffa21ec18d9309023222ccabb8717118e1b4c1748545245e502428884cb07ba3b4c452889d0e9e17142f08c9f17a61d5e29993688e9f16140cc869517850ba618d870700ee1c6c45787f32a2a22c43f487ad052a1c5c44e8c9726d22f4c5e58eeb05d11b4e03b87070e3622c43f48a311dd6269a33dc67b18251a065a08bf28cf71c1c03b871b11621fa47758a7c8b8b01dc620826f196913fe36984fe89b31c1c03b878b09b1157611a801889b3005c5fe81eb002e1c1c03b8c0d0a621c6405784d917e6133471e44d98a6204b4484897e87d747a447a8119184507b62c581ec871b1c6c458889110f616f48b18e7524c5040e63d852d194501b670a867f1c0a0b64a334039995e161451340178072005c03b9577043a149c46b81311b7500e601c810300da0e321e3cb0d287e2a7a1c6c70700ee1c6c45887e923ee4da43f2410383d6040a1a3cf2b1e6619ec78c410380da005c383803900ee1c6c45787f311621fa43d687310e2e13641f5851d0aaa0c6cabb91f72a2a0874024938d06e20f1c08183dd22a2419c1a387310e0e384434c838c8a3b0f5c09885cf236e39021f5c4d900da005c01c80770e620a54383871b115e1fcc45887e90f5a1c5c18d957723ee545410e8049271a04c42aa837102060f748a89067078e0e341a3c34714521034121920d18b10f1e80d8d9304b10e36383871b116221141c694df21e6285c121899c871b1c1c38d88af0fe60c6ca8a9577117221ac45887ad185608149fb92790952097416782e91b2d08165018a0b081a27ca081ce8323ee1bf42ec85ff071a418437985b90dce39548128103078e406c1f582051856205c3a48e0d11b9136600b84d78e2e13060d784bd87ae04c42e792cf1dd208da1c6c5ff20c216e42798e5486e7468c6d582c8843f100424b85110236492a036c077002e1c1c38d88b10fd247dc08c8ecb2aed005e03b806d043e1c1c38d88b10fd2005c24881eb18f654449c442219d42130210fc06d00720dcc03b84bd0e0e1c6c45887e923ee55dc02488af0fe60c6ca8a88bb102622443fe87310d2e16f462e8e15043e1d641108aef1c22395439185850aba135c69492450e9e0e343e88833130e1a04a4c8e04897b388463d4373807212f438380770e3622ec40988b10fd2361c1b944bd832a00e403b821f8e0e47ac62e804d0e3622c44488e150b7a1a5c45787f30ffa1fa4398831b23ee08847088e5515de54543ab84d709b22b92036c707007201dc38d88b10fd21c5c1b8821f097a1474a0588c700d9147638380770e3622ec409801716321f2461044bd843e00e403b8d8506e71c1c38d88af0fe622c43f4957706e63a4c1c3876114890dceaa9943f14dd087e38b83710e0e00e403b871b1176204c45887e9043e149c25e940b06e614440368465279112f603b821f0a4e12f4463838f8a0252941fb90ef296d087e38b837100ee087c2a28d851d35087e01c80770f6e24dc38380770e3622bc3f988b10fd247dc08c88c7043e2a943b083871771087e38380770e3622bc3f988b10fd2312c10f8ab50ec20e1c5e3421f8e0e1c6c45887e923ee55dc02488af0fe60c6ca8a82951176204c45c886b0f5a) (ReplayFast.packedGroup 6 0x27e4a88885085d31b2417449298ffa1fa4a6c8929043a36da174c9df141e274c1748a2496ef121c76786e10dbe15e42bf900f03a639f40bd41e5a3a607947184b7596da4f54abb4b6daabe2b8259ac37d06222cd2278c3f709e12d7e05683fb24692d6e243849301e6244a0fcc3e3156907960f281f889e315042784b51a4c213645a88b4c96af499492a81190bc25354265940896ab047c19985e924f5136626c86c70d8a476a09ac31b23ee0d1408c8134969b4b6436286d126111176321845c819f0074067498f8dfe3a52271c4e3131d079ea2c81e690bb161442e49f580ae27d244cc5cb1131231639988c4895b0b7c25642a58e7e0a92067c0cf1d492d1e0ac8c94801713d40054b4584ee46f25a1c5390d9119f68b188b10cfa22ba5a0cd151cce09a47004b359c621a7442d4b05a3f640aa278cee509e11e2e3c5816b1609157e1c0855e954f03a45534b338dfa1be46e9850a8c4b325c3124b31899a535253ec4d529a924a65da8c6926c2283a287c92914fa3c22094c6f30252143a1d8c6f30dda0ec2597d451165e31124a9c9530b512cbe2998c9a8d93047c364928d0e312c6608f92d895e7047ca47951095e303e4a7880870a8a04bc2884aef9fee3cb4134904a83f307e40bd4ae98e6a29d2572c59f1a2e10e475f48a181d2228256ec8ed0502103427747bb85aa1eea569c1e303ea05ea4d8c9b12a222b4a56cc4610aa92b5e063849295a313344ce4ac5a3923c7255ac53911e92ac631e8e3700ed2aa68178ff08cdf070c3374a938e6e32fa521ca430b0e28fa237c15908dd29f64948f1104ba3c7a53bc65f0d8129be13a84731a25295e18586be94a34d2c63c455d9d1a1572518d33d18dd103e20785850b162a4a514c20f15722aa42948a9c8877103421d4a218c7a358c03b4039944200e2513cf8118a9175620685d4943f317c63e840d1849044e1668112942f53ec05849fb93f63c52509ccab0a5a320a4f5cead2729147628e858b13d527ee379920e89cb139424746958d2a27ec84a4a0b8b0e2f1a501cb970b0e2e4a4fec3dd05f527ee13a816f06a527bea9c8ef893db0fdc24b49eb8b0628924f3ced713fa1a3212dc0df04b527568b886ba8c23160c2c58a108bab16ec30890ab0bd908462ea821113a927265e78c11070e2e0a221c9c9199910a6214844b088210d484144298852110c21b908087c33cec21c907c83db07b41f044239e6e10e483d4219884649b476b80df04312796a7b868c93c74a2c65c49e183863f4a4eac4850d2508ee26a823a939332f42c78ca6938f334c661858f19592706aa88496868f0d1c91448db9382112c46d49c39dae49b473449c191b611042268f42935b00cc204499f9e4210e482848db91b6110c2228f50930f1aa4aa58daf1615260e3548cfc9213173c2ff474f8e9e24222efc6a90bbd2486a9382eb124124164828f0e926f3b848df83be8c0b1814303860920d9181680b8605204124d60108424921f2c2c490866a9213419c21c8f2c920b10e480b48dd8d1e1a4404c85f891b742142278f3e90b3216495f8f0b04c63fba42cd011158a3f7241acf0b08724002419c05f081101e6167807890131e5497043479012098c1a34809a05a2e3c82747e1888e10f482f407981d6098c18292eb00f10cf63e490591f860cf480e47d18c3e0a7a341c6831f8241cc7c4906713064182157c2af28ad1f2661e896918891ede01e803b00011e2e75487e08ec31ddc216877e8da753ac369467f8cfe4b123a7c44d086a3ca2369cf31087241aa33fcf5525bd186606f92168b8b0f8ca3b931a8abf1ce48f7455d9cde4fac2008bc1092e016400c88df0162033475b90fe8a3b283c2c28c6889e314447fe94b714c64522207c99f0b06266a1f0c9e30b0a2faa1bdc87b112245f4a39867e86ef36fc6328585141109e6a5685b68457120c6aa421f830e00da10dc2791209005e10d80171719086e207821b002e0a4c5bc8077002e1cc410d840f097a1a6410f89ad15aa371456b421f802e086c20780770e3622c442287e9115e08ac38b837105762da410f89c7285a2cc210fc6650dfa14b4266940d21e620241ee84972346027467485ff0b72535210dc21b0a8a087c115429396d2162c4e9422b86ee005c03b822b052622c443d86d324c508ae115873f0e62005c03b851d0aba0f84382837b16b6537c4e343e18a3a08ac00b80770aba0a542de873f0e621c6c8b190a9116222bc1ee804d0fd22244509858b09f20f8427888db24ca0c84224c44900d915765bc8ef08a3b2de403b821b0a8a458c1ee85091dca138c81c85b6845701dc00b822b0e62103c25e8697139a2d844fd9396897b48941bd9260881f07ac10d437b8e0a1b2c5aa93ff16b508ae03b821b0a8a1cc4115869706ef005c5c4422ba5b204643a7851084370dec20780170e2e08ac1bb855b097a086a1bbc527080214742ae8ee5139616145ba422b86f6103c00b80770e3e22c43f485c504560ddc2c3861886ef4954597422b881e005c1bd85c50ab601dc3b08c630aae065438f88b10ffa1fa4115858715b2088c52b422b95aa2d0c5978b8704560c74932827706ee04042af47618ab61c5c77445c580ee005c38f88b10fd210042e28759043a1d844e5888b0b0a046474c8b748ec316242c089c916ee222a3acd3eb1cde39c4093812f1ac9))) (q (ReplayFast.packedGroup 6 0x25740b5889d0cea19745ac802112ba00d412b875d0e6e27fc6238a8b1c8631324ffc243151d27065968a6504862e924aed1a3010e03348a989c082d71ce40b58c3b035e27fc4ae8bc682d71b9433187250cea05ac393406f8e6e008438b806f00ee06bc5e38ba90e2e01bc0d78be902ea28025f4c73918792f1e92086ed0e6e1b746ed8bc7010e195c9334be58e1e513a5f1c741212e48925f0c5c90cb21c3ca228fed01be0bc4871933296ab4c64813850c8b3721143f495430b162d52154c2f904460aa42cd948c8a2b145428f8fc8906b20d422684351e112f7e07b8da6979749545d447b78f6e01ea5e3c665178e17fc6d586be978f1e4435f4bc390562db25e0d3d7160d2e9e26e8016868349641a049e393c6328a16ed0131e4a41547c282dd20b92e7632b89868a4314849024b978f2a45442474b958d72553a1bdc6c30d7e18f41bd4b93845a0c746e846158c8616ec30a4b8f96ea52ac4bb4b878c3645c25bbcdbb21e92dd624d889496db10b495c44a9a366464c28f84a92aba028a5b1c4351e692d7e22784371e6926fe56189bf153d26b600e89ac84cf408c79c826720fd2d767c193a696b73c0421c8fd096af3e1c21c8eec96a310948334b4b8fe20c9a5a4d21306652cce34486b69633197c31b4adf9cb249ac16243b18dce0ec255bc3fd025243da11ac595006e08d46a848e18b9e3bba31dc6f311c218ea556cbab1ac92a8e2439414952b1cdc85946138cca540430991391ba5189e33381aa87eb13847728de507ea355459944eb8c4e454487b425589d60952541ca83146513ae275821495270fcc2028d549507047c63d4a7b87b6124a11dc58f047529b626a8cb694a705ec35d486f90de3a8a521cc810b0e333a518ca31152a160c5564a318b024af2513c38129712846479934526352816114937e937f2aac56389bf159514d629485351505169e39e873f18322a545518ab70b4e29b24fec22d0452290a2d3c31d0b4d27e638886fb185e0d724f8c59d08fe0c8a4f0ccd30b0e3212240c0cd0902244a055c3fb015648d22eac22d0ba926fe32089948bab19042ea4995899a14ac87245a7899a169a48cc9190d7d263e942850892bb05d45d340279cca403c013951328da074c4f446ad944e337a2d3c7092141061680795131cca1aac356818528da169a3edcbb50fb6320a494c5890b0214c450848c198322aea414cb1f0b0e2c323d1d1a305ff0bfc0434691a346125a345c0db01ba1ada340d20f129e038231fc0971051158626e863f03ca005c39b85d90d0202bc1c092a10ac24aca340c0bd216d192e31e89870d4118fe5ba84dd0bb2005c31e8e3f151115860559310850b0a14918455b95be28c226ec1e903c913669b69146897b18ec5494403880627847d64403837606fc7e1420f92ce083a1ffc487030a15f21d0c03526550ba691f84e480ff1524201807e83cb0ba432585d900de079400b813f03ca0ba400b83ff074218fc53d84bd17b2230465e44bd83122d6a1d0c3a105d10ffe17483a103ca005c31f863d146a1aa458586c104ea0bd44f8925713bd0e860f2863f0c96176403789d30c7a005c1d084bd17161aa43608b7905ea0ffc5c19111075a179485f43ff87fe4d4225ecdd5027e13c429394df16c50e8600b813f16910ba60f284bd0ab60ba400b8ec312ba136434084dd0d1615843839577063631c438d85e1070e22c44528bc50ffa13541d0456196f62cfc2b0817511da20ba345c1e50d1631c44e944dd98122d2c4f88b9d02ea382447684dc8d032e0c4e48a2d179e32cc0ba84dc8ab7079425e8017261a121caa5945b0e3622c43d687fd0ab61384724951302de074ca36817b09261a4404d82751c52277c0d08bce8ab7079425e8017090e552ca2d871b116221143fe80170d02156c44b86950fc9156e2ad89288d0330445fa8419278912f617484f10d02079400b86b528b61c6c45887fd03123b0c38b85d900de12f41d5869d0f4655dc1d0853309aa39542f085bb16a2161451a43a191da2efc1d08a1c8f472dcc5c587578b761e8a25ed45b0e3622bc45887e903ca2dec25e8c910eae2f1225ecc05172a2d5c20f42e983ca005c34086b528b6079400b86810312176438d88b10fd20ba4abb8eeb12be29d4a168a9e85d31c6c7618b5d097a2da445882e90a5a2dca174cb5d05d11ad639b86a916161afc1a9c0bd05621d1a15bc66b0d850626726848716ee43ec249805b01520af415b86bf06a60ce40c4817a8d031a043838b6c8d03079400b86810706263a340c71b11621fa4aaf8b0d277626f233ec54f0b6d13e658694df1379033e2e88b5f090e120c6e08027050e00dc0678e7d0d6907960f2839780ee193432585d9151e04fc54441e5872e1bfc0f28b7506fa3b3c34b873116a238ac27c8707283616144e944f98b7a19f438d437b8d3a0dea1cbc1e509f21a047218a9f03ca13e41cb86818d2e1cc4340896714a51a062c58b1889f307943408e4313550e5e38386970e620e5c97484f922c51a064df831d0f4a08a44ca41e596ea07943408a370dfe2f6c1be90e71d9e063c0ba8cc08d03079437f94bf16e913665a884d913fa3b0a0f2cb7503ca2e34383957725d208a434048519602103a0f2c1e506fa474c5bb8ec3140a24a43838851072d24a64e989f90d922da2428ca050e3622c43f4892905d2) (q (ReplayFast.packedGroup 6 0x40620c3c0c5019a05040658d47201a03dc78780f1203606143de8f8d0ee60a54150829910563f6480588ad00c23c1470f90210bee1a240c3849b203103ce28d814b1f6903c607b80f31ef603c480b8f0f093a061407191570f7905165e1877281e305040c280cd1c2e386c8139015028a407c1808f7b01e203d4787904d201a371c3b8826d10424064a9186030ca60e5c32a43018282409ca024211a98e40620a2c45b0fa234620a0c0cd0192032c70b8e1b203a127c0a085af203603dc69780fb1e1e3dec8068145202e061c22d8b87084e23e486e4187830a038c8ab8210828b40740a290190192032c0668d2f1ef603dc78780fb201a127c0c3829505420a647ec900b0c5a387c810866d05a6226c59c883e830f032406580cd1a5e3dec07b8f0f093e0614071957910f9051607d900d0192032c0668d2f1ef603dc787849f030a0f240a2887d0ef21dd48f6881512aa163c23b4145830a038c065829505420a647ec900b1c3e19b46164141a03a03cc7bd80f701f605040c39018828303dc787803b01f640340a0849f030a038c26191a910763c74904887d052a0a640a242a782923ed210fc185043d0506810814101f6403210fd22b0f7905060c284c9107a48ac07b814084231f543d9420981e63dea0c3cf0f0076403424f818501962a9c8d4829505323c748b4900a830b033421581852036110421a901519ca405a0c2c185019a061c6ec9014830f111407b8f0e830b03dc482418191d63f2a073cf8d01ce0a5414c8fd9028b18b480541418f7a3c3a055c20928d1029e24e80ed098620f48f6922b0825025e0c08097052a27ac05393e5090e34842e58d1313ca4d043318410814f4f940538185012e121caa58145134a02ac34a87ff10ee3f9446040a7814e0502055cccd0b0e31fa053d3e50156029c9da4181830a025c6dc89a511820aa40a2cbcf0b0e2ed2055c0ab010a2782055c097052a27ac05581af157e04c2055c09713c2557c69040a793d6061c0de863d012e061446080a71b72087c4d28d210b0e0be411287da814f061c4f581bd261a025c14a81850422121c0c0954b0cd602ac24983391aaa17e405387a7201e05ec01383ff028a1ba48968366843f061404b89a5179e0e3469041bd8cca06ba0c3c63d0cba19a433182a7030e169c0de4187812e06141808a03043e129c0c343018e7e3484481830118fe0f8c62842c7a7e23f92119c2751ab906169f289eb06fe025c14a818504663b3c11c82a706d237aa153c097052a27f49fe8587178106160c284dd13d64f9439c837f23de3482119c9eb27ca1ce455742038f963f920c2c9eb27ca1ce45578185040627ac9f287391a4d06f62e38a96830b27ac1bf93e50e72301c04b81bd045a441485a81850c7a363c0138a42830b4f944f590b5220a06144f5837f27ca1ce46038ecf012e0a540de8a4304ee0a9c35e94f304650a9e04b8295037a290c13b8337046708e46f1421f975e161c5e441b7810a557a0c3ca0b175905360db827526b9025e04b89e1012e20a40a689eb030e0e0410f821d254202f4767873f12ce28c210fc73f2865082e18e871f266e13fc45d420398f2161c6644187830e27820dfd2a105ea0a9a0decbb30b0e2f320c3c08513d6076c2b08d208303061c274951282e71c44a67414d93d6076c690414196d2161c5c14113a542082c91840978df6025c08989eb1d8e1ce49f241139d9e1b3204bc9eb070220a2034c21d1561014e62f80bb1779011682a8f251f7a40c47e79059208603b4089401180121bf4699849280131bb497381db001239cc2fd90f707f23a3c3a18011010e546c065814d0589004639c873727b20fbc0114009802200242fb936e80131cdc00892c103b649046e187430e721bb414a85ff07f20fcc1b986dd0ea21d74034805305921cbc970804523ca00243c381bf0281014e39b92c10eba01a404b848d01520acc01187810eda126c07782cf275e1e1c4ad8d1d0efe350c3c240118dda1d0c00882c70bfe0b042468172802317dc24b80a903b649f42fb923d0dda0a54247818100a6087c39c873721de479c23986dd0ece1db43cd80ef0eba1e1c24e82030966004433c8375037a23620c0c1db0465014e0c080530f0d08ce93e93ae843f0f5c8d141dba99602bc1c081db259e124c726841d036e25fc119821f09664e9c260441d9e820fcc72681250c1208d210fc4d9083a087a304c6630981108ea1687e7222a486c6fd8a6f1c510e1e1c3842289ff08744098d808847108c08c92650fce1fa490d880d1a563402211c0af070223440db43db835e199455b435f909613fa13fc423089a2d8a13ec61d05e246d2129c08f1a9108fe2ab85a0832708e4703818fa8422b041118b2280df293c5924005804200bc01a873712ba01bc0c7875d0326008c3c092e122a618641af8767047e080c1d0914f00220a543b387870d7a09f42fb87d70eee09fc00241938e721cdc0108033006a43bc1ed8760831f1f3c129816b85e21afa037c02112ba0274037863d0042257401a86750eba063c532816b1381063e010895d006a01bc31e86750eba1ce437686e50e6e202442f819325c21e8433c876721de1e6c14083750c6e1824188818f04ee2bea404c06f004225743b68265151d19d63e7929904a505ae31e86ed0dca0904132863710121db2037c06f0042) (ReplayFast.packedGroup 6 0x2dd2005d0150b5a3c3c86c828b0ee611c44158b752032197ca914007854e0564787800b00be405c00390151c2e386c0a084a10c464082005c007202a002c80d80a1001a10ac223810a801b001c80a800b008e028470b8e1b001a40740e681591e1e015c0a08f7b094250c48108ce913d206c44c789f4801b039c7e5800b203600342d6851713321e7c86f88310ede14f4276812d008e1ef46ba8f7a81cf001c80a80e7203a0564787849f0281039e02381d311d6093480c8557000e405400685ad02b22e3c787405f800e4054005901b008e00342d6842f00be13b4284810d02923ed428d953310ae464c8d984a912aa18c480e81812031017e023805f1ef6039c0798fb481cf002c80d8007202a10bc205851b296e30ca02fd405000f001c80b800b203610d4073883d2456017c80c848d1ef61ef409640e7800e405c005901b086a127400685ad02b23c3c07684c280bf002c80d843523da07544aa40078016406c1e580071e1e11640a58fb507fe0e346194007800e3dec02bc00b203611343de877310561dac90480e5001a16b426184a10936408480c809901ce031480640078016406c02380a12862123480c849b00be3c3c076844d00ae20f441d922b125654f403d80811fb2001c93e82b508f24134087834680bf017c0508459010d015e005901b001a16b4076844d0209002e005805702fe131202bc00d0016015c2a0850708e9015e006800b00ae123c2a7879480af0584023805700160f2c22a855922a2042449c41618142011ca1880a79c2e386c674400b8142003402381611e1e16b470d901702fe241424e80ed0282405405384c30c0620f4915800b0f7a54f47bd8fd9286217dc15f8c070cd505fe2a7800c828300342d68140808f011c7bd81b5042d05f66b08f0e820b12340e7404782b2011c80a8195001a069c0ef81f11f960a9c78780e500ca022c082901f02fe05f424e849b202e406422b879482ff3c3c0728d3a82fb06ec8d981dd10da1f4c0be82cb07220cd41cc9012820b00ec2278106808f011c072812c808f011c80d8161032a35347874047854e067428d8517202e40740d384b5008e06547e581bb020a027c3ba81dd02fe155c1ca419d808e06543bd90df0c62069c7e541078f7a039445440f3820e35d2006c1491f6a057480d819d203a03cc80a800d085609b480b851b05221194787837f1c5a155c86f86311f9615d448d901885230574136846f001909b60ce901d096a0d2a0e7cd392031067624f815d203616bc00681491f6a073c096842b0339073e28b81c3236621944cc85971f96155c93a419d81da127c2d78d6c828343643b9882b112903ce079901d093e057480d85af02923ed428b814103863f2c93a85570b2e05644338f0f245643620a0c0f3203a057480d81491f6a266486f876f21b204b60ac8f0e81e70564092400ba03e102c7878e1b23da48ac3de807b01023dec003904d2a9e222430282e7001500360ae800d202a02840798c37024b16842ab8f0f21b21da440a8977203212c41a540f381e64072085cc371e1d03ce80d800d202a05640a48f0f1f6a111c28b8c32801b057480d800d202e10d419c400d80be03cc70b8e1b117e00342ac91510b92534c3878c1d271d0426086810b0796385c70d8140801b393409280f300be22fc1e581091f96028401b815d010e076c0968291021e408480d819d05223f6480d80a11c2e386c00680df05c20b946c1900b20262f941ba8965173e088c539419d9e1e3f6480684150ee620ac456412da0360f2c0508e171c361bac80f94f11e1e1144096904d150214d4543412d801a037c173862e821303cc02f88bf012a04246b2882d035a1312079c11909da09b480d80f306e6405c0e78fb5071a0e5c78780ed07de0f2c209812d13ee0ffc29e8857103246cc3b786310f7a54f4885819c87ff145c1ff441386e6405c1f783cb04da406c07985af07ff341c80e43ef872e3c3c136901b01e60dcc80b90151dca0c04145d0d90ee620ac5ba828a872f03cc0508c36871b0284220844d202a3c3c02f8086839f09b480d81cf089a052c78741cf84da406c0798373202e0e3480e85af025a1e540e7438d9a163b9487441cfa03240747248c35039e45021bfce2d21be18c493a8fca86e709b480d843501e60ce661981d58a360a9a079c26d203607541fb90151dca0dcc80b846b01e60ce21b9c45f1e1e43643b9882b06022dd480c95230c3640842508894867309b41fb8ee5202a0754215901b09da0ce480b845f1e1e43643b78819060214f219cc3f704da102ca5b41d584da392c13683f71dca0ce43fc86e903aa123a19cd52329490cde24f82618b5e0982180c5af21e24072136c5490a0e405413684ed02c23c3c02090d90ed6202c4a483e7202e0f14145c795203109b622281611e1d087e4e3856113c506ce0d982179c2e386c3a342099a6e1b020c3c49d030b03a4abc809e8283437421240f182a63ed2062c4a1093e40846ab901c8143031406680c9019634bc07d8f7b201a028414a82992016085c14540a181e21de406480cb019a34bc7bd80f71e1e00ec07180a081e3032406580cd1a5e3dec07b821f1e1d03161048187202a031406681410196351c80680f71e1e03c480d81850f7a3e343b48773052a0a8414c881510563f6480588ad1c3e408433686891db2))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec1168a5881e34f545618223164903a60c78dea81cb063c7fc40d78b161b22063cb5f07c1031603b9162816315742008545025e138c08d849701624de424740b58e224482059c4cf07d5029e1c080af029a35f2051d4c51e6502867398be0813f1154286409980ee35ea03dc45722a1017e9a1834e80972ae46078ccf163a0aa45e6404394962b24539818f1bc1004e7cc8f9f04d23bca006ccdf206e552482d400b81960b9c4a8400780863c3c006842b000e3e7401e80ed00f61dcc415800b042100360059019002640540218f0f088a436400687690ed616b440a809912ee25a480e4013800e3e740218f0f007a004c1e590e3093212d480e804b04c2406a025c0130796438ca21915100be054c00984b5203a010c78780ed204212643018065001640640488fb50386027c025900d05a612b43aa9013066a186204fc0431e1e03b4810800b20320244805922905b20d6c92e404ba042004c25a901d00863c3c076860300ca002c80c8091009612b4809404b81ba0ed46c682b105662b7a021c013020a059c80d8013001640640038f9d202a012c1e2844109ee0f9c40d8817103a155c40a88191db219b4021845f203e01dc29f85ad0601010e0058c288027004c0519017001640640038f9d029e3c3c482803d01da010a009d017014e406c0518013016a053c787843d000e3e7401e80a1039207ec2898519001640641e484a300d6024470c8e1b01da02cc03d85310a521da43b59193241254c404f81472186007407e8fcb0e9225e42e1831f1ef61d6c45293df0fce1fd49b5813516ce493c285409fa02e029c80d80a3002602d40a78f0f087a001c7ce803d01da01ec3b4876b2412205404f9015014207240fd8e171c36050c0628f7b00b64f7c1d780be818b028c0e49017001640640038f9d12f23f2ca9b87c4816b405c053901b0146002c80c84a30b5a10d405a80b3800e3e7401e8d70814f054c05140138146054c0ca80a700263dea053c007202e406c0538f0f087a3e7401e81950016406425181a91f960404076807b0ed61dcc8ba882b024614a426140a7829e028e80b8fb5014e028c28d81672035028e0538fb50016406480b80a312aa059c05940b7897240ea059c4352035028e0038f9d01fe002c80c83c90946028441188271256437c23c878d014618c48918335203a3f2c80980951a3a37cc91440a79e1e24140038f9d007a002c80c9017094603b43a6409f8016406486c80ed04910266495823f12ed015e0a290d8809f37a42d0400b809e405400580990142015c787806501da43643b481dd00be027c80b84af07a61e5422d901f02a63ed405380e1018e2e040dc81cb203a3f2c8e19013093e22d416f82d70722408434481830aae3ada053c0990016015c04f9017095e548c3ca845b02a63ed402790151e1e436491580db1e1e03b403280a1014e404c0e0916f018a245c6ee900a814f0bcc104409f809e405402b8f0f21b21dcc41580ed009e2db480a405f800e3e7407f80f080af059c005404f8016001c7ce848d1ef6017c80b801301d2065c7e581671e1e24143db876902a63ed425480d72039002e04f8f7b009e002c02b901c8017001c7ce809f1ef6406c2469015014e3c3c86c876b101624c480b800b0249029e04f8f7b009f123480a901b000e3e7402790171262205c8c98971029e3ed2027c09f1ef6013c05680af000e3e7480d848d202a13dc02584410a2202cc7e5810107a6029c7ec80b716d627cc3c9845f103e407c2f383ec816f405480d8441011a053c7da8067037602dc22f829b12b640341e09020816f001c7ce8fd92036405427b8511203e180439685e718f22eb403b817521f63192053c09f1ef6029c027c007013e3dec2468511202a028402781b30161013e0038f9d203613dc0258441009e01647878fd921b21dac40593cb07d902d60a78f0e8167027c7bd80b3203a15d40d488a68167027c7bd81a90166027c7bd901b0b5e16340038f9d091a405428884f70b6e281a059c09f1ef6406c2d7849f000e3e740ca848d202a110405984c3107a47145cd8db51f6902ce80d809f1ef606542398057091a405422080071f3a012c91f85af093e05bc05a80b301de40340a782b324fa3ed48058fd90a2e080433784db10b9027e0038f9d013e3f2c0cb8012813f027c02b901d0aea3c3c80d80f3202e10f425880e5002606544a090cb016e3ed2079c09f00ae4074787800701e63f2c0098195128205b2079c0071f3a065c09c80f2813f027ca0281058142358204fd01b202e10d404f40e7973643843d4409fa02e406c0038f9d002603a40ca81971f96053c7da80b712b240742d7809e816f16b404f901d0aea229a04fc49d095235b202bd01b000e3e74787803d066d010e65d807a802703a40038f9d0086015c80d809f202a110427b903306b21de400980b6813f015c80d80e9000e3e7402180a101ce0f2c08290190936027c0c2877d08561134225882b1e1e407c2638055084216bca8e901c820b039c09c80a102fa03ce0038f9d0086041a073c0572036001c7ce8043202e10d40c3405782ce001c7ce80431e1e015c083405f88aa1e5202bcf0f1a9a40540748e171c3610ac482844f02720f2c80f878f22b61df441584c70b5a454430f86170cba0f2c2aa8503041a1be2023c6c30f2217ea006d0d925f2) (q (ReplayFast.packedGroup 6 0x28d462884cd0b1614ac99c420f9962083c10b81e9049b28d408f8c7e842f1ca408c8216841f1ca408c86e90a1609b40ca824d041e32c4396912b153e090c00382eb0f123ea412b8fc704c2007c018837d0fca233446e8b0d11a609dc641426d83d2093439481190dd2142c50742618c423f1c1df424d823e09840fb824c84c307a450e424d823e093429481e91459093608f820f01b607a44d540db8e521b94658872d2256090c00387890c423ea412c82571f8e032c06d80df003e00c401a83bf15de369c2d4839d028e4dac46686828493090c11480071f523fda086c10d1091085e374850a841f1ca408c86e50dd244ac2858b69023e349c4e940c5823e2732058c66b0d52243a04cc0c5041e0264058852700ee00446558ca31daa0f7477285b08133083c0588527042e1c1403b80990da247d49fc9308842f14cc10780c5042e1a5c2788170842f031410784f12979083e509820f042e14b4a5780b10d2e0262107c20f0205085e10780b100ee32ac0818c610d2e3b5427b8b4c841f0044062c0c5041e124438b8c1d0a4e0fe491183d70cca11a42e68c3e84230874098420f818a156c34b820e818b2cbc0628527071d031629380b100ee085c06288c70c4a084476a83dd0a21085e29d8531118e30ca106c223161d031629384010a2102c610681eb042e02c442880b1042e083429382490e0a093451b80c504ab0f742d8424d8b0a33042c28705018a0f7403b871b116222bc2de8b01299a29aa124c0b1042e01dc12485bd049a1614a0d80c50e360f7445888af299a2eda126c0b116022672058c217041a093412a826101622852130c2550b0a02c464442558c22315a126c217041a14cc12680b109e2312a126c01106ed092650c85851919085e10b94bd042e092429380770e2e1d4c5bb4249842e08340088c4b046b14cc65142178a4e3b9c10b852d041a1cfc0088c7b12ce2a7a10bc5271dce28742c58c60841b149c10682350a7614c44948217186508d610680970a4e01dc11a84df0e0a14cc447907102324c2418e8bce846b025c29380770e72477c74f8ee502320f7410b8625112e2d3c6ff821111ae0fd410e87011691085e773809684235004625420d965e51ec04b4209a4ca2f3a101c65f05d104ce2ae811902660cca100ccbd09aa329a015c03100560fc44d641fd863622ac8fb41ed8d3617520f1c70f0cc1077e042871a80d31c1c88488b3275201a438d41dd8b763bac114864323f9075632182f9044a080a0e7c2c71861072608f81bd84520ccc0ff835f0fdd06ee243804f1cc906d643d8229051106ce387872109d61b4a050c5cb1c69027ea03809f014106c61db86d2835b230c8fb40ab85d602aa0d3c70517fd046e381811a833b4fac72840038d66000a0c3c735191506163c5842883070bcc52b41818b162bca0bfcb450fcd05f62c482a1054650f20b8c011189505b662a8c4514021a8c613416186221b642b491a31589053604b8b4318e5052e12180bf0c42001a0a4c175179d028632e80a12719051632e8e3e828706f446481ae8283138474c923505f606b4a8941399dca50bc74c41379ce608d209ac7111c4904ce10e8758825b1c3c9a341258cb21e64a03850d08aa0f2c5f0913282471fa4775410d87c6114a084c5cb2a01034e1fe8a2081830ff406040d18c563b948a440c18cb6358a02cc11f0d9d008e97285fa802705c435f401182121bf40088013004619942fb8497119e1d1c0d7800900b101c631581690cfd008e35d92a30d86004437e8071221e07c41dd927d0046125a038c2b900a700248f740138cc6004c87b93a70d86014c011d18b004612ccaa840538cc61b0c07d93a700221bf460383bb05723562009c66300221bb437387270d864a8c60382b92355004600886630aa23aea008c0d10b6e07dc00981e303d6149c0b3816902a615140ae809d23de1aec332863d0d7e0bd49c681090dfa39341c1830b1a620af40998011095e27c424b918507ba014c1ae82550e0201c438f9351116207b4203884509f62fd2038c8cb021a3152029c01701a6337a009c0d103ee078c0fa81eb0b6e2bd42a7816702d2054c2a28013013a01161c191ee80274e348b88efd0b6e149c08486fd00120aec09991ef0c7a1ae402980170e3e0cd41d8835d018222c42ff92e700e20bc48e494e70d0221141ee84931b3a1adc02281fd08061264009840f15422a7a009cd89002603fc09b8797238a48048ce8123114637740778fcc82473c6481682691fc1014e8b885b70a4e337c4658acd1e3a3624009807105e24724a7080ff091e367435b833507ba100c24c8c5500a604dc20690df208e3ca43ef903481a34e340f581e303ee16d409181f513d204240688d5707a218f433284b901c20bc40968759024a0b0c8d18acd16ee2162092c6fd024904b637e8759025a04960928170825b0b0c8d18b7710b22a7c06b89aa824b0e0c767412383ee1afc0f181eb0dfa048c767859d0706078c7268d30824716ac84684b10021046e3848cac821b2d5c5ad8197261d034e7e3903701462aa482a843905b9034606880d30d6d0426478810902172b4c35f410982121cdc37e83bb29d9042637e8e950b960aec15886b90d1d041e0ba8422820b51d490540c981ba032406d81cd170215ea02cc5f70cae125c02c8a168203097c62740f3aa82) (ReplayFast.packedGroup 6 0x32e40918b7b24320db4648840d021a152c2718b50821b10343848ab3035631a404b810c82472acc0e38cb9197a048c4438250821b043498d42259566071c65c8cbd1fca21e441b822516f609462d18c90844b071c65c869b1566089465e8649243244bc6488c69012e17120e3ccbd156610ac33193b52ac62dec64884eb087506ae0d58cc30a6632420d5cab30a4e06ac5bd81c7197232443cc8cbd0b46048c44341c7992214bc0088cb283574864659852f1921068e55984ed034606ac04b81eb0a39068e11484ed1986068c4b3864d0d362c5c05781eb196614dc99b86d71c9d06ae55981ab187a0f8c0e38b7b276e32f45088c90838f2acc32782291dd61cac3f68cc1108605144798cbc8357071c3348a25192213340f581ab2242154c6598b7b0e1e14a465e86431dbe34920e3cc910cd2047c0e393c11965071e64884cd276615345bd82550301068e6348a25023e147466181e5010a506c5a6871b0e76166c458418d8aa630f207bc0f7053a0a8471c40f79bc60a646f340e7810635da028c0f7010e53c402890631f4a094483b818d20d60984073814f1f8906361289077010e014400e94f12346059c0d190631f4a41d427b8f8b029e3f145cd8797125645d48c38fd5038e06343ca855720de0f14252847684a3021c01082511a0e41aa128c27b29e2418c7fc825104c3059c83a4251885e2a3c11486011895068e043805129e2059c0f590750a221cb460e413d82022a12089c8d5066503060c586f30d250246321938a811f1a741d5408d8232029a045c3111c623a54089408981160984458808d121609844588089011621544c289230e0e426c38d864d0ca226044a58011018220e2046c1df0e0a25aa044c089011601dc4c4808d1c2902264c4808b00ee0224046c8931166068a044c08b011a0e9400b8277130a022436386d503be22c43f48981271a08741964089811602341d2801704ee2614048808f0d0e1a744c0808b011a0e9400b871301121bf42e4938d0cae501c12880230c66174c7978a93162604f415786c084ef022c048808f0e0617040ef8685130222c434c80110f5a24544bd81db1c1a239209ec08b00ee024404790ef027a40f2046c277011a023c1454277852209dc4c042918452242a13bc01104ee022c046897312f638244b541098212026213bc27701160234047829b0522252c485909d12f6004415a82a685230a6c13b808b0522004415c82bb0e0e248a15dc27701161c6c42a863d00ee261c4c242b981162a3c47488f70e0e2102148c08b127a137414d82771896247c38382910ca223ea14dc73904ee24f4045808d011e0a6c15c84dd123e23ec4968707264e0a44111863d28ca244215cc93d0e720a6c046808f054e242c15ac93304524c9a153c08b04ee0214148870512c10a6e5578e9c85231c6c045428ba64e24ca13bc8b104c31ff486a89328347026438f408b84ee23940d1808d0122022c4b9885d09aa25aa0d1c93304ee23944c8828b034625ec76d811904c1068e046808b12ae435440087b103450a2e3d58e0c84ef26440f58277122a24cc046808f1fd2242a13bca27015e09dc148809101160a6c7c84277815e09dc045808f1a7e3b1a13bc291144e02bc04591e504ee1c4438789852a461e2414d828a84ef289c37d82a7056a43ac2bb82770e6e0b6a15ac291144e02bc046808b05363dda153ca270f7e4cfa14dc96b12f6163c4b94291944e1682145cf7d1f2e183c7c74277a67e4d7c8a3426d8a9a19a46ad42619cda43520dbc1b70ac1096e0db81e484af121c77f424990b210d42874101a5620b22051c1010145083e6bb8d790e8d036e1b780da841b088c11493fd2aa6238c58342019b9a142a0ffcb052755072e204805b0591060e114820c829721fc8a888da81e7256c71840db8e5a198c1008cb12256060c5c48ac302961cb433182390cd2060c62581f7040244ac0e593fd01e6088c06d852f161d072e39686630cd2060c62581f703fe0804107863d22562e2418d824301b609cc2238ff283071ca437481ff03ee095c39686690402083c31e86e7196244ac1308183039608a41248fe51102220c42587f126ae2d645b9931b04b50926570824915fd072e1368a60830702fc0e58183074509b63348a8f063616ec5558abb118a009c55942618e521ba40ff81f704ae1cb43318669041e18f4658912b04c209b428489be84db44ac65887290e5a18f410782010cd207dc37481ff04ae09841248b8d16e6265412dc50916d10926114831b04860924003827304b61f82130ca8f18a608a493188830fe24d5c5ac41ff8e5a2f7c334866303fe312c658826083ff08042dd83dd041e1cb431e81ff19621cb43348bdf151e09868a8874e84b71094213803504b5080639686630401095e2848096840332c45638cb122562e2c0fb8cb1199a0984114820f26ae1fbc425825703ee1ca43748cb104da221463f94851dca28d42218201197a20945ec426d9962329a130ccb119ad095e0fb820f0e5a18f4658912b07ba095c334866304da08e41308b2116222bec52382290a5e3fda130c72d0cc60f74107863d196244ac13082570e5a198c11c912b196218f410781f707ba09b4334822325ee312c7fb852f1939098652d8261157909b65bf8cc51636098618d822d2725095e39486e526d5085e6538b8b18fe))) (q (ReplayFast.packedGroup 6 0x1ad456983aa811330cc3828947188a2cbc1d493f724f207142c882d101110a16095873703ee0a141be913d02d90a1662a801b1896061c45887e903cf4f545e5412b98aa006c0348aff02030e0405794c9050a02f436f92a1020250440f3812b1b950a16185828480d3061c458808506ae312a00dc01b00d231540c388b10fd22a3ca468ba880d32bfc62a801b030e22c43f485cb000217ec10e8bca8037172c62a8b59056239c410e801b074a0c6c03493a9101e1f9c3f887f311760a049388a8e803731542e582b11ce208741578b592aee006c15d8be6803718f4547898700350ac60d7801102d90abe1578c5516b21c1c31e8a8f12c61c6a157cc55055e2d642e585fb043a004460e8f22855f2d642e58e71043a38d431e95768507088c54740598b1601620fdc9ef086e07ea128c73b04a1077e29c81de84f7307c4024029a97600a43dd911284ef349439d81dc81cb08e407242678e664a3a132c7070e06518c4e78b53044b14e406b41cb9316061a0d9d0f90b6504969fe875e81934fbc0e540c7936e50fc4d1405180a21b4a029c9db0d3226ba022c31d008a511c34c89a6808b026413089b513661a7c4dc40238e72011200dc6470ca22bea004d09f0c16031c331801b00121c3c02940098046198c063801b00121c945aa8b5c80470dbc063801100461682063c0c701b6054c06386630012514c1b78727004615cc0929563055e09dc06d80111b1a0322063c663276a0abc004908d0cc6049495b82af0012198c092860b13aa09dcab19173296600440d980c7151e099c55187c88367198c1578009024a182c4ea827700222a8c0d988ec83f73bd42278faa83670a044e483cd127e163c11240c983660cf45ac400980120004373872702d21c92004c0010bf623fc0048c0681571c24598400d8002165400680ab0f9e1b02006c2bb06e2005c00086fd073640dc00692230b92000415d837120b63154064827b089e3c92064c37120b6001c18981fb208500361cd90371cee003438a8329000e337c1cd9037001a416c54c80c883f7099456640c98c0e4172029cacf256d000602980010bee030e15f8496805b34bc24b40018cae07ec064890905620a0c6d58665019200d432b84250cc607ec3ac801105962424158828305761ae42e78031005a076c4168d2d052a3074061830b05ea0f7404b8d31037219c48c5800119be505c9a88c1681873e548458f5308723e32000cefd05863e6c7d38ef7000200fc06142c3823610641d69351101a315465694d719090a0e16182830d7e4e0c24940c983f6125c0fd80110576076c1f9840505620b1c726849305a611fc11e80c91a610b4e6968eb6858f07ec15882c70d7d0ac633286630926121c2fa80d50d720ac448741fb85a602a40ed86570576004402982bd0d7e1a2c0fd42d380121bf444c874685971d642aa42c78d72105a15dc37d00a50ae68d186d8856b0bb49948b32855f198c36142a7845a0db48978ded012e0432128c08504a10a6e3998d5e842f093410b410d845a043214cc69723a10a462a88798851728f44c980bb147d09ee13d94f10bfd09de3c8951b0c01048e091862a84c326ec06b8b0884b7061c45887e9004b49540124255830e22c4402873301a5077e29d8c72830f021438f852703be1c0c38287010e2e02644b68ca7027e2ddc705818684a32f8c36286d124290226044932c846f022467841ed81121d2a0e3c08911dd06ae0448dee83470224862418d8112457a073c0e71d0101d625c8074830f17442ef4135802219aa091c1630cfd0486236816708d1047620d8e988047524c37d86630e4e51944a286e90dce4c7c0118bab046e4a9c0ec818b08fe4ada088c54b01b5043634d835481b31c240f640b986661cfc3f688430121029e05391271b01027e45d885480e702e4661809f187a151c05c8cc301b2036c6048c69034632e40088c6901a62dec6598097192214a4983811d024201cc04484cd01a62dec38680b91986027c61e80d901b630240d18cb90cce0c6c4b787e70fde212c87983dd1ac647d466083e90eb501ce0698b7b0e1a02e4661809f187a036406d8c09034632e4333831b275208742fe8e370bf60f748fa85b900e5036605c8cc3013e0632069c0b91986027c61e80d329163022069c0b91986027c61e80d901a632e206cc0b91986027c3138c3c81a7068c09a8c68817302e458b80d301b2096c65c40d981a6289404f8c3d12ea061c06c81110c2631a206cc09f187a0fe451040d3813e30f406c8cb9030e043404280d316f631a40918f22830f02e4a378b16821b036465c871712ea00441ed8cb318d214dc38f88b101b232e438b897507b631a404f8c3d0cca3244a0d84cd030e2f1206cc0b9162e4fa4aaf40b9817203640ed8e4681b302e4042809f187a28940f28cb91442034c1ee8c6901b2324205cc0b91972043463481db144a035c091c52d1921044608f83332836484a086c0b91972027c61e897507fa238431d93648173044405c88b128361c6a05cc7e90219027e0d58ab3013e330c328871f11621fa405c8cb90452043205ccab3013e330c32881ab024602e451280d70eb231a205cc09f0171048e559809f198619440d5871f11621fa410e810da4aa2f1204fc10d0246152c63493b72926027c1b78cb903463022091c799021b06ac2158cbd038e) (q (ReplayFast.packedGroup 6 0xa5413e80690107346c7358ec11c5e0b3c21c849d04c6365a034c0670386147c0344081896e33d2034c00b1cbe3434711809f093e0b3c131818c80bf003c00586bf0d861bf43a2805f00d2018c30e91c902be0b040788e030a3e37e2034c0690df62b32034c6ff153e002c36186fd00d21bec33580810cfa002c361863d0dfe505c38c88b1108a1afc3a28097036e293487982c107ba0ad424740818dfa2b0a034c00b0d7e1b0c31e86fd0d521abc32f86b100362b0c37d86ff00d22a744838ac9132a025c2c581ef135101a637f8a9f034e2b2a02fc00b0d7e1b0c02f861d00c62aaa02fcaab00161b0c37d86fd0cd6019c00786bf0e8a018c8e4815f0582017c230806919e6380c6f38de31bf237d407681c3093e24ec8f687c280d31bf40c1405f80162d02007c00b0d7e1b0c37d86ff0a4e16dc0408c1d0856197c514806900be37ac7018de700c6070c28b8fb923920d240af833f093e03bc0078df880bf149c04086ff0b6e1bec00586c3183a28a432f86fd00be18f435f83a1153211acab383dd194e020c3b1409f8016027a040c00b0102027e07680ef19fd02060408db302a23a12040c5270b6e002c361863d0b5e031441e922b01d2113400d865f089a1bfc63980970dfa1bec040953d21b2542c19981bd0fe2332404f952481d333ac0a88d02818b16bc24f84c6817b03145b04063817a018c67982631bbd018e1348062817b002c67f8de704be384a044c00b01ee350469a82971a79013607f8d09009a33ca005c00b017a03ec37e823901ea002c04480a78f2a029c26240898112002c00d86fd0df61bfc094844f089a3b1475e8555017a1ae42d682391d9237e407484a1007e2282094c00b024310e400d40898dfa0a5411c808881ff010401f8df48113002c04480fb81f21e8a044c295011203a437e80f581e233ca074c00b003603a421c84c51a9d03a607a800b00361bec37f8439089a03a497f8ebd123a07ac2aa40e980161e54053ced1091d022637e8295014e022417091aa814f002c04d9405098a029c00d951b087233ec14e8cf2814f37e414e8e4480173934005405f89222942005c00b00be0b9417180a7019b1b6c371856480170ef400580e7019a340a073c14f08be119c0ac8d9f1cf63a0428d80e6819b07a41de842b0dfa1d1437f80cd1bd613d411c8fbf1e92351414a9251041e22340cb8dc8819b07dc1da83bd001610ac36d86e30e8a1bec37f80691d022b6422d815d02a639e473d820f1b3e0d841e1849d01da03fc0f68dbd000e180c7e340698dfa1bec37f8a2903a208a42488ca080bf02f4887400b81f6017c00586fd0dbe1b6c37d8121025201a405e8239031e03346fc80e9298218dc095406980be01a2095c6fb19be558c09d412980be04ac090c05f00161bec6fb8069017a42346ac92d127ba1ee466f4069817a01a202fc0fb00be02140a08e89024205a409441219bee294a02fc00b1ade017c1ee812080bf1bfc37e856118f61bfc37e856109222de438e88b1108a05b404b805f194505b637f80970dfa31cc8798c9281d30da407481e1061d05061b48e888017002c0668e3f2a4629e4247400b8016026403b8e8902d23b72005c00b02571bf437d80bd031e08e4186828f29f2378a005c0fb1b1637dc36f86db01c2002c95b40cd81ba03345294129813201dc76e40e98dfa1bec11c80e8814f02f437d83710dfa08e4044c0f11bd501a637e86fb0325006e0348c5100360a4404440918232029a044c01b01120db40348c512926006a044c01b0112159c5f38c450112006c2cf8009028a312c6298697012228046d188bc8123006c044814518a6006c0048c4b16b20c6c1d2828117520e1c57f817f03cd02266288069803601a40948c530112167c34b80910ff504a65478ba9063a04a462585bb0b3e148490283dd0fce1fc461980ab064e309c26a814100e502464218091151d04a6004801a8113006c044812900e6160c2c28581184e28046228543015e1efc13c412980361ce40948c0707022ea4500858b184e13842a18ee52ab60f746258521151d04a639c801b188a16247638a00811304a457f8335011104a65ac8a8f0e7e006c0ee80688113006c0048c4b151e3f9444187f10c860a54a468239165a1c440448b91227e0a9a044cfe511061fc4a2383190036073c0ea8385048205ca034c0091895006e62a801b00d202240b8859f174e061c45882851009022662a80890256312a044c01100d301a462581af18aa006c03b8069189605b404b80890aba4fac46f8119013218ec44582b12ab5022600d8069189605b404b8c55057e061c45888b30fd204a4044855d02320a0c1994129812e1cfc03b93eb08020b0c094829b1ce223f45e742c3a7d610040948e71043a495409c8ba0857f006c0348c4b02da315403b8b590e0e1c6c45887e9035e025ca05855c82db315400d816d00d2167c161818711620afc40242c398aa006c6258077035e2d64383871b11621fa4161943f151d0b0e4d893a923ee2a3457b42bf98a61a6457f42b1843a0b2a0b6c069189600040ed819d02d901a600d8c550b3e2e9c0c388b300d21f74142c69718a501a60958c548037006c6258c5500d2158209ac1350d7504ae5808a8e81130ecc57c4069803631540348aff025628040c3828517ce253445d8813117221ac0428089055f) (ReplayFast.packedGroup 6 0x1c5c0068001014100ce2b08029806630540198017003602045c48b25046a1c1c33683b91e464b5c45888af1176012411187fd0fe6204c014408180660204044c00f1711020604080330ae2005a040c0330036020460a408380163a52040cea108c6005c33683b9116222bc45d87e90ffa1fcc4098b1526ee01245c483a70e0e310c12e802980522f5203ec00b216d01d60058944806707dc040807500fa138427684dd006607a400d8b7901064b5c38e81191162142c5198b252a0a08c466c84810375020e26e8adb16de2cdc18e913714b1020603a807d09c207a42938e9f04ae026203ec4dd044201f40f480810e2e192c03b408189ba1c1c38c88b10fd22a0c9bb407d89ba07a44e68b61017a4cea03ac1f709ba07a40198b791712278c19d803900e61c7445888b90fd21fdc4358ca30ada031c751814880c72e240789576806707a426e80330036018c03a853b1586427445c886b19463a8c135807280eb00cc26e8cca80c71374109403383e20df426e806100ee2e2418d8707261204640198a8280c3002ca5f405f80162a5202dc01b00b619143248acc80b718f471b821d0036337c04286511e46296a02bc67f0035013604881be80871a6ca3c404187c6006a01fc001033900ee55888d726e639ba019d0a5281100be332813107ae488c1fc85cb0c52125a007c33503ca003c60a401394820e0a007c33503ca003c5ea87651585003e19a8017001e18f471f833503ca335a007c33503ca158c5ea400b809a002c0b2800e8017003c0b3800b0d863a0401780131cf500be007810f08be39e4016c4410035004e007800b0d8610d4073801a801f1b84009800f0afe00ba007c01300161afc02b802d0dbe1b6c0198b19056a00bc239869d0d8618f400786fd0e8a1b8401d95130b6a11ac1ee848d07f60b1495980630112291461c8a488077003c00586bf09720d2a017c00f00161afc25c83948027003c017857503a6002c009402f8082010c019804100ae00b436f86db1632003c00586bf09720c1c005805700b600cc031802d085600ec72f8e231bf20b3c01f92bb052a00ba01dc00b0cda003c0e980410d7e27a417684b900b603b4697803300c6015c215800f00be00ec1e48060807700ec01f8d3480c3128c03e8769102a11ec2ab847c80bf00cc03180570856002c7318e271bfa354c167803f05424aea02dc041001e074c04a802d00ae10ac36f8d0d1a22128c1e4805b0cda1a340bd80e31859016e019802d00ae1b7c36d8b19001e002c35f84b9060d010e95484928083003c0e9800b0dfa1d143708041008608e47df82c5228e06a40c5404380161d1467982c1005d0106020874500ae00b436f86db00662c640078693009a02dc0e9800b00860b0402d802f1bcd016e00781d300c2016c02f4061807a00ec01f8d35249a35a202dc00b0e8a0b0402b842b0916022402d925a80bf00cc03180570856387470782d11bbe00fc14b92ba80871d1400586fd0dc2018411c8fbf256602bc0c591468083019402b802d0dbe1b6c0198b19001e1a4c02680b703a605bc215804101da11ac02f80431c46387424e82d10346001c0e081571b29010e019805708561bf436d86e30df6098c167848b109a0a543b887e3060a0e9402188e7002d017e02b802d08d61b7c36d80331632003c349804d016e10ac0058e5f1cb638e4709849d05aa068c72b81c102ae366a020c03d008200ec6bf924d1a95013600586be806700b402b842b00161d1436186bf0cbe09f47dc91c9058200bc6798de71bf203b46f18deb00ca1274166834d069236446f881c1034500be37e80f0805b015c00586fd0e8a00bc026865f0d7e00b413e91c919e60b04078402d80161afc019800f096a073402f82f30059017e066800f039a00bc005957f03ee254a026c00b0d8500ce02b800b08ae1b0a017c05700161b0c22b845b0cbe03b435f8033001e12d421586fd0df61bfc040815f2a4600bc1d0804d00c601f43b9882b00be28a400580ed00ae10ac026806300fa1dcc41586bf0b5a34e46d68e271e2e373c74b405f80ae10aca638ecc8067003c25a800b03ae1b0c35f808102be00bc019814700be01d4066405f9b9e033202bc0570036113402b801b00161b0c35f8435088234340878d0880af015c0538d0d0036017c2168d0880bf015c02f86fd0df61a843358d1e80bf1bf437f805700be33e400586fd0e8a33cc16480f080bf180c37e86ff001633fc007805b091a1b0c35f84091a2212e4358861d013e126c1d08cf719e6071c0dc8d2e80af029c0908ebd0dfe1bec2aa85b5001f017c007800b0d86020c05280ed016636c422d84611b52015c6d240b382a6003c0a88e80814b017c00780a48107017c007800b0d7e1b0c5c38083014b33ac0a98d148107006c0f98153087236a2034c61b0cd5017e007800b0d7e1b0c31e86fd0df6017c8ea82391f7e0e8413e8295010201a40418aab01660314354866b0856029437d86fd19421bfc62f821d00163d2450d811f051a339c6b98d6b07ca122a052c00b0d7e1aac35486df1f261d1437d86e103de271c898857902f60ad405240c58df61bf46508ca90cee2ef2059c6fd19461a7437f8b010ac2061c63080d7143a002c3a286e1116222dc42287f710b632ac73280b301a5020e005808280d3002c36186bf0dfa017c1d080810472)))) (q (q (ReplayFast.packedGroup 6 0x22c4580873d00321ff43f480f5009205042b0818711621fa402892650232021443d801900621cfc00e841f01a61c4c66e4051803a03d42b08085030e22c443d87e90ffa0064018873f2866012424180930036176438b892f18d62eec0288bd7011e1d5a028c4e10e721c4c038880301a501260458126806300c400c8ed2806300642b08187116200c4402869717b500c62b0818711620a642b0818711621fa492a822900322b2a00ec0190126006c2b0818711621fa4457807323ea007492a8031009203dc2f09448809300742b0818711621fa492a8229155500c62b0818711621fa400e925504521ff407a808b00e600644578585006203dc2b0818711621ff43f480f501162872018c0730b0a16f44d3401d806208a407a8561010a061c4588019003a47d40288a710d2e0122028c0730b0a265a024c1cb0ac100c62b08085030e22c400c887b24c62f6a00ec381015e0074a6d849700620f747f3821d06110076057887b023218e424b83dd22fa049a00cc0190ac202140c388b1043a0c241ee80f50186020a00cc0490126176438b80a9003a006405886c280331c5c07a80930152012400e85d9050e027c31f8487090a035440180ad091a006200ec7170bb203d404980c10ac2045439b8e4d003a2c2caa585d105660a1c24293631acd007607a856101260c4c00d8187116202142ec87170cd62e5c0c2805107ba53c400e81b50612052c03985a102c624fc0fd844306561e7426a8aaa8183393415740a980921cdc0498561030e22c4422808501ea176438b80a9062604040608e4d008e062435a83ab057a05ec24b8a6307ba149c0da94fe8183024c00d82f50ac2061c45d88131162211407a801d00e607e41d68bf4803b1cdc243812313f6552c06f801d06a60302054c09301ea176438b86b5056d027e68786c2812704ac007856104b6027c39b80f5027602cc04f813b0126042c2b080f50276024c054809f025e02b4095810f019e01ca097c6bf03c205ea087c00f045204bc54f409f813e04ac0078561030e22c43f4887b010a498c92a83310c71027e095800f0ac2061c458887b1166021407a8229062e050434b917d0fba0f74207810f013d050654d859b134d033e09180ce825f1ccc2b08187025604ba09dc12b001e15840c388b1010a125c1ee81b506122ba454f812f916217642cd895e825715840c388b110f6021407a812b12fe08747a083dd051104ae07a800f0ac2061c45888bb1026211408c8639043a4a8417a81eb03d20eb404b8c01281a2fd2094c09d008d049e1148a70819f033c06fc737045608f4a898e65004e06ec6da912d0dce037c053836682470a1c0ec41158ae203d2024c737009203d2087c497057a0dea07fc0f124a903ee2bc807281ef1c1453e40d389c2477c74c8e5302f20f746aa80d30bd503d60db8aed01ea06dc3f49205149903d645881870ac103bea718b1f165e4fdc4de40ed81c64cbca1e40e990de1f32073c52f1d45038e39f82a5034a1ebc3d8910910220ccc0be83ac81a716e41cf40d18a0a20ca066c01b0aa2509c5318b4701a1031e4d58181099a2aaa062c62b08d6006a05ec00f012d02de039873900f902360c3800c81174954932821d0119002e005808a8167002c69940a780160852052c00b0495027e0058ece8123002c1a8408180160a7a03fc00b06c901c600586a48093002c873404780161d1a007c54728f6003c2a489ed00e248fc09f804680730c745ee400f8092140427883f7247a01fc470821f0a92142437784cb28f627b42478473007201840408561001d0206005839b0b4201cc511903719b632dc83c85e919d23ffa01cc3f7091e27b428085490a12138c75b86ef227a0af4994400f801e00e44f18b7d18922dba02dc00b1b41012600583f70a92513446381270a1204bc37486f30dee012478a84bd13da123c02d8689050e48fca0f8a7709c9016e02488c707ee1524585805a80e30fdca26854913da080c48040498a920fdc463804900b70564272404980160fdc2a489a1247a0fc428486f70de61bbc374824f06825292023c3f709c9008e200801b21fe1e54091400d80661c5c00d8011009206bc011800d00ee077c38f88b10fd2025c02d804700ee176c930807113a219ec13040718d3226f202dc077029a28b2023d4df1162011c5b289c504622b52023c8b10fd20f1a011c01b0066004402481df0e2e172c01182bb000243dc5ce83710736016c4f3905b15ba41aa011c0330046195c02381150e2e01240d7821d003600440ef863d04ca1c6445887e9010201c49d486a313a502069d4814d1395011e00d8033002201240ef80230cae1c5c0d7863d04ca1c6445888450fd20f74023807311ea53fc586822300e34ea45b440478066008c32b85cb13ce17dc1ee89210c7a1c5c02481af0022025c00d81df090e403c2498ad90d72468c124883515ca267c14582a324c1008e0198b9d001600cc6b185cb0e6e1c5c02481af003600440ef89e700461b0c02381b08047516c71b821d1ac60f74011871d00e622c442288f51d5d012601980910102195c02485cb1ce2453c4e185f700361a4403840918066012438b81af01221574a188f7e8123005c01980810cae499c18a4081801600cc89c8717009206bc58191dd1756028404086f30dda1b9c31a855c810338d401940498066) (q (ReplayFast.packedGroup 6 0x345ee406d801a32b2035c00d19a5019e0068c8480c700345754053801a2cf2028c00d1765012600689dc807700345394033801a28e2018c00d143500be0068a9c804b12ec0394019801a338200bc641003500562708072801b005400b81010019005e0178025002e00645448062805f1c5c00a84110019009600a800d0e2e10440c388b10fd200ec00c806700322f5200ac00d005e172c1eb802f002a00040178011005e005415d803b00361944006802f0142005ca6188b1108a077c04b8d6307ba172c0128c730076006c328800d005e028400b94c31176204c45c886b116221140ef809711e2005409b80fd0b96358c4f383dd0e6e1c5c01294170aaa2fd48449075040a0dc4048927907524fdc7e482fd05ee071424f8515035500be017800d00c20052017c019005e02140188a3318f6040c06b4031805e061c45887e9010a005c00c871719ae2f5465192650232003c729801b0cd61094299840d20d605a4844402f80320222013d1a30f2204f2012cab509f601cc2658026802b003439b8015008e07dc1c14015804a00540354029942a047c62d4025802a009400c8b24804b005411c800f011a22c43f48717002e19ac3508019001a00ec111948d06660464729800f003608645e89005081a2ee200ac0150076088c018818711621fa4008875f24aa00bc00d8025117221ac0288bbf01ce01ca00ac011009200342e5801707ae530c45c886b0052100400a80ee80531c5c4b284f8802f00cc00b8019001a04fc014403380660c94029800c80bb2f0408f894280a71ad458586a9286e1afa019c00d027e003400187370e2602044c186b50019005e082800d806601d4006818711621fa400b8133006501161fe8e9100ba2ab200bc045001b005c01982bb001a00c488283d6808b005c019818711621fa4037809700761c5c022948d044609440a182bb030e22c404b802f00a6006a022c033002e0aec0c388b10fd201bc04b80770e2e01b4017801b12ca09843988053100a495410e938d161a50b4022405380a62012036c7170285005e019806d011600ec0478001033a01bc0458017179e277c3518bb4802f00cc01d806d0116023c0008017030e22ec40988b10fd2024ca1693c917e9024e019803b00da022c0478001002e061c45887e924aa08742fd85b9271a4994457824d141e02ac50e408f802e061c45887e9005e006c0478053291a26f445887e9285a2c32029c07700a6089457186991761023e00b818711621fa4099408b806601d63048717035e4f3403a8131240e39cc5d585cf259e00da03ac1db006501b600b871700de00cc01d806d035e02f40c388b10fd20954402855f00e901b600b8187116201b4769880480db00cc0378017030e22c43f488b3012e157408c8209053601b403940758da21cc4a238b2880df0044019406d8066014600784e11cfe10043488022806700640288a3300ea01b403b803b0032022c0198239030e22c43f4808f012601cc0378b2509c215fc11183330272066c0cc848d1ee901be036808b0066061c4598019183e01ba049c1871166006460f858500df01bc3ee408f811600cc0c388b100da023c039801900de099a047c051090601d4270808b0066061c458805100da006438b808f19b22c941188cca811f490404a8d9900e219ac671408b801e01d60368051007601d40c388b10fd2026400c80770116035c4db948d13b1022e00c88b10fd22c1ca468bac80eb01b402880770132006412287191166307c5198cd9164a31ec34c858b0fb901b60288077003228cc0368c7b0132035a036c051007601b404c854500ea151489e8e8302ca1e0a03ac0191466336403b837d002e2f5404c8ca30e3e423c45888af02321fdc74f850b00e638ec12a84cb02ea15bc33980f680db026400c8a3300d6006465180771996003c00d8cd90e3e22c43fe87e90f5a16244be8295036616344f185910b2612fc781826b17aa05bc60a8227063a068410d817680d70064109405183d601440f48099003201dc5ea820b1829014600c803b00a2025c0368017030e22c4035827a80db014404b801900ea022c0c38255116201b43f480fe8117006403b806280a30064028800f0051014600c803b030e22c445987e9024a014425d80730536019c036405180a2061a035c06b00db2f4c34c8ae680d7061c45887e90032019ea468b2480a3006401d805100ce3052028c01900a22b9a033c01919b20aa4592405191621fa400c929d291a2e62024c085006100ee0288067009200340c388b10fd229d492a821d0075012626b804913561a8c54f406780ce135c007806b00da0214558821d1d6501b638f88b10fd2084492a406b8092265c3518a6680cf012429d801b0212012429b8a9e80a30064561404980322b0c0088aba806300bc006401d9d3201ca00cc0190126006c2b08187115e213c45888910fd221ec04280f5052a0074018873f07be50cc10e822f009216f48be83dd0b7e01440458e99023a4d6404c811908e60cbc365832100da019c0358525124d022e02880490ac2061c458889100621cfc2de80f5010a50cc10e887b22fa0f742df809300364ee411783df0fd20a544eb89250e461122028c0490ac2061c4588031010a21ec8be83dd0126006c9dc8b01003a1fa493281191d322a7a024c0310ac2021439f9433030e) (ReplayFast.packedGroup 6 0x1ac4057811b0191009618582bd15ad0076000800f0a8a138c2db8d0714c6004c060802302b60594a0481230efe0f64353849301662462009ce4d00ee00042a28003017a004c00c80350b6e07d4489811907b25022009c00101ae000c0028ad30026020a001c1eb006e025400080bd00de00e403580030032013400e8076800707ac01c806f012a04040358001001e02f403b80ad0d36010c92a85810fda000c4218025017900de0028074804700ec011803700020404061403b83d6008a01bc06f0002003c18e80bd00ee08b401b80191ba203dc3d240378152001403a80bd00ee08b492a87ed0b322c2c1198080804b02bc35090ba8047008c000800f0e66023c09580a8804700940118071017a043403b40238046009605e8001001e049a011c001001e02f403780a9010219dc35a8018803b010c0678b92801711cc11d80dc800b07dc002400380060032002c037001600045d180bd0d36001400c954b00be11cc06e807100da04545364005800200140058ba3015a02f40078023003a01aa011c08101fa4dfa00ec00100e21604012400d802a037402780dd0075002e005800d0002100402391dd003a011434880230001011e006875900010076000800d1cde0124000800d0022011c2fb801d022a19948a78425043a182403893a508e639fc34884cb0ad62184884805306d2015a024c001001a011c304855c808f003464c80008077005407d400d817a02bc00084ed001a190c06986a0801b00ec0008005001900ee01d8001000a003c05780bd0b7602b42f688830fe208e433580af13aa401407793a9011500ee000800506d2003c33586a101610006040803b0016000411180768003011c04b800115fa01ba01dc04700de00ec033809700021cd4403884b00da43cc294806a808f000402387f100de1cd43a081eb00e1011e00880bd00de4814040403b80ce00ec02383dd1e81011e01d83dd0002011c02481eb0002025c0344049802218246b1804a808f02542c383dd008e00e49134047843a02b430486008077019c04a8071000200ec3ee8847008e01244428088808f0004023403b800200ec023c0d9025d00ee04a8071000201245e787dd0022442405e8333045200ea006c0bd0d3601da000c001017a1a6c03b806f000202f434b80190e6e1cec35a8047015e024c0368067063a13345a5942c8003000400c8699001a076c03b400d80ce0044035801100da1cfc2948067099a0034019811f11c601ba01bc00b00ed00c608a823f210d00060338001002210446eb8c1d0b9600dc0448031020e02ec06e83dd274a17fa01bc73f099a003406c811311c6018c111803a801b0034017c4fd23c20822000c5cb11e2076c00880011bae041487b84eb0bf630742aa80af07ba087401780ff21120284077809a805f076c01d8085005e172c973942d020e1f9c06e921b0d2609d41438e2902de035406f80d1006d04260848fa0826703f41c9413181ba037a095c0dd2a950366095806680a303d479440498092047c02840d581aa036406f412f80e2473a084cef302123e8a095c11f0065049e07e808080a7014c196412580122b0a091c0150a15047608e801701fe296208eca5b01fa2e1208ac06b0b1e01b2039c0dd00e5006e216801a821f12fc00d410b886a006a084c4330035040e222801a81ff192400d40fd8c9e006a07bc431003503d6226801a81df103400d40e78a5e006a072c557032101ce2be807281bf15fc03940dd890e01ca06cc48900e50356273807281a313a403940c78e7201ca05fc70b2231027e1e780d0812300241ed4071813e031c2a280d500e648bc39c91df01ae02fc270807103ee003c271894f21c6006c0ac809081af15141f840bf818e003c00d80bf015e027c06b80bd00ee01b409a869d01b1035e008809e817f02fc03980d58b0a00ca05fc0af013e031c08d800f017e062405480c98032006c0578011075602f495b869d0d7210fc1bd8886818f019c2c58032817f03744f840918736024413f409f80d61624019409b81120c740188c1d048d026654f80c714c101a65e793fd15f901860a5801a80a70c7418d8052806b08b434b93c727420f743f684971086166404d9263055a18f49cf400b83ee002c0138311057600d40348060806b0014005837d06220aec064803514be1afc65286c280d300140058554804f0df415d80270571018635f86c300d20312002c26b000a07dc2d0809906fa44f41b48e86800b07dc135807300160df418882bb00c21afc36182f3167619ac357804724a600148cd917723461692030c0bf06fa056c0b482008017002c030801880170df400580d701ba0c4499486bf09720c8c18882bb017a1b0c31e8b35001e035405785bd0e62046c04f80390f69035e18886bf01aa19b418382bb01aa0df418886bf0cda40ec2b483a10556011a06ac65f28c9034e007802e818700fc00c80bd018601bc026c697063a0134035821d15fa3744067c58107ba4e6c03940c383d201d2006c00d145502f60068cda8073003401c40b1801a0392025c00d009502be0068cde815b00340c740a9801a1ab2050c00d143d027e0068c66813300344e34095801a2952049c00d119502460069036811f0034a35408d801a2632045c00d16e102260068bbc810b00344d44081801a2b3203bc00d165501d60068c1a80df))) (q (ReplayFast.packedGroup 6 0x2c00d804d00220064016810b00a203e4a8d8087126a417a00cc019007e00ea00cc0030016013431e8021000a335c01d86e700862e2c7218cdd2822006401e805b00e90086002802102d601e412c8043007501e60028021800e090c01080050006002c026803b00862dcc5c480ef04521afc5c388691fe90086002904d0016014200dc0110016013401086bf170e419c028801b17be4182010c04d0016014407c951b010e4184010801b16a10146040807900f601448334081810200b407a8f26810341840818f2c80f3042c0908f2c80ef017c1ae4075a0aa042c82b407380e603d40858f3480e73cdc090907a805f163c0174071807e014a000c0cd0001008e0118adc80df078c000406d828a0002035c0232a0501a64fc800080cf008c4e44063804623b2030c0231b25017e01194d080bb008c231405b804613ba02bc023211901560118cec80a74484000404fa21a0002026c72d0001012e1b680008093154c00040478a9a0002022c5510001010e3888000807f1c3c000403d80460e6a01dc729000100de2a18000806b04b4000401d8bca0072015c0271411007e013899a802b009c4e24013892e0154ab4400ba7c20002004c54b000100165748001001226ac00f8a9f000a0054a424005800200244d5801f153e52143748001003e2a7c7128001003e2a7c2a58aab000a2aec2c7823f0b02002c52680e720e60db4530831b00860492004c0010016007c54f8aab000a2aec2a5802b0232048c285823f0b1e1ba437786f700121e6489080f104720294009402b8046007c54f8a7f000a2aec0058a4d0b12038c076942b0e660c5c0cf801502de04c2005c005157600ac00f8a9f15562434000854b001e0fc407385d7050e002c349402b8002007c54f802b0c1a26aa015c02300022b2c0048ac30d2e0c5c00f8a9f000a2aec53f88bd225e540a00fc01f023e001455d8aab11c629d200fcaab1356001455d84cd0a52000c5748ac3006a001455d858723961f741ee91091e8203c492a8a74800b000400f8551000a125c3cc848f23463b5c062401f800224341364005800248641ee800503d60262002c001004629fc90c8a61001e07ac2008aab005626ac5618a750736540c00f8119013e47dc44f800502de05d434b80df01ba2b2a00fc0012812048c53184cb0b0a05d4072849506f23f5c28b8fae800b00040fa800f121a035c00f80870aa21fb442180370b0a005428483dd000a17cc8be85eb27aa2b2c2dc80dd050e1a4a01bc00103ea003c48680d7003e021c2a880cd0fda210c88483dd04de001631e8004806b000434d8697149a1efc565402f80020024665802f01fa2aea017c0010012332c017803507ba152c89787990a122aec5c18ccd099609da01ac001005e326c0048ccb0a9644bc3cc8abb170633340da949101de090c4438614805f00040048ccb18e601045e78abb0002002466585210cee33340a28cd0805345441ea40278002008c5fa802716d20c6c54f800918f608a48cf87ea804f2a7c0008027243231ca013c00118c200a4073802706da00249db93b50c7a00bc9fb887110e61fa442980e718f608a4902832d175e03bc955402f800200242c6858f18f6281464180dd00e603ec8518d9c805302d400040278002486404b402380020dbc0008027004607dc04b80db0a4e00a401a803718e613340174035805200d401381e9007626aca168a748077009c0118a9e806b00040f48027004607dc04b948b0fde212c0018a9f0002036c2938034805300040138023291607a406d8527133a2a4453480bb0082000c55240278002002400081f7291600940f48023007a009c1b59465007e00ec07f811d194e28bc63a85dd1989009e000803d291600940f480db0a4e008c0138045007e011c1ee9151135a3fd42ac8f99005203bc517828d18e9011e00080272916036c0b38046807f07dc0118183007e0832023c0471fe500fe011805c804f0004011948b03d208e47df8cf90742009c7a480f31506042201ec001291600940f48023074a03f4114803b007e012411c8fbf19f20df401383111e923e847938937208a00f403c800680930004114948b01fa00ec01f802500463fcc8a889ad28263fd40908f0700aa468c53d403f8002522c06d83dd007e059c023c1031e0d01160128160807f0004a4582390742009c07980568077519411c8ff8807301040de4029804600a201bc1f703d2008c3e04035a1e64c7402089a280670c7418d8b3e806301048f14025a9260002011c111000100762f192c28033000432e84268027400c085900680231e64000400d8cd20002002c0010e4a1c3c0304003801200060028003007e0002002c00d000600049f580c7000a024402d400d800600040078011174601b411f811500d62e5c05480e720d205a40184003800601b4019800100260034007806b00de039c074400d812a000400a80050026000c05e8075006601ac037800d117a20bc34b816f02620062006c00100da003c009806b01ce000c002806f0066023403a801d052a025403880bd07160e2400680190d2e2bf48aa911104521644087818c801b004c0018005000234b4006401d812a000c05e8001002a01c42f880768027004c000800f0a8a07d42db801d00462bc40128128804700042a28a6303ea003c00980c11c9a008c48c86bf01c2) (q (ReplayFast.packedGroup 5 0x7fc66e8101164d00060008c7e801f003c51980150002003c015811f0b16001c0088b892a221fbc42584fd099a328a008c5270022335a007c00f0002001c00a8216801f0044022800100da025c0078021295e1a5c099801e801f000404b80110a4e01b4020800f0026005c4d3811f003a016200bc0010082025c00885270e621a5c02c8ad12395004e00080971daa269c75a831b002a2972007c0010082025c07e81c9140a28da003c003001e004c00381eb1465003e00980071466001c6658001000e31ec00785291945003e000800718f6005400780b7171206b418d8119020200043858c7b099e1ccc04b8cd90b821f6490888631845004e0008195004e047c0028007000600545c4870b048601740fe400f802a0014003800301e22e249d487e70fe6017405f4007800e003c00b801300022c346918bb4802f000454f4013800200140808bb50c8619dc6414007802a001c08f801313a60014321801300662cfc2918903171a1a6c0808ae0800f001400980170452001c19987e70fde212c00c801516e500662dd84cd015613f4293804f00862cfa00bc2290171004e00285bb0c8608a400d8277099a134426982430452190c385831b0b760f94279935704e618e43f380650f8e1fd44438271017e0d0c1a2823708ba185407591c50382081c2558252801f000401840098002329c1269306800f03f401c4001802a001c00085ad00c6002c007802301ce00240098029024608fc01790868003001c03380370032001c03380370016016c001805d002e16ec031870900d6004c000822902460f7400d85ef09aa21e4a6a8b3e800f00f4004800b003200a400380728043009c506401b822e4ea200cc01320e1001e0b28006802b012c003401382b6001a005c00702d20042003c0250026002c04e80070032006c00a937b06b9006e19286f70086029ca7383028033001c021836306c20bbc02f400b800e002c0aa80492346010c00c83610de201a406582fe8033015400580490f450056003800b02a601da009c1530015001e012800b00920054009809d000601f411c803d1f72001c02b8427003201ac0104019972a0062003c007007a027400a8f1d00d6410c7f882cf10ea01fc7c240138016002402480032346004a00ac00b0012005200cc03d00310056001801b012e009401d803f000a00540168031804e283a016c00b0a4e0c6c0269307006200b2026cca701fe00e46514015823a005201fc03b004a00fc00280070dea090c10b403f8036018412c403b8092002a016cb7d2786324a00ac015000a2e241498038804341540908f24803701140054019800e2aa4051805a8017) (ReplayFast.packedGroup 2 0x140388007000200146668047001a38ca000c001000a000c003807119ad0006002800700020054024806f17150006002800d006a0014003800100a61b9400580088003001400380710001002e000858700fa2c9c34d822d15fa2f62002c0030016001c000800f000e005466b8b8b000a010418d80fd0a46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41529 : (runProg 6 (evenMask 217) (s41529,get4 s41529 0) p41529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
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
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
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
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41529 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7548,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R (R Z5001 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1755 102),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2612 u118 118),Z6386,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R Z166 u12 12),Z3782,Z7799,(R Z166 u12 12)⟩,⟨Z1049,(R Z5128 u84 84),Z1049,Z1049⟩,⟨(R u102 Z1900 102),Z5784,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2741,(R Z6554 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u1 Z392 1),(R Z4172 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u56 56),(R Z5268 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2162 u58 58),Z5988,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3018,(R Z6769 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z623,(R (R Z4691 u63 63) u127 127),Z623,Z623⟩,⟨(R u126 Z1546 126),Z5492,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2351 62),Z6142,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3384,Z6978,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7596 u28 28),(R u65 Z23 65)⟩,⟨(R u26 Z873 26),Z5030,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1813 u107 107),Z5666,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2649,Z6418,Z2649,Z2649⟩⟩,⟨⟨(R Z270 u38 38),Z3830,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1088,(R (R Z5157 u84 84) u107 107),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5805 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2848 u56 56),Z6594,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4366 u63 63) u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5298,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2208,Z6024,Z2208,Z2208⟩,⟨Z3107,Z6835,Z3107,Z3107⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4914 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1604 u127 127),(R Z5524 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6196 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3441,(R Z7129 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,Z7686,(R u1 Z39 1)⟩,⟨Z917,(R (R Z5064 u84 84) u107 107),Z917,Z917⟩,⟨(R u40 Z1829 40),Z5689,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2669,Z6460,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z316 7),Z3873,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R Z5181 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R Z5834 u63 63) u127 127),(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R u40 (R Z2051 u38 38) 40) u56 56)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6642,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4478 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1360,Z5431,Z1360,Z1360⟩,⟨Z2279,Z6058,Z2279,Z2279⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6860,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4953,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5560 u93 93),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6240,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,(R Z7253 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3737,(R Z7744 u28 28),(R u65 Z71 65)⟩,⟨Z974,(R (R (R Z5101 u63 63) u84 84) u127 127),Z974,Z974⟩,⟨Z1858,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1858,Z1858⟩,⟨Z2700,Z6508,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z333 71),(R Z4088 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R (R Z5221 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),(R (R Z5871 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2952 121),Z6700,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4599 u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1390,Z5467,Z1390,Z1390⟩,⟨Z2304,Z6102,Z2304,Z2304⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4979,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1720,(R Z5589 u107 107),Z1720,Z1720⟩,⟨Z2567,Z6352,Z2567,Z2567⟩,⟨Z3547,(R Z7502 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3613,Z7562,(R u1 Z10 1)⟩,⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R Z5631 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2623,Z6396,Z2623,Z2623⟩⟩,⟨⟨Z194,Z3789,Z7828,Z194⟩,⟨Z1062,(R Z5132 u84 84),Z1062,Z1062⟩,⟨Z1914,(R Z5790 u107 107),Z1914,Z1914⟩,⟨Z2761,(R Z6562 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5273,Z1210,Z1210⟩,⟨(R Z2183 u110 110),Z5998,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3032 57),Z6799,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z638,(R (R Z4719 u63 63) u127 127),Z638,Z638⟩,⟨Z1555,(R (R Z5498 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u62 Z2364 62),Z6160,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z6997 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,Z7616,(R u65 Z27 65)⟩,⟨(R u26 Z879 26),Z5037,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1817 u107 107),(R Z5672 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,Z6428,Z2656,Z2656⟩⟩,⟨⟨(R u102 Z289 102),Z3840,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1098 u30 30),(R (R Z5163 u84 84) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),(R Z5812 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2852 120),Z6602,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z473,(R (R Z4386 u93 93) u107 107),Z473,Z473⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5309 u63 63) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2243,Z6031,Z2243,Z2243⟩,⟨(R Z3120 u128 128),(R Z6841 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4919 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6206,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3447,Z7154,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R Z7691 u28 28),(R u1 Z43 1)⟩,⟨Z941,(R Z5069 u84 84),Z941,Z941⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨Z2676,Z6472,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z320 71),Z3877,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R Z5188 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5841,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R u57 Z2940 57),Z6650,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4510 u63 63) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1372,Z5438,Z1372,Z1372⟩,⟨(R u76 Z2283 76),Z6068,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3317,Z6866,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4958,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),(R Z5567 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z6254 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3512,Z7288,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R Z7751 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,(R (R (R Z5106 u84 84) u93 93) u107 107),Z982,Z982⟩,⟨(R Z1865 u104 104),(R (R Z5767 u63 63) u127 127),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2709 120),Z6520,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4131 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1167 71),(R Z5231 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z5960,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6712,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u76 Z1426 76),(R (R Z5472 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2313,Z6114,Z2313,Z2313⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4984,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1735 u38 38),(R Z5608 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2579,Z6360,Z2579,Z2579⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7584,(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5021 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5637 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2634,Z6404,Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u93 93),(R (R Z5148 u84 84) u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2769 u118 118),Z6572,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1223 120),(R Z5280 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2188 u110 110),Z6006,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z3048 121),Z6811,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4731 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1564,(R Z5509 u93 93),Z1564,Z1564⟩,⟨Z2406,Z6178,Z2406,Z2406⟩,⟨Z3417,Z7024,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7643 u28 28),(R u65 Z31 65)⟩,⟨Z887,Z5043,Z887,Z887⟩,⟨Z1821,(R Z5678 u107 107),Z1821,Z1821⟩,⟨Z2660,Z6440,Z2660,Z2660⟩⟩,⟨⟨Z294,Z3859,Z294,Z294⟩,⟨Z1104,(R Z5170 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2858 120),Z6620,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z484,(R (R (R Z4418 u63 63) u93 93) u127 127),Z484,Z484⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5422 u93 93) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2248,Z6038,Z2248,Z2248⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6846 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 Z689 80),Z4925,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,(R Z5547 u93 93),Z1637,Z1637⟩,⟨(R u40 Z2465 40),Z6218,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3456,(R Z7205 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7714,(R u65 Z63 65)⟩,⟨Z961,(R Z5090 u84 84),Z961,Z961⟩,⟨Z1838,(R (R Z5701 u63 63) u127 127),Z1838,Z1838⟩,⟨Z2686,Z6488,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z325 71),(R Z3903 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5209,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2091 57),(R (R Z5849 u63 63) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2944 57),Z6666,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4556 u107 107),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1377,Z5447,Z1377,Z1377⟩,⟨(R u76 Z2287 76),Z6076,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3322,Z6879,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),Z4962,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5572 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z6268,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3521,(R Z7355 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3759,(R Z7758 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z992 u28 28),(R (R Z5111 u84 84) u93 93),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1870 u104 104),Z5772,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2723,Z6528,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4154 u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z5968,Z2141,Z2141⟩,⟨(R u121 Z2960 121),Z6727,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z603,(R (R Z4646 u63 63) u127 127),Z603,Z603⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5479 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,Z6124,Z2332,Z2332⟩,⟨Z3357,Z6899,Z3357,Z3357⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4990 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u102 Z1743 102),Z5612,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2585 u58 58),Z6366,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,(R Z7522 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R Z7591 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5025 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R Z5649 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2643,(R Z6411 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3821,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5152 u84 84),Z1079,Z1079⟩,⟨Z1977,(R Z5800 u107 107),Z1977,Z1977⟩,⟨(R u62 Z2781 62),Z6580,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1235,Z5292,Z1235,Z1235⟩,⟨Z2197,Z6016,Z2197,Z2197⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6819 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z659,(R Z4909 u84 84),Z659,Z659⟩,⟨(R Z1600 u93 93),(R Z5515 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2425 u63 63),Z6188,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3425,(R Z7085 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7663,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5056 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1825 40),Z5683,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2664,Z6450,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1113,(R Z5176 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R (R Z5827 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2911 120),Z6630,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z515 u12 12),Z4442,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1353,(R Z5426 u93 93),Z1353,Z1353⟩,⟨Z2256,Z6050,Z2256,Z2256⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6853,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z705,Z4932,Z705,Z705⟩,⟨(R u80 Z1644 80),(R (R Z5553 u93 93) u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2507,Z6228,Z2507,Z2507⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R Z7738 u28 28),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5096 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,(R Z5754 u107 107),Z1848,Z1848⟩,⟨Z2694,(R Z6496 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z329 71),(R Z4050 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5215,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R (R Z5859 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6690,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4590 u107 107),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1385,(R (R Z5453 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2297,Z6092,Z2297,Z2297⟩,⟨Z3326,Z6885,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),(R Z4973 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6284,Z2560,Z2560⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3775,Z7773,(R Z162 u12 12)⟩,⟨Z1038,(R Z5119 u84 84),Z1038,Z1038⟩,⟨(R Z1894 u38 38),Z5777,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2732,(R Z6538 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z366 71),(R Z4166 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1193,Z5251,Z1193,Z1193⟩,⟨Z2154,Z5980,Z2154,Z2154⟩,⟨(R u121 Z2964 121),Z6746,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z615,(R (R Z4670 u63 63) u127 127),Z615,Z615⟩,⟨(R Z1470 u30 30),Z5486,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2342 u110 110),(R Z6132 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩,⟨⟨(R u80 Z804 80),Z4996,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u102 Z1750 102),(R Z5618 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2607 u118 118),Z6374,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3579,(R Z7529 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3609,Z7549,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5012 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1756 102),Z5626,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩⟩,⟨⟨(R u76 Z182 76),Z3783,Z7801,(R u76 Z182 76)⟩,⟨Z1050,(R (R Z5129 u84 84) u107 107),Z1050,Z1050⟩,⟨(R u102 Z1902 102),(R (R Z5785 u63 63) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2743,(R Z6556 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z396 1),(R Z4176 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1206 u56 56),Z5269,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2164,(R Z5990 u28 28),Z2164,Z2164⟩,⟨(R u57 Z3020 57),Z6772,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,(R (R Z4706 u63 63) u127 127),Z625,Z625⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5493 u63 63) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 Z2354 62),Z6144,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3385,Z6988,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3644,Z7602,(R u65 Z24 65)⟩,⟨(R u26 Z875 26),Z5034,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1814,Z5667,Z1814,Z1814⟩,⟨Z2651,Z6422,Z2651,Z2651⟩⟩,⟨⟨(R Z272 u38 38),Z3833,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1089,(R (R Z5158 u84 84) u107 107),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6596,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4367 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),Z5301,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6026,Z2210,Z2210⟩,⟨Z3117,Z6836,Z3117,Z3117⟩⟩,⟨⟨(R Z677 u30 30),(R Z4915 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5525 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2449 u107 107),Z6200,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3443,(R Z7130 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R Z7688 u28 28),(R u1 Z40 1)⟩,⟨Z926,(R Z5066 u84 84),Z926,Z926⟩,⟨(R u40 Z1830 40),Z5691,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2670,Z6464,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z317 7),Z3874,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z5837 u63 63) u127 127),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6644,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4486,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,Z6060,Z2280,Z2280⟩,⟨(R u126 Z3199 126),Z6861,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4954,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5562 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),Z6244,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3505,(R Z7254 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7746 u28 28),Z88⟩,⟨Z976,(R (R Z5102 u84 84) u93 93),Z976,Z976⟩,⟨Z1859,Z5761,Z1859,Z1859⟩,⟨(R u120 Z2703 120),Z6510,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z334,(R (R Z4118 u63 63) u127 127),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5225 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2953 121),Z6702,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4600 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1391,Z5468,Z1391,Z1391⟩,⟨Z2306,Z6104,Z2306,Z2306⟩,⟨Z3337,(R Z6891 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z4981,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1726,Z5591,Z1726,Z1726⟩,⟨Z2572,Z6354,Z2572,Z2572⟩,⟨Z3550,Z7503,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7568 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2626,Z6398,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3795,Z7829,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5133 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1923,(R Z5791 u107 107),Z1923,Z1923⟩,⟨Z2764,(R Z6566 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1212 120),Z5275,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2185 u110 110),Z6000,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3033 57),Z6802,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4720 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1556,(R (R Z5502 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u62 Z2367 62),Z6162,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R Z6999 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,Z7627,(R u65 Z28 65)⟩,⟨(R u26 Z881 26),Z5040,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1818,(R Z5673 u107 107),Z1818,Z1818⟩,⟨Z2657,Z6434,Z2657,Z2657⟩⟩,⟨⟨(R u102 Z291 102),Z3841,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2854 120),Z6604,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4392 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u26 Z1296 26),(R (R Z5312 u63 63) u127 127),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2244,Z6032,Z2244,Z2244⟩,⟨Z3121,(R Z6842 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5544 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6208,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3451,Z7156,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R Z7693 u28 28),(R u1 Z44 1)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨(R u40 Z1835 40),(R (R Z5697 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2680,Z6478,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),Z3878,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1129,Z1129⟩,⟨Z2083,(R (R Z5842 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z6652,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4511 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1373,(R (R Z5442 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u76 Z2284 76),Z6070,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3318,Z6867,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4959,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5568 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z6256 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3515,(R Z7322 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R Z7752 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z983,(R (R Z5107 u84 84) u93 93),Z983,Z983⟩,⟨(R Z1866 u104 104),Z5768,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2716 u84 84),Z6522,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4134 u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z5233 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),Z5962,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1427,(R Z5473 u107 107),Z1427,Z1427⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4985,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1737 u38 38),Z5609,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2581 u58 58),(R Z6362 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7588 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R Z5022 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5639,Z1788,Z1788⟩,⟨Z2635,Z6406,Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u93 93),(R Z5149 u84 84),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5796 u107 107),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R Z2770 u118 118),Z6574,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4250 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2191,Z6008,Z2191,Z2191⟩,⟨(R u121 Z3059 121),Z6814,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4904 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,(R Z5511 u93 93),Z1574,Z1574⟩,⟨Z2408,Z6180,Z2408,Z2408⟩,⟨Z3420,Z7032,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7644 u28 28),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5046 u63 63) u127 127),Z897,Z897⟩,⟨Z1822,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1822,Z1822⟩,⟨Z2661,Z6444,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z302 7),Z3860,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R (R (R Z5171 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R (R Z5822 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,Z6622,Z2863,Z2863⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5423 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,Z6040,Z2250,Z2250⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 Z692 80),Z4927,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1638 80),(R Z5549 u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6222,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3458,Z7208,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,Z7728,(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R Z5092 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1842,(R (R Z5704 u63 63) u127 127),Z1842,Z1842⟩,⟨(R Z2689 u56 56),Z6490,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z3915,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2093 57),(R (R Z5852 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2945 57),Z6668,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4562,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1378,Z5449,Z1378,Z1378⟩,⟨(R u76 Z2288 76),Z6078,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3323,Z6880,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4965 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5573 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),Z6272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R Z7359 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3760,(R Z7763 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z994 u28 28),(R (R Z5113 u84 84) u93 93),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1871,(R (R Z5773 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2725,Z6532,Z2725,Z2725⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4156 u84 84) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1175 71),Z5243,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,Z5974,Z2145,Z2145⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z606,(R (R Z4647 u63 63) u127 127),Z606,Z606⟩,⟨Z1459,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1459,Z1459⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4992,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u102 Z1744 102),Z5613,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2586 u58 58),Z6368,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3572,(R Z7523 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7593 u28 28),(R u65 Z20 65)⟩,⟨Z859,(R Z5027 u107 107),Z859,Z859⟩,⟨Z1794,(R (R Z5652 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2645,(R Z6412 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1080,(R Z5153 u84 84),Z1080,Z1080⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 Z2790 62),Z6586,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4334 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5293,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2198,Z6018,Z2198,Z2198⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6822,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z670,(R Z4911 u84 84),Z670,Z670⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5517 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2427 u63 63),Z6190,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3427,Z7091,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,Z7669,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R Z5058 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1826,Z5685,Z1826,Z1826⟩,⟨Z2665,Z6452,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z308 7),Z3864,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1114,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z5828,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6632,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4466 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1355,(R Z5427 u93 93),Z1355,Z1355⟩,⟨Z2259,Z6052,Z2259,Z2259⟩,⟨(R u62 Z3181 62),Z6854,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1646 80),(R (R Z5555 u93 93) u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2509 57),Z6230,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R Z7238 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3732,(R Z7739 u28 28),(R u65 Z68 65)⟩,⟨Z969,(R Z5097 u84 84),Z969,Z969⟩,⟨Z1852,(R Z5755 u107 107),Z1852,Z1852⟩,⟨Z2695,Z6498,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z330 71),Z4061,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5216,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),(R (R Z5862 u63 63) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2949 121),Z6692,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4594 u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1387,(R Z5464 u107 107),Z1387,Z1387⟩,⟨Z2299,Z6094,Z2299,Z2299⟩,⟨Z3327,Z6887,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z4975 u93 93),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u65 Z1704 65),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2561,Z6288,Z2561,Z2561⟩,⟨Z3534,Z7494,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3776,Z7778,(R Z163 u12 12)⟩,⟨Z1044,(R Z5122 u84 84),Z1044,Z1044⟩,⟨(R Z1895 u38 38),(R (R Z5778 u63 63) u127 127),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2735,(R Z6542 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4167 u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1194,Z5253,Z1194,Z1194⟩,⟨(R Z2157 u58 58),Z5982,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z618,(R (R Z4671 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1472 u30 30),(R (R Z5487 u63 63) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u110 110),Z6134,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3376,(R Z6961 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u80 Z808 80),Z4997,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u102 Z1751 102),(R Z5619 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2608 u118 118),Z6376,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3589,(R Z7530 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3610,Z7550,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),Z5013,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1757 102),Z5627,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2619,Z6392,Z2619,Z2619⟩⟩,⟨⟨(R u76 Z185 76),Z3784,Z7813,(R u76 Z185 76)⟩,⟨Z1053,(R Z5130 u84 84),Z1053,Z1053⟩,⟨(R u102 Z1903 102),(R (R Z5788 u63 63) u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2744,(R Z6558 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z398 1),(R Z4182 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u56 56),Z5270,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,(R Z5992 u28 28),Z2171,Z2171⟩,⟨(R u57 Z3021 57),Z6775,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z629,(R (R Z4707 u63 63) u127 127),Z629,Z629⟩,⟨Z1553,Z5494,Z1553,Z1553⟩,⟨(R u62 Z2358 62),Z6148,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3386,(R Z6992 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7614,(R u65 Z25 65)⟩,⟨Z877,(R (R Z5035 u63 63) u127 127),Z877,Z877⟩,⟨(R Z1815 u107 107),Z5670,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2652,Z6424,Z2652,Z2652⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1092,(R (R Z5159 u84 84) u107 107),Z1092,Z1092⟩,⟨(R u7 Z1992 7),(R Z5809 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6598,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4381 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2213,Z6028,Z2213,Z2213⟩,⟨(R Z3118 u128 128),(R Z6839 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4916 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1606,(R Z5527 u93 93),Z1606,Z1606⟩,⟨(R (R Z2450 u107 107) u127 127),Z6202,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3445,(R Z7135 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨(R u40 Z1831 40),(R (R Z5692 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2674,Z6466,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),Z3875,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z5185 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),Z5838,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,⟨(R u57 Z2938 57),Z6646,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u76 Z525 76),Z4494,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1365 u28 28),Z5436,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),(R Z6062 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3206 126),Z6863,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2524 57),Z6248,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3506,(R Z7255 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3750,(R Z7748 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,(R (R Z5103 u84 84) u93 93),Z977,Z977⟩,⟨Z1860,Z5762,Z1860,Z1860⟩,⟨(R u120 Z2704 120),Z6512,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4119 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5227 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5956,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z6704,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4603 u107 107),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1392,Z5469,Z1392,Z1392⟩,⟨Z2308,Z6106,Z2308,Z2308⟩,⟨Z3339,Z6892,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z794 80),(R Z4982 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1732,Z5592,Z1732,Z1732⟩,⟨Z2573,Z6356,Z2573,Z2573⟩,⟨Z3551,Z7505,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7578 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z5017,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5634,Z1773,Z1773⟩,⟨Z2631,Z6400,Z2631,Z2631⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,Z7830,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z5136 u84 84),Z1072,Z1072⟩,⟨(R u102 Z1957 102),(R Z5792 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2766 u118 118),(R Z6568 u28 28),(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1217 120),(R (R Z5276 u63 63) u127 127),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨(R u57 Z3034 57),Z6803,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R (R Z4729 u63 63) u127 127),Z647,Z647⟩,⟨Z1558,(R (R Z5505 u63 63) u127 127),Z1558,Z1558⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3413,Z7018,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3656,(R Z7633 u28 28),(R u65 Z29 65)⟩,⟨(R u26 Z882 26),(R (R Z5041 u63 63) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u40 Z1819 40),(R Z5674 u107 107),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2658,Z6436,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z292 102),Z3854,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1102 u30 30),(R Z5165 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2855 120),Z6606,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4399 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5419 u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,Z6034,Z2245,Z2245⟩,⟨(R Z3123 u128 128),(R Z6844 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z683,Z4922,Z683,Z683⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5545 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6210,Z2454,Z2454⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7695 u28 28),(R u1 Z45 1)⟩,⟨Z943,(R (R (R Z5072 u63 63) u84 84) u127 127),Z943,Z943⟩,⟨(R u40 Z1836 40),Z5698,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2681,Z6480,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z322 71),Z3879,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),(R (R Z5846 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2942 57),Z6658,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4512 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨Z2285,Z6072,Z2285,Z2285⟩,⟨Z3319,Z6870,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4960,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5570 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z6260,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3517,(R Z7343 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3757,(R Z7753 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,(R (R Z5108 u84 84) u93 93),Z986,Z986⟩,⟨(R Z1867 u104 104),Z5769,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2719,Z6524,Z2719,Z2719⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z4142 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1171 71),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5964,Z2136,Z2136⟩,⟨(R u121 Z2958 121),(R Z6721 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1430 76),(R Z5474 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨(R u80 Z798 80),Z4986,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R Z1738 u38 38),Z5610,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2582 u58 58),(R Z6363 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3568,Z7515,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R Z7589 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,(R (R Z5642 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2637,Z6408,Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5150 u84 84),Z1076,Z1076⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5797 u107 107),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2771,Z6576,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4251 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1228 120),Z5285,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2194,Z6014,Z2194,Z2194⟩,⟨(R (R Z3069 u107 107) u127 127),Z6815,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z652,(R Z4906 u84 84),Z652,Z652⟩,⟨(R Z1578 u63 63),(R Z5513 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2412,Z6182,Z2412,Z2412⟩,⟨Z3422,Z7033,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R Z7645 u28 28),(R u65 Z33 65)⟩,⟨Z909,(R (R Z5050 u63 63) u127 127),Z909,Z909⟩,⟨(R u40 Z1823 40),Z5680,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2662,Z6446,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z303 7),Z3861,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1108,(R Z5172 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z5824,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,Z6626,Z2864,Z2864⟩⟩,⟨⟨Z493,(R (R (R Z4420 u63 63) u93 93) u127 127),Z493,Z493⟩,⟨Z1341,(R Z5424 u93 93),Z1341,Z1341⟩,⟨Z2253,Z6046,Z2253,Z2253⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6849,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z695,(R Z4928 u107 107),Z695,Z695⟩,⟨(R u80 Z1640 80),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2487 80),Z6224,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3477,(R Z7217 u28 28),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R Z7734 u28 28),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5093 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R (R Z5707 u63 63) u127 127),Z1846,Z1846⟩,⟨(R Z2691 u56 56),Z6492,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3919 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5212,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5855,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),Z6670,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4586 u63 63) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R Z2289 u107 107),Z6086,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3324,Z6881,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z748 71),(R Z4966 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z6278,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,(R Z7360 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3762,(R Z7764 u28 28),Z141⟩,⟨Z1023,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1023,Z1023⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,⟨Z2729,(R Z6534 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z363 71),(R Z4162 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z5246 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2149,Z5976,Z2149,Z2149⟩,⟨(R u121 Z2962 121),Z6741,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z609,(R (R Z4648 u63 63) u127 127),Z609,Z609⟩,⟨Z1461,Z5481,Z1461,Z1461⟩,⟨Z2336,Z6128,Z2336,Z2336⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R Z4993 u107 107),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1746,(R (R Z5616 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2589,Z6370,Z2589,Z2589⟩,⟨Z3574,(R Z7524 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R Z7594 u28 28),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z5028 u63 63) u107 107) u127 127),Z864,Z864⟩,⟨Z1797,(R Z5663 u107 107),Z1797,Z1797⟩,⟨Z2646,Z6414,Z2646,Z2646⟩⟩,⟨⟨Z268,Z3824,Z268,Z268⟩,⟨Z1082,(R Z5155 u84 84),Z1082,Z1082⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5802 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2825,Z6590,Z2825,Z2825⟩⟩,⟨⟨(R u26 Z450 26),Z4342,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5296,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2202,Z6020,Z2202,Z2202⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6829 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R Z4912 u84 84) u107 107),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2429,Z6192,Z2429,Z2429⟩,⟨Z3428,(R Z7097 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,Z7676,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5059 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5686 u63 63) u127 127),Z1827,Z1827⟩,⟨Z2666,(R Z6454 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z5178 u84 84),Z1116,Z1116⟩,⟨(R u40 Z2035 40),(R (R Z5831 u63 63) u127 127),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6638,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4467 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z6054,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u62 Z3182 62),Z6856,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4936 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1649 80),(R (R Z5557 u93 93) u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2512 57),Z6232,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7248 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,(R Z7740 u28 28),(R u65 Z69 65)⟩,⟨Z971,(R Z5098 u84 84),Z971,Z971⟩,⟨Z1853,(R Z5757 u107 107),Z1853,Z1853⟩,⟨(R u120 Z2697 120),Z6500,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4083,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5217,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),(R (R Z5865 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2950 121),Z6694,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4596 u107 107),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨Z3328,Z6888,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z787 80),(R Z4977 u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1712,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1712,Z1712⟩,⟨Z2563,Z6292,Z2563,Z2563⟩,⟨Z3545,Z7497,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z164,Z3778,Z7780,Z164⟩,⟨Z1046,(R Z5123 u84 84),Z1046,Z1046⟩,⟨Z1897,Z5781,Z1897,Z1897⟩,⟨Z2738,(R Z6544 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨Z1199,Z5256,Z1199,Z1199⟩,⟨(R Z2159 u58 58),Z5984,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6757,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4689 u63 63) u127 127),Z620,Z620⟩,⟨(R u126 Z1541 126),Z5488,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u110 110),Z6136,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩,⟨⟨Z811,Z4998,Z811,Z811⟩,⟨Z1752,(R Z5621 u107 107),Z1752,Z1752⟩,⟨Z2610,Z6378,Z2610,Z2610⟩,⟨Z3591,Z7532,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3611,Z7561,(R u1 Z7 1)⟩,⟨Z833,Z5014,Z833,Z833⟩,⟨Z1758,Z5628,Z1758,Z1758⟩,⟨Z2620,Z6394,Z2620,Z2620⟩⟩,⟨⟨(R Z190 u84 84),Z3786,Z7827,(R Z190 u84 84)⟩,⟨Z1056,(R Z5131 u84 84),Z1056,Z1056⟩,⟨(R u102 Z1905 102),(R Z5789 u107 107),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2745,(R Z6560 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z415 65),(R Z4184 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1208 u56 56),Z5271,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2177,Z5996,Z2177,Z2177⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z632,(R (R Z4718 u63 63) u127 127),Z632,Z632⟩,⟨Z1554,Z5495,Z1554,Z1554⟩,⟨(R u62 Z2360 62),Z6154,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3388,(R Z6994 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,Z7615,(R u65 Z26 65)⟩,⟨(R u26 Z878 26),Z5036,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1816 u107 107),(R (R Z5671 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2655,Z6426,Z2655,Z2655⟩⟩,⟨⟨(R u102 Z288 102),Z3839,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1095,(R (R Z5160 u84 84) u107 107),Z1095,Z1095⟩,⟨(R u7 Z1993 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u63 63),Z6600,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4385 u93 93) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R Z3119 u128 128),(R Z6840 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4917 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5530 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6204,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3446,Z7141,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R Z7690 u28 28),(R u1 Z42 1)⟩,⟨Z940,(R Z5068 u84 84),Z940,Z940⟩,⟨Z1833,Z5693,Z1833,Z1833⟩,⟨Z2675,Z6468,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),Z3876,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u56 56),Z5839,(R (R u40 (R Z2054 u38 38) 40) u56 56),(R (R u40 (R Z2054 u38 38) 40) u56 56)⟩,⟨(R u57 Z2939 57),Z6648,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4509 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,Z5437,Z1369,Z1369⟩,⟨Z2282,Z6066,Z2282,Z2282⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6865,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4957 u107 107),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1668 1),(R Z5566 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2525 57),Z6252,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3509,Z7274,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3753,(R Z7750 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,(R (R Z5105 u84 84) u93 93),Z980,Z980⟩,⟨Z1864,Z5766,Z1864,Z1864⟩,⟨Z2706,Z6518,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z337 7),(R Z4122 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5229 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z5958,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4614 u107 107),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1393,Z5471,Z1393,Z1393⟩,⟨Z2310,Z6108,Z2310,Z2310⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4983,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1734 u38 38),(R (R Z5597 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨Z3563,Z7508,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,Z7581,(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z5020 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z5636,Z1782,Z1782⟩,⟨Z2632,Z6402,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,Z7849,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u93 93),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5794 u107 107),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R Z2767 u118 118),Z6570,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z4195,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5279 u107 107),Z1222,Z1222⟩,⟨(R Z2187 u110 110),Z6004,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6808 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4730 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1559,(R (R Z5508 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2402,Z6172,Z2402,Z2402⟩,⟨Z3415,Z7019,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7639,(R u65 Z30 65)⟩,⟨(R u26 Z884 26),Z5042,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1820,(R Z5676 u107 107),Z1820,Z1820⟩,⟨Z2659,Z6438,Z2659,Z2659⟩⟩,⟨⟨(R u102 Z293 102),Z3858,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1103,(R Z5166 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5817,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u120 Z2857 120),Z6614,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4408 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5421 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,Z6036,Z2247,Z2247⟩,⟨Z3124,(R Z6845 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z686,(R Z4923 u93 93),Z686,Z686⟩,⟨(R u80 Z1635 80),(R Z5546 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u40 Z2459 40),Z6212,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7696 u28 28),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5088 u84 84) u93 93),Z958,Z958⟩,⟨(R u40 Z1837 40),Z5700,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2682,Z6484,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R Z5208 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5848,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2943 57),Z6664,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4554 u107 107),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1376,(R Z5445 u107 107),Z1376,Z1376⟩,⟨(R u76 Z2286 76),Z6074,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3321,Z6878,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),Z4961,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z6264,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3519,(R Z7353 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3758,(R Z7757 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R (R Z5109 u84 84) u93 93),Z989,Z989⟩,⟨(R Z1869 u104 104),Z5770,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2722,Z6526,Z2722,Z2722⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4150 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1172 71),Z5237,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨(R u121 Z2959 121),Z6724,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,(R (R Z4645 u63 63) u127 127),Z599,Z599⟩,⟨(R u76 Z1439 76),(R Z5475 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2320,Z6122,Z2320,Z2320⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R u80 Z799 80),Z4987,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1740,Z5611,Z1740,Z1740⟩,⟨(R Z2584 u58 58),(R Z6364 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3569,Z7518,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7590 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5024 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R Z5646 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2642,(R Z6410 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3818,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5151 u84 84),Z1077,Z1077⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5798 u107 107),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u62 Z2777 62),Z6578,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨(R Z1229 u84 84),(R (R Z5291 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,Z6015,Z2196,Z2196⟩,⟨Z3071,Z6818,Z3071,Z3071⟩⟩,⟨⟨Z657,(R (R Z4907 u84 84) u93 93),Z657,Z657⟩,⟨(R Z1579 u63 63),(R Z5514 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2423,Z6184,Z2423,Z2423⟩,⟨Z3424,Z7035,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z7648 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5053 u63 63) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1824 40),Z5681,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2663,Z6448,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1110,(R Z5173 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u127 127),Z6628,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z514 u12 12),Z4431,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1352,(R Z5425 u93 93),Z1352,Z1352⟩,⟨Z2254,Z6048,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6852,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z703 u110 110),Z4931,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,(R (R Z5551 u93 93) u107 107),Z1643,Z1643⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6226,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3488,Z7223,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z7737 u28 28),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5095 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1847,(R Z5753 u107 107),Z1847,Z1847⟩,⟨(R u120 Z2693 120),(R Z6494 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z3939 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z5213 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),Z6672,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4587 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1384,Z5452,Z1384,Z1384⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨Z3325,Z6884,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),(R Z4969 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5577 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2551 121),Z6280,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,Z7366,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7766 u28 28),Z160⟩,⟨Z1032,(R Z5117 u84 84),Z1032,Z1032⟩,⟨(R Z1893 u38 38),Z5775,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2731,(R Z6536 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4163 u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1187,Z5248,Z1187,Z1187⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u121 Z2963 121),Z6744,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z612,Z4666,Z612,Z612⟩,⟨(R Z1469 u30 30),Z5482,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2339,(R Z6130 u28 28),Z2339,Z2339⟩,⟨Z3373,Z6929,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4995,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u102 Z1749 102),(R Z5617 u107 107),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2602,Z6372,Z2602,Z2602⟩,⟨Z3575,(R Z7527 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R Z7595 u28 28),(R u65 Z22 65)⟩,⟨(R u26 Z866 26),Z5029,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1803,Z5665,Z1803,Z1803⟩,⟨Z2647,Z6416,Z2647,Z2647⟩⟩,⟨⟨(R Z269 u38 38),Z3825,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1083,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1083,Z1083⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5803 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2837,Z6592,Z2837,Z2837⟩⟩,⟨⟨(R u26 Z459 26),Z4347,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5297 u63 63) u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6832,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4913 u84 84),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5522 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2431,(R Z6194 u28 28),Z2431,Z2431⟩,⟨Z3430,(R Z7118 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,Z7683,(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5063 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,Z5688,Z1828,Z1828⟩,⟨Z2668,(R Z6456 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),Z3868,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1119,(R Z5179 u84 84),Z1119,Z1119⟩,⟨(R u40 Z2048 40),Z5833,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6639,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨Z519,Z4474,Z519,Z519⟩,⟨Z1359,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1359,Z1359⟩,⟨(R Z2268 u12 12),Z6056,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u62 Z3191 62),Z6859,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4952 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2515 57),Z6238,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3501,(R Z7250 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨Z973,(R Z5100 u84 84),Z973,Z973⟩,⟨Z1854,(R Z5759 u107 107),Z1854,Z1854⟩,⟨(R u120 Z2698 120),Z6506,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4086 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5218,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2105,(R (R Z5868 u63 63) u127 127),Z2105,Z2105⟩,⟨(R u121 Z2951 121),Z6695,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4598 u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1389,Z5466,Z1389,Z1389⟩,⟨Z2302,Z6100,Z2302,Z2302⟩,⟨Z3331,Z6889,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1715,Z5588,Z1715,Z1715⟩,⟨Z2566,Z6350,Z2566,Z2566⟩,⟨Z3546,Z7501,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3780,Z7794,(R Z165 u12 12)⟩,⟨Z1047,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u102 Z1899 102),(R (R Z5782 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2740,(R Z6548 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u1 Z389 1),(R Z4171 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R (R Z5257 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2161 u58 58),Z5986,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6760,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z621,(R (R Z4690 u63 63) u127 127),Z621,Z621⟩,⟨(R u126 Z1542 126),Z5489,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u110 110),Z6138,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3382,(R Z6972 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1753,(R Z5623 u107 107),Z1753,Z1753⟩,⟨(R Z2611 u118 118),Z6380,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3593,Z7536,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41529 ok41529)
