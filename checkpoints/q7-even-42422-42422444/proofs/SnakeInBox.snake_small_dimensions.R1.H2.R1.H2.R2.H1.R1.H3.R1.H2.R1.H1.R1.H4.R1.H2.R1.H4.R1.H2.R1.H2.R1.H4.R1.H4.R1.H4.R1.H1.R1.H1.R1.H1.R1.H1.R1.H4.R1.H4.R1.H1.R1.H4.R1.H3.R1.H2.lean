import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s31015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483387512) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 100067101835308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704933443) (lf 909828288926007304) (lf 5704933443) (lf 5704933443)) (node (lf 3244315) (lf 118759605190694) (lf 3244315) (lf 3244315))) (node (node (lf 9887580933094851559428) (lf 702645112806801432) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403964941) (lf 125351037157428) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005665) (lf 8191147079233580695564) (lf 6376005665) (lf 6376005665)) (node (lf 3359067) (lf 1071984267011932264) (lf 3359067) (lf 3359067))) (node (node (lf 46731190542357) (lf 7822194192156302082076) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550815914) (lf 1035953271103864932) (lf 12550815914) (lf 12550815914)) (node (lf 66527500755017) (lf 7453178242589612261398) (lf 66527500755017) (lf 66527500755017)) (lf 83565568262155)) (node (node (lf 120407060603027) (lf 94566053412904) (lf 120407060603027) (lf 120407060603027)) (node (lf 14564335817) (lf 6493884492663606050824) (lf 14564335817) (lf 14564335817)) (node (lf 2023603) (lf 8191102054232423186464) (lf 2023603) (lf 2023603)) (lf 954857684640038919))) (node (node (node (lf 1335435) (lf 116557292945492) (lf 1335435) (lf 1335435)) (node (lf 56627600613411) (lf 954857684774584364) (lf 56627600613411) (lf 56627600613411)) (node (lf 119311307530389) (lf 8560226073697495678984) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195179) (lf 1071975469710950438) (lf 3195179) (lf 3195179))) (node (node (lf 1302663) (lf 774702706844860440) (lf 1302663) (lf 1302663)) (node (lf 96768634470540) (lf 12483739734) (lf 96768634470540) (lf 96768634470540)) (node (lf 15504007331) (lf 8191291194421656813580) (lf 15504007331) (lf 15504007331)) (node (lf 3506533) (lf 8560289160376162697290) (lf 3506533) (lf 3506533))) (node (node (lf 10256777027746147745798) (lf 102266796474396) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 15235342531) (lf 8412697192288196706376) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 7305703369191469744150) (lf 58830516477995) (lf 58830516477995)) (lf 774704906874748956)) (node (node (lf 1279038238836817932) (lf 116560715481128) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15772278987) (lf 7674512142180183867400) (lf 15772278987) (lf 15772278987)) (node (lf 16577781943) (lf 8560181050895361425440) (lf 16577781943) (lf 16577781943)) (lf 109960223064116))) (node (node (node (lf 581639) (lf 8053768203) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 1026915281094344748) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564262040) (lf 7674512144379207122956) (lf 14564262040) (lf 14564262040)) (node (lf 3350935) (lf 936849889374634032) (lf 3350935) (lf 3350935))) (node (node (lf 5436088337) (lf 102264782635032) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 116560447340628) (lf 1466419) (lf 1466419)) (node (lf 61029942616103) (lf 972865490374623252) (lf 61029942616103) (lf 61029942616103)) (lf 3482023)) (node (node (lf 18143619751945) (lf 7822320292945868685340) (lf 18143619751945) (lf 18143619751945)) (node (lf 56630151028807) (lf 981901275053113428) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 8560226081394077073430) (lf 1957999) (lf 1957999)) (lf 1035913683047514123)) (node (node (lf 14966579351) (lf 1026937269984591912) (lf 14966579351) (lf 14966579351)) (node (lf 7449747535) (lf 8191047997842755108872) (lf 7449747535) (lf 7449747535)) (node (lf 3318163) (lf 8191102056431446442020) (lf 3318163) (lf 3318163)) (lf 109963377180679))) (node (node (node (lf 83572548509830) (lf 125353654681700) (lf 83572548509830) (lf 83572548509830)) (node (lf 102815948431523) (lf 125356808634420) (lf 102815948431523) (lf 102815948431523)) (node (lf 122060489244826) (lf 6493974566855176880140) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195211) (lf 936857586492899398) (lf 3195211) (lf 3195211))) (node (node (lf 1812127763) (lf 1053925883742339096) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 1053952276450590792) (lf 135802102669479) (lf 135802102669479)) (node (lf 131407143526567) (lf 936849887495585812) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 119307817394313) (lf 1053928081825906716) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035941177349128326) (lf 128650914381910) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958065) (lf 8191246166121964421146) (lf 1958065) (lf 1958065)) (lf 116557292929064)) (node (node (lf 88521156264080) (lf 100067101278252) (lf 88521156264080) (lf 88521156264080)) (node (lf 16040845519) (lf 8191093033839028895752) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 8560181053094384680996) (lf 3244303) (lf 3244303)) (lf 109963646165064)))) (node (node (node (node (lf 155659) (lf 109960491614280) (lf 155659) (lf 155659)) (node (lf 24741763391493) (lf 981886984891613228) (lf 24741763391493) (lf 24741763391493)) (node (lf 6107586579) (lf 1044936277747367944) (lf 6107586579) (lf 6107586579)) (node (lf 3391773) (lf 7453376409769309945894) (lf 3391773) (lf 3391773))) (node (node (lf 11611119757) (lf 102264782258200) (lf 11611119757) (lf 11611119757)) (node (lf 59926403915789) (lf 1026940568519524404) (lf 59926403915789) (lf 59926403915789)) (node (lf 193520355377184) (lf 936849886958714892) (lf 193520355377184) (lf 193520355377184)) (node (lf 3490139) (lf 8560199086184591867974) (lf 3490139) (lf 3490139))) (node (node (lf 46732801122309) (lf 8486276978811053899804) (lf 46732801122309) (lf 46732801122309)) (node (lf 102816283967642) (lf 126456320426086) (lf 102816283967642) (lf 102816283967642)) (node (lf 66527500738601) (lf 7674566193072293806102) (lf 66527500738601) (lf 66527500738601)) (lf 102264783069208)) (node (node (lf 120409073901723) (lf 5771788328) (lf 120409073901723) (lf 120409073901723)) (node (lf 15638012041) (lf 7674476113383164837896) (lf 15638012041) (lf 15638012041)) (node (lf 135255098540210) (lf 7305703374689027883040) (lf 135255098540210) (lf 135255098540210)) (lf 1026915279751708679))) (node (node (node (lf 1597603) (lf 1035944471588290644) (lf 1597603) (lf 1597603)) (node (lf 1324114368157466630) (lf 8634031084182186917932) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 47834326425623) (lf 8560289124092278980616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3391789) (lf 999900283755282474) (lf 3391789) (lf 3391789))) (node (node (lf 1695903) (lf 83568655499288) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 128655344189546) (lf 11879702695) (lf 11879702695)) (node (lf 59930430971941) (lf 1071975467966119948) (lf 59930430971941) (lf 59930430971941)) (node (lf 3228009) (lf 8560289163674697580624) (lf 3228009) (lf 3228009))) (node (node (lf 100615582834835) (lf 1026920781068402716) (lf 100615582834835) (lf 100615582834835)) (node (lf 15369576643) (lf 8634103157169387765832) (lf 15369576643) (lf 15369576643)) (node (lf 13355938164155175485482) (lf 936849887629803542) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 100066028216348)) (node (node (lf 86322065875085) (lf 126456320278568) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 8781316786604770230280) (lf 129207314800843) (lf 129207314800843)) (node (lf 206716307161204) (lf 8191291205416773091360) (lf 206716307161204) (lf 206716307161204)) (lf 9060401204))) (node (node (node (lf 1630343) (lf 1035947770123173978) (lf 1630343) (lf 1630343)) (node (lf 57727649128485) (lf 109963377180724) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232909840411) (lf 8781316788803793485836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522881) (lf 7453376415266868084784) (lf 3522881) (lf 3522881))) (node (node (lf 11879456909) (lf 1053944577587494936) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 12214796374) (lf 12282388643) (lf 12282388643)) (node (lf 108203214782563847118798886) (lf 7674584206371291693076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3252619)) (node (node (lf 101715631349911) (lf 8486403079600620503068) (lf 101715631349911) (lf 101715631349911)) (node (lf 98530627489893313900199942) (lf 8634112170965712289876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1648378493627318350) (lf 8781695096670051434518) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 85769960259595)) (node (node (lf 2214830105) (lf 119852807929896) (lf 2214830105) (lf 2214830105)) (node (lf 6375989319) (lf 828750301493461000) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529)) (lf 12214919254))) (node (node (node (lf 900803498022609030) (lf 126451891093515) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129205167055019) (lf 109956934729780) (lf 129205167055019) (lf 129205167055019)) (node (lf 1826911) (lf 6493992581253686394892) (lf 1826911) (lf 1826911)) (node (lf 3211601) (lf 1071965575314260038) (lf 3211601) (lf 3211601))) (node (node (lf 12013707411) (lf 102265050693660) (lf 12013707411) (lf 12013707411)) (node (lf 828762948696850582) (lf 1026937275756085332) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 131407143297191) (lf 972886381095862292) (lf 131407143297191) (lf 131407143297191)) (lf 3539325)) (node (node (lf 7969714099905612644488) (lf 981870488727535644) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259986953) (lf 1035947769116541018) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638077617) (lf 6125057710773940551712) (lf 15638077617) (lf 15638077617)) (lf 119852807553035)) (node (node (lf 2886000675) (lf 981879282806980652) (lf 2886000675) (lf 2886000675)) (node (lf 5436416017) (lf 7305658325498614562824) (lf 5436416017) (lf 5436416017)) (node (lf 3178773) (lf 1044953871812460580) (lf 3178773) (lf 3178773)) (lf 119859250782298)))) (node (node (node (node (lf 548883) (lf 1026930672914726923) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 102266125090860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (node (lf 3227941) (lf 8560181054193896308774) (lf 3227941) (lf 3227941))) (node (node (lf 1187979) (lf 1053925882802274328) (lf 1187979) (lf 1187979)) (node (lf 11068532857727317475340) (lf 1035953265466703924) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181475939) (lf 1071957875780075532) (lf 7181475939) (lf 7181475939)) (node (lf 3408225) (lf 999917877820375110) (lf 3408225) (lf 3408225))) (node (node (lf 117108525670547) (lf 102265050791964) (lf 117108525670547) (lf 117108525670547)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 15638257893) (lf 7305649325995941199894) (lf 15638257893) (lf 15638257893)) (lf 981868290710913048)) (node (node (lf 8043618172539944263818) (lf 8053489704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128107668906121) (lf 5534689829625983565832) (lf 128107668906121) (lf 128107668906121)) (node (lf 958517) (lf 909828290536620064) (lf 958517) (lf 958517)) (lf 1053936880133685292))) (node (node (node (lf 2483101701) (lf 116557293224020) (lf 2483101701) (lf 2483101701)) (node (lf 819750800901554310) (lf 1035922479141011500) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12618104422856248672278) (lf 5903624713299868942348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211569) (lf 8560199070791429079082) (lf 3211569) (lf 3211569))) (node (node (lf 1140957193) (lf 1053925882802372632) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 981894682144096328) (lf 16040452263) (lf 16040452263)) (node (lf 13134604257418382426148) (lf 7305586274501646270484) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3441003)) (node (node (lf 711652314142883974) (lf 900822190525055004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1745097) (lf 1053952272021405768) (lf 1745097) (lf 1745097)) (node (lf 130857656139946) (lf 7453376400973216923670) (lf 130857656139946) (lf 130857656139946)) (lf 900805696441352220)) (node (node (lf 87971467575436) (lf 109956934729768) (lf 87971467575436) (lf 87971467575436)) (node (lf 14027415693) (lf 7305586267904576503816) (lf 14027415693) (lf 14027415693)) (node (lf 210014640652382) (lf 1071975469308297248) (lf 210014640652382) (lf 210014640652382)) (lf 125351036878855))) (node (node (node (lf 22541666230281) (lf 119854821228551) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940892388331929608) (lf 125356540198964) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1558297154224209946) (lf 8559964867118130970636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 8560181059691454447664) (lf 3227975) (lf 3227975))) (node (node (lf 14026940553) (lf 8412670144302153367576) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 1053967669344944228) (lf 29140480991253) (lf 29140480991253)) (node (lf 128108608643239) (lf 8191102047635353419796) (lf 128108608643239) (lf 128108608643239)) (lf 3449251)) (node (node (lf 119309428007063) (lf 8043735265026314502172) (lf 119309428007063) (lf 119309428007063)) (node (lf 98531217821735768159698950) (lf 1035947767908483158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 828753601236353050) (lf 16040911055) (lf 16040911055)) (lf 3489988619)) (node (node (lf 270353) (lf 8053768232) (lf 270353) (lf 270353)) (node (lf 14027448519) (lf 972865489569316872) (lf 14027448519) (lf 14027448519)) (node (lf 3326217) (lf 8560081973902582349860) (lf 3326217) (lf 3326217)) (lf 125356540198923))) (node (node (node (lf 352267) (lf 6346382606463792283672) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 109959216431156) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 778319) (lf 8781388846397831544844) (lf 778319) (lf 778319)) (node (lf 3391829) (lf 1044946176573243466) (lf 3391829) (lf 3391829))) (node (node (lf 14161207443) (lf 1026906483658653724) (lf 14161207443) (lf 14161207443)) (node (lf 1107986675685179542) (lf 125356808634454) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8781695141208057757862) (lf 8560199058696801173524) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506559)) (node (node (lf 7969822190145161560200) (lf 1035913684256079900) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1477237857751474184) (lf 1053967665184194660) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 974931) (lf 972867690203217952) (lf 974931) (lf 974931)) (lf 128652189450280)) (node (node (lf 11476967587) (lf 94566053478444) (lf 11476967587) (lf 11476967587)) (node (lf 14027448521) (lf 8560036922513145774088) (lf 14027448521) (lf 14027448521)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391)) (lf 125356808953956)))) (node (node (node (node (lf 1204359) (lf 1053952273028038728) (lf 1204359) (lf 1204359)) (node (lf 15302172834) (lf 8412616112101741101100) (lf 15302172834) (lf 15302172834)) (node (lf 186924762046546) (lf 8191264170624869285896) (lf 186924762046546) (lf 186924762046546)) (node (lf 3260711) (lf 8191291208715307974694) (lf 3260711) (lf 3260711))) (node (node (lf 1695889) (lf 7822194189957278826520) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 126451891093556) (lf 95119232770189) (lf 95119232770189)) (node (lf 15369789635) (lf 8191246158425383026700) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 8191291228506517274698) (lf 3539297) (lf 3539297))) (node (node (lf 116558702747794) (lf 1026906483658752028) (lf 116558702747794) (lf 116558702747794)) (node (lf 1728707) (lf 1026930672914841672) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 7674593214670058078230) (lf 1925227) (lf 1925227)) (lf 83571944390680)) (node (node (lf 15944730714125) (lf 125356540198952) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328513094792527882) (lf 6493920521460625080328) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 1044936279357980704) (lf 8121147479) (lf 8121147479)) (lf 12483354676))) (node (node (node (lf 1105927) (lf 128649974693895) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8486484153190006341676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564360392) (lf 6493920523659648335884) (lf 14564360392) (lf 14564360392)) (node (lf 3424565) (lf 8560289142783976652842) (lf 3424565) (lf 3424565))) (node (node (lf 2214731785) (lf 1053942378564239384) (lf 2214731785) (lf 2214731785)) (node (lf 1369121227708629008) (lf 116560447062100) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15638241445) (lf 7453178241490100633620) (lf 15638241445) (lf 15638241445)) (lf 3244399)) (node (node (lf 1253401) (lf 1026922980091658268) (lf 1253401) (lf 1253401)) (node (lf 125358554284226) (lf 1053958868151484500) (lf 125358554284226) (lf 125358554284226)) (node (lf 7315742821) (lf 8560181045397803286550) (lf 7315742821) (lf 7315742821)) (lf 981870486713761803)) (node (node (lf 10805829783) (lf 1053952271081603112) (lf 10805829783) (lf 10805829783)) (node (lf 1695823) (lf 8559964864919107715080) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)) (lf 9060679732))) (node (node (node (lf 79791760533807327459983364) (lf 1035953267681312868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736873683535806474) (lf 109963645616180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424585) (lf 999917876343980080) (lf 3424585) (lf 3424585))) (node (node (lf 7674638256168252833928) (lf 981868287690981400) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1387172460461588500) (lf 954873084648259656) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 135805324288199) (lf 7305703368091958116372) (lf 135805324288199) (lf 135805324288199)) (lf 3187075)) (node (node (lf 101715094446217) (lf 954848890963263516) (lf 101715094446217) (lf 101715094446217)) (node (lf 927851487757353094) (lf 1053967664244621398) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958121) (lf 7305703371390492999706) (lf 1958121) (lf 1958121)) (lf 12483387432)) (node (node (lf 725166411895472272) (lf 1035953265466703912) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 1044936279626416164) (lf 3293453) (lf 3293453)) (lf 12214919288))) (node (node (node (lf 1400971) (lf 8043483061248158040088) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 1035944469373550644) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967062686) (lf 7674593209172499939340) (lf 14967062686) (lf 14967062686)) (node (lf 3359063) (lf 127557845844072) (lf 3359063) (lf 3359063))) (node (node (lf 1220629) (lf 774704901304713244) (lf 1220629) (lf 1220629)) (node (lf 12416630936) (lf 1026940574290968666) (lf 12416630936) (lf 12416630936)) (node (lf 1908841) (lf 999917874464931860) (lf 1908841) (lf 1908841)) (lf 12483354635)) (node (node (lf 87421711769747) (lf 900814488306286632) (lf 87421711769747) (lf 87421711769747)) (node (lf 119311039013063) (lf 5460866824533992112136) (lf 119311039013063) (lf 119311039013063)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987)) (lf 102266124468235)) (node (node (lf 12013854883) (lf 100067101556780) (lf 12013854883) (lf 12013854883)) (node (lf 14027399313) (lf 7674638242969750470664) (lf 14027399313) (lf 14027399313)) (node (lf 3293463) (lf 8560081975002093977638) (lf 3293463) (lf 3293463)) (lf 128655343804522))))) (node (node (node (node (node (lf 155653) (lf 954873077803057159) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 900822191598796844) (lf 1351717) (lf 1351717)) (node (lf 5704933395) (lf 936849886690279432) (lf 5704933395) (lf 5704933395)) (node (lf 3277083) (lf 999900283486847014) (lf 3277083) (lf 3277083))) (node (node (lf 9887652990688889487364) (lf 774702701744554008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 126450683002932) (lf 26941055082509) (lf 26941055082509)) (node (lf 23623090256) (lf 8560081960708442816524) (lf 23623090256) (lf 23623090256)) (node (lf 3391835) (lf 7674755370644922777670) (lf 3391835) (lf 3391835))) (node (node (lf 46732801155093) (lf 774704903586414620) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550815898) (lf 1053967669613379684) (lf 12550815898) (lf 12550815898)) (node (lf 66527500754985) (lf 8191048005539336503318) (lf 66527500754985) (lf 66527500754985)) (lf 83571943833624)) (node (node (lf 120409073885339) (lf 12214239272) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027399305) (lf 828739306377019400) (lf 14027399305) (lf 14027399305)) (node (lf 1859795) (lf 8560036935707285307424) (lf 1859795) (lf 1859795)) (lf 954857684640038923))) (node (node (node (lf 1597579) (lf 981901273039798279) (lf 1597579) (lf 1597579)) (node (lf 1324080283297005574) (lf 8043735273822407524396) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14295916693) (lf 999917873659625480) (lf 14295916693) (lf 14295916693)) (node (lf 3244331) (lf 8560289140584953397286) (lf 3244331) (lf 3244331))) (node (node (lf 1433735) (lf 100065759100952) (lf 1433735) (lf 1433735)) (node (lf 95119165653132) (lf 119859251167322) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772442819) (lf 8560226075896518934540) (lf 15772442819) (lf 15772442819)) (node (lf 3359079) (lf 999917878491463760) (lf 3359079) (lf 3359079))) (node (node (lf 10256777027746147745798) (lf 900819991501799452) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161633475) (lf 8634058121173113978952) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164705535475786) (lf 7674638250666331865110) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 774704900767711243)) (node (node (lf 1279039888305586188) (lf 12482953256) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14698504387) (lf 972858892499451912) (lf 14698504387) (lf 14698504387)) (node (lf 16577773750) (lf 7674755349754201849888) (lf 16577773750) (lf 16577773750)) (lf 116557292929076))) (node (node (node (lf 1122439) (lf 1026940570868416602) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 1035922480349102124) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311240331416) (lf 972858892767887372) (lf 119311240331416) (lf 119311240331416)) (node (lf 3408193) (lf 118759605272624) (lf 3408193) (lf 3408193))) (node (node (lf 5436219409) (lf 981886983549435928) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 119858981978198) (lf 3557187619) (lf 3557187619)) (node (lf 57731273252903) (lf 8191075026037589147668) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 1261025489527668744) (lf 900805693153017884) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 56630687899719) (lf 8486529211176512684116) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449960551) (lf 999917874599149590) (lf 7449960551) (lf 7449960551)) (lf 1053928083772227612)) (node (node (lf 999887088878043286) (lf 1035944469373550632) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 5302214727) (lf 6051252706886319079432) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935)) (lf 109963377696840))) (node (node (node (lf 900803498022609030) (lf 1053968763756265483) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 129204227498147) (lf 126456320278580) (lf 129204227498147) (lf 129204227498147)) (node (lf 122060489179290) (lf 7305631306099873546252) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293515) (lf 118760544862278) (lf 3293515) (lf 3293515))) (node (node (lf 5570224147) (lf 774704900767809564) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 109963646009416) (lf 135802102669463) (lf 135802102669463)) (node (lf 127008828350631) (lf 118759605043220) (lf 127008828350631) (lf 127008828350631)) (lf 3441021)) (node (node (lf 119309428072601) (lf 85769960734748) (lf 119309428072601) (lf 119309428072601)) (node (lf 1646665) (lf 8486529214475047567450) (lf 1646665) (lf 1646665)) (node (lf 16040730801) (lf 8560181047596826542106) (lf 16040730801) (lf 16040730801)) (lf 116553870016523)) (node (node (lf 1335331) (lf 900814488306352172) (lf 1335331) (lf 1335331)) (node (lf 8781650092566125297862) (lf 8560027915313891016712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260687) (lf 972891879727824932) (lf 3260687) (lf 3260687)) (lf 116560715481099)))) (node (node (node (node (lf 286731) (lf 981894678989979720) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 1026922981165400108) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698586323) (lf 1071957875511640072) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 774704907479523466) (lf 954846689523728408) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068262641749675245580) (lf 1035947767908483124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 23622975520) (lf 118759604977676) (lf 23622975520) (lf 23622975520)) (node (lf 3539291) (lf 8781560015069509140550) (lf 3539291) (lf 3539291))) (node (node (lf 83418980732527781374738436) (lf 8633850931400998748188) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 401441) (lf 128655343681642) (lf 401441) (lf 401441)) (node (lf 57731139051561) (lf 972865490508840982) (lf 57731139051561) (lf 57731139051561)) (lf 900803497418096664)) (node (node (lf 120409073868947) (lf 119852807651368) (lf 120409073868947) (lf 120409073868947)) (node (lf 128107668971721) (lf 972854494452875272) (lf 128107668971721) (lf 128107668971721)) (node (lf 991349) (lf 7674638256163890004000) (lf 991349) (lf 991349)) (lf 1035922479140667403))) (node (node (node (lf 873787397950750854) (lf 1035944469373550603) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 100617059360931) (lf 954857687056285740) (lf 100617059360931) (lf 100617059360931)) (node (lf 52232641372183) (lf 8781650052977196253192) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440941) (lf 1044936280029069354) (lf 3440941) (lf 3440941))) (node (node (lf 1695919) (lf 981868287690702872) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 12483739768) (lf 16040468655) (lf 16040468655)) (node (lf 13134604257418583777378) (lf 8560289126291302236172) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3309929) (lf 1044957173837004894) (lf 3309929) (lf 3309929))) (node (node (lf 100615985504407) (lf 1035927980323160092) (lf 100615985504407) (lf 100615985504407)) (node (lf 1745091) (lf 1026930674257133640) (lf 1745091) (lf 1745091)) (node (lf 131407411765419) (lf 118759605059606) (lf 131407411765419) (lf 131407411765419)) (lf 102265051471900)) (node (node (lf 88521223348365) (lf 128655343566888) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768067) (lf 5903633718300100444168) (lf 129207314768067) (lf 129207314768067)) (node (lf 25502318700) (lf 8560226086891635212320) (lf 25502318700) (lf 25502318700)) (lf 5771788299))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 116560447045684) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033349713947) (lf 7305586270103599759372) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 7674737344151785357360) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 102264782913560) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 1026940574022533210) (lf 12282388627) (lf 12282388627)) (node (lf 108203214755541699262988326) (lf 828753600833699860) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375481)) (node (node (lf 119307817394327) (lf 8633977032190565351452) (lf 119307817394327) (lf 119307817394327)) (node (lf 98531217785703672605851654) (lf 1035944470581657684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 7305631313796454940698) (lf 16040943847) (lf 16040943847)) (lf 94560953106443)) (node (node (lf 2214830097) (lf 125351037157416) (lf 2214830097) (lf 2214830097)) (node (lf 7449731143) (lf 7305631303900850290696) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 7674638258362913259556) (lf 3227913) (lf 3227913)) (lf 12214517771))) (node (node (node (lf 1138699) (lf 126453166309478) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 981894675969933364) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376087639) (lf 7453223273088327909388) (lf 6376087639) (lf 6376087639)) (node (lf 3244369) (lf 936859785516154954) (lf 3244369) (lf 3244369))) (node (node (lf 14161191059) (lf 900805692213231644) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277862) (lf 1053958873520357460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135805189808295) (lf 8191246162823429537812) (lf 135805189808295) (lf 135805189808295)) (lf 3359103)) (node (node (lf 7969822190145161576596) (lf 8486529180390187106332) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874249) (lf 1053962167626055770) (lf 57729796874249) (lf 57729796874249)) (node (lf 1712305) (lf 6493992592248802672672) (lf 1712305) (lf 1712305)) (lf 125353386082344)) (node (node (lf 3422871587) (lf 1026915279751774252) (lf 3422871587) (lf 3422871587)) (node (lf 1513254010252492816) (lf 7674593206973476683784) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3195157) (lf 1071975469576732708) (lf 3195157) (lf 3195157)) (lf 119859250413579)))) (node (node (node (node (lf 548899) (lf 1026930675532202056) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 7822320301741961707564) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569875) (lf 8560181037701221892104) (lf 14698569875) (lf 14698569875)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407))) (node (node (lf 1187975) (lf 83570937102360) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786243596) (lf 1053967664244621364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7181492323) (lf 7453376395475658784780) (lf 7181492323) (lf 7181492323)) (node (lf 3440993) (lf 1044953874094161990) (lf 3440993) (lf 3440993))) (node (node (lf 117108525703317) (lf 900805692213329948) (lf 117108525703317) (lf 117108525703317)) (node (lf 6644392003) (lf 8634031099575349706824) (lf 6644392003) (lf 6644392003)) (node (lf 15638257865) (lf 972867689532129302) (lf 15638257865) (lf 15638257865)) (lf 1035911486239457304)) (node (node (lf 8043618172539877081226) (lf 12483739688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8560262142083443769480) (lf 5682263782215928414216) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023543) (lf 936849888300892192) (lf 2023543) (lf 2023543)) (lf 94566053412875))) (node (node (node (lf 1409392645) (lf 119855827861590) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 1053936877918928940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104419007622332438) (lf 6051198665889813790732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3309873) (lf 999917875941326890) (lf 3309873) (lf 3309873))) (node (node (lf 2214731789) (lf 83570937200664) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1026930678417883208) (lf 1450033) (lf 1450033)) (node (lf 13134604257418583777316) (lf 7674521155976508391444) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3457387)) (node (node (lf 819738705199775878) (lf 954865386053599260) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1876169) (lf 981901273039814740) (lf 1876169) (lf 1876169)) (node (lf 130857655943338) (lf 7674737329858134196246) (lf 130857655943338) (lf 130857655943338)) (lf 954848891969896476)) (node (node (lf 86321998758028) (lf 981894675969933352) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663117) (lf 7674521149379438624776) (lf 1663117) (lf 1663117)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371)) (lf 125353386082356))) (node (node (node (lf 40134926016521) (lf 119855828107354) (lf 40134926016521) (lf 40134926016521)) (node (lf 10920940892388331913224) (lf 126456051843124) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1558295504352788506) (lf 6125012663782550487052) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 7674755358550294872112) (lf 3260743) (lf 3260743))) (node (node (lf 11879587985) (lf 8486457120597125791768) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461703204) (lf 125356540362852) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135805726957799) (lf 8560036929110215540756) (lf 135805726957799) (lf 135805726957799)) (lf 3473785)) (node (node (lf 88520954912905) (lf 8412670146501176623132) (lf 88520954912905) (lf 88520954912905)) (node (lf 127007083520195) (lf 1053962166686400598) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911023) (lf 7305658335394219212826) (lf 16040911023) (lf 16040911023)) (lf 9328558120)) (node (node (lf 88521357631641) (lf 1026940568519524392) (lf 88521357631641) (lf 88521357631641)) (node (lf 14966989007) (lf 8191075019440519381000) (lf 14966989007) (lf 14966989007)) (node (lf 3178765) (lf 891813892295540772) (lf 3178765) (lf 3178765)) (lf 125356540518500))) (node (node (node (lf 614411) (lf 819740904289173528) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 116554004594740) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376087639) (lf 828753600296828940) (lf 6376087639) (lf 6376087639)) (node (lf 3424597) (lf 118761215950928) (lf 3424597) (lf 3424597))) (node (node (lf 12013756563) (lf 1035913683047612444) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 126456320278614) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076843046387410583718) (lf 972891878654083092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 85770966892555)) (node (node (lf 1269787) (lf 1053928082765594652) (lf 1269787) (lf 1269787)) (node (lf 14027399367) (lf 1053968764695822438) (lf 14027399367) (lf 14027399367)) (node (lf 974899) (lf 8191093047033168429088) (lf 974899) (lf 974899)) (lf 9060679720)) (node (node (lf 12013838499) (lf 102266796605484) (lf 12013838499) (lf 12013838499)) (node (lf 1712329) (lf 828755799051681800) (lf 1712329) (lf 1712329)) (node (lf 3211543) (lf 7305703377987562766374) (lf 3211543) (lf 3211543)) (lf 126456320548966)))) (node (node (node (node (lf 1335431) (lf 109959216431111) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 8486403088396713525292) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531287650685304852) (lf 8560199052099731406856) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3309863) (lf 8560226090190170095654) (lf 3309863) (lf 3309863))) (node (node (lf 1302667) (lf 8043555118842196099096) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 128650914381876) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369789603) (lf 8560181039900245147660) (lf 15369789603) (lf 15369789603)) (node (lf 3391845) (lf 8560226109981379395658) (lf 3391845) (lf 3391845))) (node (node (lf 116558702772373) (lf 1035913683047710748) (lf 116558702772373) (lf 116558702772373)) (node (lf 1859779) (lf 1035937872303800392) (lf 1859779) (lf 1859779)) (node (lf 61030211084363) (lf 972868789043773462) (lf 61030211084363) (lf 61030211084363)) (lf 85764591550471)) (node (node (lf 18143888187405) (lf 126456051843112) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 828743704423596040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974951) (lf 7674737335355692335136) (lf 974951) (lf 974951)) (lf 12482674699))) (node (node (node (lf 73735) (lf 128651921014870) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 8634058105779951190060) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311240331416) (lf 828743704692031500) (lf 119311240331416) (lf 119311240331416)) (node (lf 3473717) (lf 8781650071668893925418) (lf 3473717) (lf 3473717))) (node (node (lf 3288473609) (lf 100065759658008) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1026937275487649876) (lf 11879702701) (lf 11879702701)) (node (lf 127558718603428) (lf 828750302298767380) (lf 127558718603428) (lf 127558718603428)) (lf 3285391)) (node (node (lf 18143619768341) (lf 1035930179346415644) (lf 18143619768341) (lf 18143619768341)) (node (lf 1630279) (lf 116556286312532) (lf 1630279) (lf 1630279)) (node (lf 7315742765) (lf 7674755344256643710998) (lf 7315742765) (lf 7315742765)) (lf 1026906486007955484)) (node (node (lf 14966595743) (lf 109959216431144) (lf 14966595743) (lf 14966595743)) (node (lf 5436465227) (lf 828747002958528520) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619)) (lf 8053489675))) (node (node (node (lf 79791760605864921497911300) (lf 1035953265466703883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342130965958639626) (lf 116560715481140) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 122610245001371) (lf 7453178237092054122508) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457353) (lf 1044953872617766960) (lf 3457353) (lf 3457353))) (node (node (lf 1204243) (lf 8412697165899917639704) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 109963645730888) (lf 101717107957927) (lf 101717107957927)) (node (lf 135805324288167) (lf 7674638249566820237332) (lf 135805324288167) (lf 135805324288167)) (lf 3219847)) (node (node (lf 119307280490633) (lf 981870486714236956) (lf 119307280490633) (lf 119307280490633)) (node (lf 8486430125394151096454) (lf 125352379449430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927441) (lf 7453277323980437848090) (lf 16040927441) (lf 16040927441)) (lf 109960223064104)) (node (node (lf 88521290514584) (lf 125352379449384) (lf 88521290514584) (lf 88521290514584)) (node (lf 16040714443) (lf 828752500516749320) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 7674737337554715590692) (lf 3326221) (lf 3326221)) (lf 12214796299))) (node (node (node (lf 1663115) (lf 8412417942723020161048) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1053958868151468084) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610177917086) (lf 8560036924712169029644) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408215) (lf 130856380727406) (lf 3408215) (lf 3408215))) (node (node (lf 29139004465171) (lf 819749700650762268) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416630936) (lf 1035947773545726042) (lf 12416630936) (lf 12416630936)) (node (lf 66527500755045) (lf 1044953870738718740) (lf 66527500755045) (lf 66527500755045)) (lf 9060401163)) (node (node (lf 102815008792731) (lf 94563771711528) (lf 102815008792731) (lf 102815008792731)) (node (lf 128107132035271) (lf 5534653800828964536328) (lf 128107132035271) (lf 128107132035271)) (node (lf 13651122103079349665842) (lf 7305658338692754096160) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 102266125246508)) (node (node (lf 15235080355) (lf 981884785868357676) (lf 15235080355) (lf 15235080355)) (node (lf 1728595) (lf 972874285662470152) (lf 1728595) (lf 1728595)) (node (lf 3326231) (lf 891813892429758502) (lf 3326231) (lf 3326231)) (lf 128655343566859))))) (node (node (node (node (node (lf 286725) (lf 954873081225707592) (lf 286725) (lf 286725)) (node (lf 24741763391523) (lf 954865387127341100) (lf 24741763391523) (lf 24741763391523)) (node (lf 6107619411) (lf 118759604944904) (lf 6107619411) (lf 6107619411)) (node (lf 3293467) (lf 1044936279760633894) (lf 3293467) (lf 3293467))) (node (node (lf 10537279629) (lf 83566373699608) (lf 10537279629) (lf 10537279629)) (node (lf 59926672416805) (lf 128649974693940) (lf 59926672416805) (lf 59926672416805)) (node (lf 23623090208) (lf 891813890684928012) (lf 23623090208) (lf 23623090208)) (node (lf 3440987) (lf 972888583474593862) (lf 3440987) (lf 3440987))) (node (node (lf 29139004465157) (lf 8043555121041219354652) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550750362) (lf 125356808798308) (lf 12550750362) (lf 12550750362)) (node (lf 57731273269289) (lf 828750302432985110) (lf 57731273269289) (lf 57731273269289)) (lf 100065759780888)) (node (node (lf 102815008776339) (lf 12482674728) (lf 102815008776339) (lf 102815008776339)) (node (lf 15638143177) (lf 7305541231908302716936) (lf 15638143177) (lf 15638143177)) (node (lf 1859763) (lf 7305676353091263610912) (lf 1859763) (lf 1859763)) (lf 981879285827190828))) (node (node (node (lf 1335443) (lf 1026937272333533268) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 8412670155297269645356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564368533) (lf 1044953869933412360) (lf 14564368533) (lf 14564368533)) (node (lf 3260715) (lf 936849888971980842) (lf 3260715) (lf 3260715))) (node (node (lf 1695879) (lf 102264782356504) (lf 1695879) (lf 1695879)) (node (lf 96768634421388) (lf 125356809306212) (lf 96768634421388) (lf 96768634421388)) (node (lf 15772442787) (lf 999917873928060940) (lf 15772442787) (lf 15772442787)) (node (lf 3457383) (lf 1044953874765250640) (lf 3457383) (lf 3457383))) (node (node (lf 1252047977019793414) (lf 954863187030343708) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 15235375299) (lf 981894677983346760) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164705535475754) (lf 972874286601994262) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 85770967089180)) (node (node (lf 88521223397525) (lf 119859250413608) (lf 88521223397525) (lf 88521223397525)) (node (lf 15772246211) (lf 8191020976244990836744) (lf 15772246211) (lf 15772246211)) (node (lf 1693419988264583272) (lf 8560199065293870940192) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 116553870114827))) (node (node (node (lf 1237127) (lf 1026940568519524363) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 1053936878858616876) (lf 57727112241161) (lf 57727112241161)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (node (lf 3440961) (lf 999900284157935664) (lf 3440961) (lf 3440961))) (node (node (lf 9731940489) (lf 1026922979823222808) (lf 9731940489) (lf 9731940489)) (node (lf 3557187603) (lf 125356540198998) (lf 3557187603) (lf 3557187603)) (node (lf 56631493189671) (lf 8560009907512451268628) (lf 56631493189671) (lf 56631493189671)) (lf 3391859)) (node (node (lf 101715094462613) (lf 8043681221830785957916) (lf 101715094462613) (lf 101715094462613)) (node (lf 56630687883331) (lf 8634103163766457532500) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960527) (lf 1044953870872936470) (lf 7449960527) (lf 7449960527)) (lf 1053928081825431563)) (node (node (lf 1318945) (lf 1053958868151468072) (lf 1318945) (lf 1318945)) (node (lf 6375989323) (lf 6125039683181291503624) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 7453250307880231714852) (lf 3514795) (lf 3514795)) (lf 109963377180683))) (node (node (node (lf 109960827576454) (lf 126451891093511) (lf 109960827576454) (lf 109960827576454)) (node (lf 129205167038635) (lf 128655343566900) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410617757850) (lf 7674566187574735667212) (lf 120410617757850) (lf 120410617757850)) (node (lf 3342667) (lf 999907981276201030) (lf 3342667) (lf 3342667))) (node (node (lf 10134659219) (lf 85765396955164) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 116560715497556) (lf 100617327796375) (lf 100617327796375)) (node (lf 135805726941383) (lf 1044936278552674324) (lf 135805726941383) (lf 135805726941383)) (lf 3473789)) (node (node (lf 119309428007049) (lf 8412697168098940895260) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729796874311) (lf 8634103167064992415834) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908945) (lf 999917874867585050) (lf 1908945) (lf 1908945)) (lf 9060401192)) (node (node (lf 2617548835) (lf 954857684640104492) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 6494001586253917896712) (lf 1712209) (lf 1712209)) (node (lf 3293455) (lf 8560226089090658467876) (lf 3293455) (lf 3293455)) (lf 116560715931732)))) (node (node (node (node (lf 548875) (lf 1026930672914726919) (lf 548875) (lf 548875)) (node (lf 55528894308389) (lf 1035930180420157484) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916739) (lf 7674737322161552801800) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 972886382303821862) (lf 3490077) (lf 3490077))) (node (node (lf 647185) (lf 83568655400984) (lf 647185) (lf 647185)) (node (lf 11068532859376786292772) (lf 1053962166686400564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1859683) (lf 999900281742016524) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 972891882009526342) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657363) (lf 774704905868115996) (lf 86321931657363) (lf 86321931657363)) (node (lf 21475229728) (lf 954873077937373256) (lf 21475229728) (lf 21475229728)) (node (lf 66527500509225) (lf 8191075027137100775446) (lf 66527500509225) (lf 66527500509225)) (lf 954846692946640920)) (node (node (lf 6862900449933387776138) (lf 126450682724392) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 119311039013001) (lf 8190984947447971807240) (lf 119311039013001) (lf 119311039013001)) (node (lf 958565) (lf 8560081971703559094304) (lf 958565) (lf 958565)) (lf 1035922481624170540))) (node (node (node (lf 872488965) (lf 1053958870097805396) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 981879282807259180) (lf 127005875298467) (lf 127005875298467)) (node (lf 65426780905495) (lf 5534689831825006821388) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457325) (lf 1071957877793341482) (lf 3457325) (lf 3457325))) (node (node (lf 7600842271574581133446) (lf 1026904284635496472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 954873084379824200) (lf 11745452199) (lf 11745452199)) (node (lf 107598678076773038304280612) (lf 6124994653782087483412) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359083) (lf 1071978771601277022) (lf 3359083) (lf 3359083))) (node (node (lf 100615985488019) (lf 1053942378832674844) (lf 100615985488019) (lf 100615985488019)) (node (lf 1876163) (lf 8634112164368642523208) (lf 1876163) (lf 1876163)) (node (lf 129207851638955) (lf 999900282413105174) (lf 129207851638955) (lf 129207851638955)) (lf 102265050595339)) (node (node (lf 720662262378037388) (lf 12483231784) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 6124994647185017716744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986864223) (lf 999917875270238240) (lf 7986864223) (lf 7986864223)) (lf 119855827861556))) (node (node (node (lf 22541666164741) (lf 1053962168632688730) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128457) (lf 12214517812) (lf 57727649128457) (lf 57727649128457)) (node (lf 1558297154224275530) (lf 7674521151578461880332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 972886382974910512) (lf 3162439) (lf 3162439))) (node (node (lf 10805715081) (lf 8412616101106624823320) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 1053962171786805338) (lf 12550824099) (lf 12550824099)) (node (lf 131407277777123) (lf 7305658332095684329492) (lf 131407277777123) (lf 131407277777123)) (lf 3408249)) (node (node (lf 101715094462601) (lf 900805695434719260) (lf 101715094462601) (lf 101715094462601)) (node (lf 98531217821732469624815622) (lf 1053958869091172436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943823) (lf 7453205266386399789082) (lf 16040943823) (lf 16040943823)) (lf 94567328481320)) (node (node (lf 270365) (lf 126450683002920) (lf 270365) (lf 270365)) (node (lf 7449862223) (lf 7453205256490795139080) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 972874287541518372) (lf 3260681) (lf 3260681)) (lf 119858982346842))) (node (node (node (lf 106507) (lf 128650914381835) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 1026930672914726964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 778331) (lf 7674584201973245181964) (lf 778331) (lf 778331)) (node (lf 3342673) (lf 118760813297738) (lf 3342673) (lf 3342673))) (node (node (lf 10403111059) (lf 954848888546983964) (lf 10403111059) (lf 10403111059)) (node (lf 1107986675685277846) (lf 116560715776084) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076870068535266394310) (lf 8560181044298291658772) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 8634103132980131954716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1477237857751474246) (lf 8634112179761805312100) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 130857454665904) (lf 7305649331493499338784) (lf 130857454665904) (lf 130857454665904)) (lf 125353654517800)) (node (node (lf 6644097059) (lf 1035922479140732972) (lf 6644097059) (lf 6644097059)) (node (lf 14027448521) (lf 972868788104249352) (lf 14027448521) (lf 14027448521)) (node (lf 3227925) (lf 8560289139485441769508) (lf 3227925) (lf 3227925)) (lf 125356808634375)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035937874518523976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544076450) (lf 900814489246040108) (lf 11544076450) (lf 11544076450)) (node (lf 981901281160872082) (lf 7674755336560062316552) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211559) (lf 8560199068592405823526) (lf 3211559) (lf 3211559))) (node (node (lf 1302673) (lf 774702702281457688) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 125352379449396) (lf 97318390292645) (lf 97318390292645)) (node (lf 15504023779) (lf 7674737324360576057356) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 8560289158177139441734) (lf 3490145) (lf 3490145))) (node (node (lf 85772108734610) (lf 954848888547082268) (lf 85772108734610) (lf 85772108734610)) (node (lf 1630403) (lf 954873080219074632) (lf 1630403) (lf 1630403)) (node (lf 15638241481) (lf 828753600967917590) (lf 15638241481) (lf 15638241481)) (lf 1035911484024225803)) (node (node (lf 1286173) (lf 109963377180712) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 5903624711100845686792) (lf 1663051) (lf 1663051)) (node (lf 991351) (lf 118759605141536) (lf 991351) (lf 991351)) (lf 94567329103916))) (node (node (node (lf 2483134469) (lf 126452897726550) (lf 2483134469) (lf 2483134469)) (node (lf 1035927981061849222) (lf 94566053756972) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248573974) (lf 6124985642184786214924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326257) (lf 1044953872215113770) (lf 3326257) (lf 3326257))) (node (node (lf 3288473613) (lf 102266796441624) (lf 3288473613) (lf 3288473613)) (node (lf 3288703017) (lf 1035937877672640584) (lf 3288703017) (lf 3288703017)) (node (lf 15638241507) (lf 972859992816402452) (lf 15638241507) (lf 15638241507)) (lf 3178861)) (node (node (lf 819742003801809030) (lf 102265051070492) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15369674953) (lf 1026937269984608340) (lf 15369674953) (lf 15369674953)) (node (lf 129207784521898) (lf 972886381230080022) (lf 129207784521898) (lf 129207784521898)) (lf 954848888546885643)) (node (node (lf 87971467526284) (lf 1026930672914726952) (lf 87971467526284) (lf 87971467526284)) (node (lf 1712269) (lf 972859992011096072) (lf 1712269) (lf 1712269)) (node (lf 3187075) (lf 8781650066171335786528) (lf 3187075) (lf 3187075)) (lf 125351036878859))) (node (node (node (lf 40134926082057) (lf 119854821228555) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 128655075131444) (lf 1400875) (lf 1400875)) (node (lf 12765570287405265141786) (lf 6272586616372495335436) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293511) (lf 972891880533131312) (lf 3293511) (lf 3293511))) (node (node (lf 14027071633) (lf 8634031073187070640152) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461703188) (lf 126456051990630) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 131407277777095) (lf 7453250299084138692628) (lf 131407277777095) (lf 131407277777095)) (lf 3506553)) (node (node (lf 101715631349909) (lf 8486457122796149047324) (lf 101715631349909) (lf 101715631349909)) (node (lf 127007486189767) (lf 119854821228630) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411994831) (lf 7453250302382673575962) (lf 131407411994831) (lf 131407411994831)) (lf 12214140939)) (node (node (lf 88521223381137) (lf 1053962166686400552) (lf 88521223381137) (lf 88521223381137)) (node (lf 16040730831) (lf 8560009900915381501960) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 936849888569327652) (lf 3195149) (lf 3195149)) (lf 128655075131399))) (node (node (node (lf 1155211) (lf 837755302798655512) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 981901273039798324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14967062734) (lf 7305658327697637818380) (lf 14967062734) (lf 14967062734)) (node (lf 3490133) (lf 1044949475108126800) (lf 3490133) (lf 3490133))) (node (node (lf 14161240211) (lf 1053928081825529884) (lf 14161240211) (lf 14161240211)) (node (lf 1515702) (lf 128655343566934) (lf 1515702) (lf 1515702)) (node (lf 9076870068535266164902) (lf 8560226080294565445652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9060024331)) (node (node (lf 1270030489893355530) (lf 100067101212712) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 14564270279) (lf 666609718516678668) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 8560027928508030550048) (lf 811091) (lf 811091)) (lf 8053391371)) (node (node (lf 15235063971) (lf 900819992575541292) (lf 15235063971) (lf 15235063971)) (node (lf 14027399313) (lf 828759097586614280) (lf 14027399313) (lf 14027399313)) (node (lf 3227927) (lf 7674638259462424887334) (lf 3227927) (lf 3227927)) (lf 126456320278539)))) (node (node (node (node (lf 1597575) (lf 109960223457352) (lf 1597575) (lf 1597575)) (node (lf 15302230181) (lf 8633977040986658373676) (lf 15302230181) (lf 15302230181)) (node (lf 186924762046484) (lf 972891877848776712) (lf 186924762046484) (lf 186924762046484)) (node (lf 3326247) (lf 999917875672891430) (lf 3326247) (lf 3326247))) (node (node (lf 1433739) (lf 8412490000317058220056) (lf 1433739) (lf 1433739)) (node (lf 96768634470564) (lf 109963646517320) (lf 96768634470564) (lf 96768634470564)) (node (lf 15772475619) (lf 8781541968785162420236) (lf 15772475619) (lf 15772475619)) (node (lf 3424613) (lf 999917878088810570) (lf 3424613) (lf 3424613))) (node (node (lf 1237015) (lf 1053928081825628188) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1053952271081717832) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 8191102048734865047574) (lf 61030076801099) (lf 61030076801099)) (lf 85770966990876)) (node (node (lf 1279039888305635348) (lf 12214796328) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13893198019) (lf 7305577260705321746440) (lf 13893198019) (lf 13893198019)) (node (lf 974935) (lf 972886381901168672) (lf 974935) (lf 974935)) (lf 12483387444))) (node (node (node (lf 188423) (lf 128649974693899) (lf 188423) (lf 188423)) (node (lf 22542605918217) (lf 981879284820557868) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564360344) (lf 7305577262904345001996) (lf 14564360344) (lf 14564360344)) (node (lf 3506485) (lf 891813893100847152) (lf 3506485) (lf 3506485))) (node (node (lf 5435957257) (lf 900822190256619544) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 1035944474742407252) (lf 11879686289) (lf 11879686289)) (node (lf 1892455) (lf 7305631310497920057364) (lf 1892455) (lf 1892455)) (lf 3309935)) (node (node (lf 13745439023113) (lf 1053944577855930396) (lf 13745439023113) (lf 13745439023113)) (node (lf 47833655337027) (lf 8412697198885266473044) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315693613) (lf 8560199059796312801302) (lf 7315693613) (lf 7315693613)) (lf 1026906483658555403)) (node (node (lf 10671579287) (lf 116554004594728) (lf 10671579287) (lf 10671579287)) (node (lf 5436465223) (lf 7453178234893030866952) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 7674593222366639472676) (lf 3260675) (lf 3260675)) (lf 12483739783))) (node (node (node (lf 79791760605869319544422404) (lf 125353386246244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082665643) (lf 12482953268) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410684874907) (lf 8781343810401557757964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490121) (lf 1071975470382039088) (lf 3490121) (lf 3490121))) (node (node (lf 1543675923) (lf 981868289704280088) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 981894682412531784) (lf 101717107957911) (lf 101717107957911)) (node (lf 128108608413863) (lf 8560081965106489327636) (lf 128108608413863) (lf 128108608413863)) (lf 3375485)) (node (node (lf 119309428007061) (lf 1026906483659030556) (lf 119309428007061) (lf 119309428007061)) (node (lf 1035937878814244998) (lf 1053968763756265558) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927409) (lf 909828290133966874) (lf 16040927409) (lf 16040927409)) (lf 109960491499560)) (node (node (lf 88521290514576) (lf 1053968763756265512) (lf 88521290514576) (lf 88521290514576)) (node (lf 14966972615) (lf 7674584199774221926408) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 972886382169604132) (lf 3162383) (lf 3162383)) (lf 12214952056))) (node (node (node (lf 1155085) (lf 8486204919017992585240) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 116556286296116) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966964382) (lf 8560054939110678544396) (lf 14966964382) (lf 14966964382)) (node (lf 3424599) (lf 1044957171689521246) (lf 3424599) (lf 3424599))) (node (node (lf 46732801122323) (lf 837764099160244252) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515672) (lf 1053962172055240794) (lf 1515672) (lf 1515672)) (node (lf 57731273498697) (lf 8560289130689348747284) (lf 57731273498697) (lf 57731273498697)) (lf 9060679691)) (node (node (lf 120407194837147) (lf 1035922479140667432) (lf 120407194837147) (lf 120407194837147)) (node (lf 128107668906183) (lf 5903588682303826657288) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023651) (lf 7674593220167616217120) (lf 2023651) (lf 2023651)) (lf 900814488306286599)) (node (node (lf 12013887651) (lf 1026920782142144556) (lf 12013887651) (lf 12013887651)) (node (lf 5839167571) (lf 8560081958509419560968) (lf 5839167571) (lf 5839167571)) (node (lf 3490073) (lf 909828290939273254) (lf 3490073) (lf 3490073)) (lf 12483354744))))) (node (node (node (node (node (lf 548869) (lf 109960223178824) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 102266124812332) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107586627) (lf 999900281473581064) (lf 6107586627) (lf 6107586627)) (node (lf 3375389) (lf 1071957877524906022) (lf 3375389) (lf 3375389))) (node (node (lf 11611021453) (lf 100065759002648) (lf 11611021453) (lf 11611021453)) (node (lf 59926672416781) (lf 8053768244) (lf 59926672416781) (lf 59926672416781)) (node (lf 193520355377184) (lf 909828289194442764) (lf 193520355377184) (lf 193520355377184)) (node (lf 3473755) (lf 8191264204709729747014) (lf 3473755) (lf 3473755))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816283967642) (lf 1053968769125007462) (lf 102816283967642) (lf 102816283967642)) (node (lf 66527500738633) (lf 7305631311597431685142) (lf 66527500738633) (lf 66527500738633)) (lf 102264783036440)) (node (node (lf 120407194820755) (lf 109955995041832) (lf 120407194820755) (lf 120407194820755)) (node (lf 14564270217) (lf 7453115184498247565320) (lf 14564270217) (lf 14564270217)) (node (lf 1728691) (lf 828759099197227040) (lf 1728691) (lf 1728691)) (lf 981879282806915083))) (node (node (node (lf 1597587) (lf 1026937269984591883) (lf 1597587) (lf 1597587)) (node (lf 1324114368224616454) (lf 8486457131592242069548) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 118761551708308) (lf 1071975467697684488) (lf 118761551708308) (lf 118761551708308)) (node (lf 3309867) (lf 118759605223466) (lf 3309867) (lf 3309867))) (node (node (lf 1433759) (lf 954846689523826712) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 126456320933990) (lf 11879702699) (lf 11879702699)) (node (lf 1876069) (lf 1044953870201847820) (lf 1876069) (lf 1876069)) (node (lf 3178857) (lf 1071975472529522768) (lf 3178857) (lf 3178857))) (node (node (lf 1252047976952643590) (lf 100066027814940) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1646787) (lf 8486529204579442917448) (lf 1646787) (lf 1646787)) (node (lf 13355929156955920744490) (lf 891813891356016662) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 85765396856843)) (node (node (lf 88521223397517) (lf 125356808634408) (lf 88521223397517) (lf 88521223397517)) (node (lf 15772377291) (lf 8559955857719852957704) (lf 15772377291) (lf 15772377291)) (node (lf 1693419988264583272) (lf 972891879459389472) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 5771788295))) (node (node (node (lf 1368199) (lf 1026940571136852058) (lf 1368199) (lf 1368199)) (node (lf 26940786647049) (lf 12483739700) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232909905995) (lf 8559955859918876213260) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506497) (lf 1044936280431722544) (lf 3506497) (lf 3506497))) (node (node (lf 10805715085) (lf 1035930179077980184) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 128655075131478) (lf 12550856883) (lf 12550856883)) (node (lf 61029808136231) (lf 828752501322055700) (lf 61029808136231) (lf 61029808136231)) (lf 3424627)) (node (node (lf 119307280507029) (lf 8412616103305648078876) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630687948871) (lf 1026937271326900308) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 1071975468637208598) (lf 7449927759) (lf 7449927759)) (lf 85770967646236)) (node (node (lf 2214830105) (lf 116556286296104) (lf 2214830105) (lf 2214830105)) (node (lf 7449731147) (lf 6493974564656153624584) (lf 7449731147) (lf 7449731147)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761)) (lf 116560447463508))) (node (node (node (lf 109961364447366) (lf 126452897874022) (lf 109961364447366) (lf 109961364447366)) (node (lf 102816082649251) (lf 12483231796) (lf 102816082649251) (lf 102816082649251)) (node (lf 999919527894007962) (lf 6272631652368769122316) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178833) (lf 1044943977549987910) (lf 3178833) (lf 3178833))) (node (node (lf 10403094675) (lf 100066027438108) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 981901279482298452) (lf 135801968320663) (lf 135801968320663)) (node (lf 135805726941351) (lf 7674737328758622568468) (lf 135805726941351) (lf 135805726941351)) (lf 3506557)) (node (node (lf 6789122479188201341064) (lf 8634058096983858167836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 44535120453641) (lf 1026940569861783642) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908913) (lf 1071975468905644058) (lf 1908913) (lf 1908913)) (lf 119855827861544)) (node (node (lf 2885984291) (lf 94563771777068) (lf 2885984291) (lf 2885984291)) (node (lf 5436465225) (lf 828753600028393480) (lf 5436465225) (lf 5436465225)) (node (lf 3326223) (lf 999917875538673700) (lf 3326223) (lf 3326223)) (lf 12483354710)))) (node (node (node (node (lf 286739) (lf 1026930675263766600) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 1053944578929672236) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295916691) (lf 972886380290555912) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 8191246172719034187814) (lf 3522845) (lf 3522845))) (node (node (lf 1216014781417340934) (lf 1026904284635398168) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 11068532859376786292748) (lf 119854821228596) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6913040483) (lf 1044936278015803404) (lf 6913040483) (lf 6913040483)) (node (lf 3375457) (lf 8191291226307494019142) (lf 3375457) (lf 3375457))) (node (node (lf 117108257235091) (lf 100066027536412) (lf 117108257235091) (lf 117108257235091)) (node (lf 1597507) (lf 8043735289215570313288) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 8560009908611962896406) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 83571944112152)) (node (node (lf 8043492070650799079562) (lf 128649974415400) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128107132035209) (lf 8559919828922833928200) (lf 128107132035209) (lf 128107132035209)) (node (lf 958549) (lf 891813892027105312) (lf 958549) (lf 958549)) (lf 1053936877918584839))) (node (node (node (lf 1409359877) (lf 116556286296071) (lf 1409359877) (lf 1409359877)) (node (lf 127005875364007) (lf 1026915279752052780) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104422856248672326) (lf 5682263784414951669772) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178801) (lf 7674737340853250474026) (lf 3178801) (lf 3178801))) (node (node (lf 1187857) (lf 1035911484024455192) (lf 1187857) (lf 1187857)) (node (lf 16040452267) (lf 109963377295432) (lf 16040452267) (lf 16040452267)) (node (lf 13134604255219359170596) (lf 828744804740546580) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3391851) (lf 1071984269159415912) (lf 3391851) (lf 3391851))) (node (node (lf 6715326495144419672198) (lf 100066028093468) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15369674947) (lf 1035937873511891016) (lf 15369674947) (lf 15369674947)) (node (lf 130857656139978) (lf 1044936278686892054) (lf 130857656139978) (lf 130857656139978)) (lf 102265051504668)) (node (node (lf 87971467575444) (lf 954873077803057192) (lf 87971467575444) (lf 87971467575444)) (node (lf 1712331) (lf 828744803935240200) (lf 1712331) (lf 1712331)) (node (lf 909407) (lf 1044953871544025120) (lf 909407) (lf 909407)) (lf 119852807651339))) (node (node (node (lf 40133852209157) (lf 1053962166686400523) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920940892388331929636) (lf 119858981978164) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1558297154224275482) (lf 972859992279531532) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 8191246178216592326704) (lf 3211591) (lf 3211591))) (node (node (lf 11879456905) (lf 8043735262827291246616) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 119858982223962) (lf 12550824083) (lf 12550824083)) (node (lf 128108608643271) (lf 7674593213570546450452) (lf 128108608643271) (lf 128108608643271)) (lf 3424633)) (node (node (lf 119307280507017) (lf 954848888681562140) (lf 119307280507017) (lf 119307280507017)) (node (lf 98531217821735768226848774) (lf 1026940568519524438) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943791) (lf 7453223280784909303834) (lf 16040943791) (lf 16040943791)) (lf 9060122664)) (node (node (lf 270361) (lf 128649974693928) (lf 270361) (lf 270361)) (node (lf 14027448523) (lf 7674566185375712411656) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 8191147092427720228900) (lf 3293449) (lf 3293449)) (lf 125356540198919))) (node (node (node (lf 221195) (lf 702645107438092312) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 1053952271081603124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778327) (lf 972867688861040652) (lf 778327) (lf 778327)) (node (lf 3375445) (lf 999910180299456586) (lf 3375445) (lf 3375445))) (node (node (lf 12013723795) (lf 981870486713860124) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 119859250413654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266394278) (lf 7674755343157132083220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408255)) (node (node (lf 7969822190145161576584) (lf 1026906485001322524) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1477237857281687560) (lf 1035953266674679908) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 974947) (lf 7674584212968361459744) (lf 974947) (lf 974947)) (lf 126452897726504)) (node (node (lf 11208532131) (lf 1053936877918650412) (lf 11208532131) (lf 11208532131)) (node (lf 1712335) (lf 8191102041038283653128) (lf 1712335) (lf 1712335)) (node (lf 3277077) (lf 828755801064947750) (lf 3277077) (lf 3277077)) (lf 125356808634379)))) (node (node (node (node (lf 1138823) (lf 1053952271081603079) (lf 1138823) (lf 1138823)) (node (lf 125355869642914) (lf 8043681230626878980140) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 972888579313844232) (lf 1744981) (lf 1744981)) (node (lf 3227943) (lf 972891879862042662) (lf 3227943) (lf 3227943))) (node (node (lf 1433745) (lf 837764098891808792) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 1053968763756265524) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772459235) (lf 972886380558991372) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 8781650087062056714310) (lf 3514795) (lf 3514795))) (node (node (lf 116558434312338) (lf 981870486713958428) (lf 116558434312338) (lf 116558434312338)) (node (lf 1663171) (lf 981894675970048072) (lf 1663171) (lf 1663171)) (node (lf 128108541542600) (lf 7305658333195195957270) (lf 128108541542600) (lf 128108541542600)) (lf 1053925884748972056)) (node (node (lf 18143888236565) (lf 116560447045672) (lf 18143888236565) (lf 18143888236565)) (node (lf 12175256455500754599946) (lf 6124985639985762959368) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147495) (lf 999900283084193824) (lf 8121147495) (lf 8121147495)) (lf 12214919220))) (node (node (node (lf 2483200005) (lf 126450683002891) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981531652230) (lf 8412697176895033917484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307448473) (lf 6272559594774731063308) (lf 119311307448473) (lf 119311307448473)) (node (lf 3391797) (lf 1071975469979385898) (lf 3391797) (lf 3391797))) (node (node (lf 5435957261) (lf 1026920780799967256) (lf 5435957261) (lf 5435957261)) (node (lf 3288670225) (lf 109963377573960) (lf 3288670225) (lf 3288670225)) (node (lf 15369789605) (lf 8559964871516177481748) (lf 15369789605) (lf 15369789605)) (lf 3195245)) (node (node (lf 819742003734659206) (lf 981886983817871388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1876181) (lf 1035944469373567060) (lf 1876181) (lf 1876181)) (node (lf 1071985919098699946) (lf 8191246163922941165590) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85770967367708)) (node (node (lf 10805829787) (lf 1035937872303685672) (lf 10805829787) (lf 10805829787)) (node (lf 13960298636) (lf 8191029983444245594120) (lf 13960298636) (lf 13960298636)) (node (lf 3195139) (lf 6494001601647080685604) (lf 3195139) (lf 3195139)) (lf 128651921014836))) (node (node (node (lf 79790579942186610048679940) (lf 119856096542810) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1342096881098178570) (lf 12214796340) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 122610245066955) (lf 828747003226963980) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 8560226095687728234544) (lf 3342663) (lf 3342663))) (node (node (lf 14027202705) (lf 954846691940007960) (lf 14027202705) (lf 14027202705)) (node (lf 11363716796102272647188) (lf 128655075246186) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 131407277777063) (lf 828759098391920660) (lf 131407277777063) (lf 131407277777063)) (lf 3539321)) (node (node (lf 119307817394325) (lf 8634031075386093895708) (lf 119307817394325) (lf 119307817394325)) (node (lf 127007486173379) (lf 1035953265466703958) (lf 127007486173379) (lf 127007486173379)) (node (lf 1076488969238724782) (lf 8191120065332397817882) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 12482576395)) (node (node (lf 725166411895472272) (lf 119854821228584) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (node (lf 3244301) (lf 118759605174308) (lf 3244301) (lf 3244301)) (lf 128655075131403))) (node (node (node (lf 1269899) (lf 7379400274593406222360) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1026937269984591924) (lf 1417261) (lf 1417261)) (node (lf 122610177917086) (lf 7453232280287582666764) (lf 122610177917086) (lf 122610177917086)) (node (lf 3539285) (lf 122060287705182) (lf 3539285) (lf 3539285))) (node (node (lf 7748434236364146507923) (lf 85769960357916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416630936) (lf 12483231830) (lf 12416630936) (lf 12416630936)) (node (lf 9076870067985174806694) (lf 8781587009179482718228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12214919179)) (node (node (lf 1270064574753816586) (lf 102266124468264) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 15638012103) (lf 122060287156318) (lf 15638012103) (lf 15638012103)) (node (lf 811059) (lf 6494001599448057430048) (lf 811059) (lf 811059)) (lf 94561490010123)) (node (node (lf 11476983971) (lf 954863188104085548) (lf 11476983971) (lf 11476983971)) (node (lf 1712273) (lf 7305703361494888349704) (lf 1712273) (lf 1712273)) (node (lf 3277079) (lf 972874287675736102) (lf 3277079) (lf 3277079)) (lf 128655343566855)))) (node (node (node (node (lf 1204363) (lf 109960491892808) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 900814491527741484) (lf 1368103) (lf 1368103)) (node (lf 14564368595) (lf 8191291192222633558024) (lf 14564368595) (lf 14564368595)) (node (lf 3457321) (lf 1044953871946678310) (lf 3457321) (lf 3457321))) (node (node (lf 1695883) (lf 8633850929201975492632) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 116560716283988) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15504007363) (lf 8560199054298754662412) (lf 15504007363) (lf 15504007363)) (node (lf 3457381) (lf 1044953874362597450) (lf 3457381) (lf 3457381))) (node (node (lf 1252013892092182534) (lf 85769960456220) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 14161600707) (lf 109959216545864) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 8560036930209727168534) (lf 61030076604459) (lf 61030076604459)) (lf 774704900767711239)) (node (node (lf 1279039888305635340) (lf 109963645616168) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14698537163) (lf 7453151213295266594824) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 8191246169420499304480) (lf 7986798679) (lf 7986798679)) (lf 109955995041799))) (node (node (node (lf 319495) (lf 9060679766) (lf 319495) (lf 319495)) (node (lf 57727112241189) (lf 8486529189186280128556) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311240331416) (lf 7453151215494289850380) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522869) (lf 909828291610361904) (lf 3522869) (lf 3522869))) (node (node (lf 3288604689) (lf 954865385785163800) (lf 3288604689) (lf 3288604689)) (node (lf 97318457409680) (lf 1053958873251922004) (lf 97318457409680) (lf 97318457409680)) (node (lf 61029942616135) (lf 7674566191972782178324) (lf 61029942616135) (lf 61029942616135)) (lf 3342703)) (node (node (lf 18143619768329) (lf 102265051349020) (lf 18143619768329) (lf 18143619768329)) (node (lf 47834058006599) (lf 8634058127770183745620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639370194860933164) (lf 972891878788300822) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 1035913685262712860)) (node (node (lf 14966579355) (lf 981901273039798312) (lf 14966579355) (lf 14966579355)) (node (lf 6376005711) (lf 972862191034384392) (lf 6376005711) (lf 6376005711)) (node (lf 3293443) (lf 972868789983297572) (lf 3293443) (lf 3293443)) (lf 12483739659))) (node (node (node (lf 79791760605869320014209030) (lf 125352379449355) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 129204361732267) (lf 119859250413620) (lf 129204361732267) (lf 129204361732267)) (node (lf 122060489244874) (lf 6125039685380314759180) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162443) (lf 8560289146082511536176) (lf 3162443) (lf 3162443))) (node (node (lf 1812111379) (lf 1026904285978066968) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 1026930678686318664) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407143526599) (lf 891813891221798932) (lf 131407143526599) (lf 131407143526599)) (lf 3391869)) (node (node (lf 101715631349897) (lf 1035913683047989276) (lf 101715631349897) (lf 101715631349897)) (node (lf 1035941177416278150) (lf 126451891093590) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958097) (lf 7453376403172240179226) (lf 1958097) (lf 1958097)) (lf 116553870016519)) (node (node (lf 88521290481808) (lf 126451891093544) (lf 88521290481808) (lf 88521290481808)) (node (lf 16040714439) (lf 972867688592605192) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 8191246171619522560036) (lf 3211535) (lf 3211535)) (lf 109963646132296))) (node (node (node (lf 80999653353768227677749252) (lf 8633778871607937433624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 119852807929908) (lf 59926403964965) (lf 59926403964965)) (node (lf 122610177917086) (lf 7305703363693911605260) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490135) (lf 1071978769453793374) (lf 3490135) (lf 3490135))) (node (node (lf 29139004497941) (lf 7379472334386467536924) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 119859250659418) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273498665) (lf 8781695095570539806740) (lf 57731273498665) (lf 57731273498665)) (lf 702645113813434392)) (node (node (lf 102814874558611) (lf 1053936877918584872) (lf 102814874558611) (lf 102814874558611)) (node (lf 128106595147913) (lf 6124949611188743929864) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023635) (lf 972868789714862112) (lf 2023635) (lf 2023635)) (lf 900814492534374444)) (node (node (lf 15235113123) (lf 1053942379906416684) (lf 15235113123) (lf 15235113123)) (node (lf 6107603027) (lf 891813890416492552) (lf 6107603027) (lf 6107603027)) (node (lf 3195163) (lf 936849888703545382) (lf 3195163) (lf 3195163)) (lf 12483231755))))))
set_option maxRecDepth 524288 in
private def p31015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e5a1b0c04906c13e960dd847c8c373e9430d4ff188de28b2332c6410cc93fbe79982289fdb01b405a8283006a01fa2dfc0150b7e186a7f5c0dd0276047a7f4c077037e3f727f3c20d1d813f960f782169ed70d947b54fe38c42096a762c0791d893f86157855680cb010c032444b88963b1a2f1c51300c9023e2f1808e86ff0dfc0324fdf81ae0f440564fdd81ae3f6e1e980ac8d77184c04145ef8d7617ba7aac03b011e00ec7aa4fd984ee0ae27ebc0711ee53c8e32685c68bbb023c79185dc9fab00ec03985c11f7d3f4e77e84f69fa3011c1bd84dd06bd3ece1888fb29f9f11bc5a94f579eae023a330c6db0cc13f3603c82a701593d6601d808f0bba1b642e3805b000a3eb2328c2bd015904860478f590241178604785dd0bc21b6436485c70ca2016400383489f9703247e443ad80f60eb27e4c047055202b27e3c06f01c23dca7ddcfbb07593f1601680829f87172c3114fb181760f0c7d84fbf877600ec1888fbe9f8300ec7dfc36706953ef605d83c909863ec27dccfb9011d3eee00e80ac9e733ce40474fb98bc2172c02d45e78bce023a21dc42508753ede01d813f02413ed628882189f67147c1cd466b8b9619aa7d8c24d06d216ee01d85ba9f5f17740474fad9e660892362c6e10d8a15ea7c6cf8d0c353eae01d823d0062015a7d4c13f01723d861208f3f80763d84346861b0446003c0028f3e9ec300ec2e785f91ec13d5e7ab82269e8700540478f430b6d189e34686269e8b01e47a24133808a04ca7d3c1f10541195e32086569f4b1a3430246138c26023a7d1c1f10429177e2ef808e9f4323541864f9f81920afa7cec15505f93e6e01d80b100fe01647ccc5cb0bad3e5e070811e9f2b1014235844e9e5b011c796425780e2095a7c9cf83049e187c3694f838b163e0a7c8c2b50619176e33686410bb50d6602483d1062a0d627c7c6271f1b1a342ec4f8b81920a6c15f408b80ea032414d808a91ab1b3c32248b191aa22c453d81011239235646a80ff0206255a46ac8d5020e21fa2dfc68d0b7d3e2615482308b4f169c7c3c5ab0d9a1b8436f461f8d82187a2d4c58b07fe16a22e2c5c50ce93cb61548f2c9f0b3c1c2424f838b2a169a7c0c6ef0d071b843414f7f8a8213ba7bec47315091b3e36886ce8bcb17940474f7b8cfe1a5c37846718dc219c27a7c0c71e9d3de61ea80ac9eef03142e14621811e3d0c3104f7583d2131c11446178d92185a2e5c6c90b953dbe01f82411edd3dce01e808f1eb2049a7b8c0d503bd18c6310863105713dbe01780568bab1b6c2ea462f8c5e0ae2763c57b0b563b1c3614f678db618827abcf570c2d3d4e01f8f668c27177436c85d28b8701d404545c18cae023c2e185e68b6b184c30d85b50b82171c32a8f529edb178404745bb811e17742f085b50b76171c3288f539ea6016a7b5c08f069617847b4c6c90ca13d9e0f482249ecb0c4421583509ec703847ad4f6180ae000c08f46318db618c27afc07b079e02b27aecf59011d3d6e7aa808e8beb1b242fa4f598bea3d5e36485e09eab178c779811e8c6717043194f53800e0d2a7a8c54313d93d3e03a81ab011517c636c85f080c304e40304f4d807a00c405c813f1e97015c797c08f1e5e171a301c6bb0c053cee79d86129e931b643094f47808601822ffc6db0bfd3d160f882748c9b1b643264f438db6177a79ccf390bc9064603b81909e83025415f45f78bee1aec30c4f3f823e015c79ec5f11e771b642e345eb8db617aa772c07b1dc93ce61118f378b82186a79ac6ef0d5f1b843574f338c36023c2e085e49e6307a4111462f811e18bc797c6d90bb93cb60f7823080cf010c0334f2b9d761692794c049062a0d72793c02904291b7636e85aa832701dc0c941fb83f207ec2c445a9883619d42d485c58b8a1b520e4c1c909093c962cb85010b4918de37086369e4716d433383ea9e4303540ee459f8b3e0d0c2174f1f815611f2774c5ab090e3ba436f4f1d8ce23ba637086908c730b542d58ee90c713c6e2c585a88d8f1b1c2bd4f198c1619ce36886728d031a0437686068bfb17142fe466f8cde3c5e37686809e2b1a0437686ca9e27034c15f46798dda19e2788c303060a0b341374f0f8da218e2786c2ad04dd3c2e2d28f0989063c1e36786d10d253c162c783fd08313c0e0f981f1060d3c0602180cf00c13bfe021839100cd3bf603d83d7063a0eb277dcc1d06ca303a77cc2b90c261b643174ef7812a026423b415380920d62031c043019a054c0314ef58ca63bce35d85f69de3133c26c85889ddf027c052802a9ddb16342598eeb8b561a74774c6d10dc507d60f981f50b113b9e02483d706b13b961ec83ac9dc703ac20a4ee1837611da76fc02702313b7623684869db70334021815f00c13b66066804302c20e1c0314ed782ae110a0f0c093014207720edc1e1012a076a76ac043071e0192769c0a703b93b4602180cf00c93b3e021838900c9075e0dd81d688f30f440248373062a0d6a23ac479015211d21c1c04301a20e0c0324ecd808603441c180629d971134764c5ab0d023b1e37686dc9d8b0abc1384ec383ee09b2760c58b0b4e12b475fc6cd0d371b8434d428d851a16ac31686c10dc93af607580f5035d3aee36586eb8dda1baa75cc58b0b3216a275bc0f5031d3ad6206840f00553ace2358eb1880a11322d2c58b0b49) (ReplayFast.packedGroup 6 0x31c62050af8a3e188a856c1e900fe3e3c12b466b8cd60faa345c6490d1542ae7cc807ea1531a5436f4f21816200b479081950101429e1d78c3ea14b03740708c2ea14703cc0c950a18b6e1722090c03d02413f0e7e18256a13f12e410c41e783ce09f412b509d893e426e2d0858884b3079c13c8258a1330f2c25f834aa12f06f4076813690b70f5c42d4f5d9eba049284ac5252127095418050918ade16c2847c2c70601423604481b4a1171bac2d8505187fa106a434c6950de1218e28485a483430684434485b863a0d6a425c6750dbd1fd623684848f17102c21341a183421b3483347418a7241420d0c82b0fea216c29e878b0d060684431884b0c121d02431c06f00e641ca415c58b0d511fd603990670d9a1a0c03781a1066e20ac81f884b0d961bac35786710c1201c420c83fb0aea421443185270a761e2c3a0c7f52116412c3a0508b811242260c181b2a10b165424b83a708be4214297508788de1212842c54108d216c2841c6b70d66149a840c18320ff0e9c232507d84ca0c1a83dd071083541e624b852ea0ef0e9c22f50758c1a1b7a834c691090520de0c18460834341a40d04715893600aa0d0c8371056165478d86cd0daa182434a848503421d0408981cf0e29068607c806f00da0682839c46d08a120de07c907308360ff441b50738b2a41c633a906f8daa3c6a836c3ff0d0a41ae339841aa0d311bc41b50678b2a3c6a832c3e50905418e0e283e509154186205845ea0bf15fc22f46518576194282ec113084d416e08381a0a0b31acc35b505784ca14c282ac2650601414e0f8826ea0a301cc03890408d631b3c358504f9f0e3c6a826d0430c15412e037806d209307340cf50479f2a411634290438d9e3c6a820c4910a4d40fe1ff8452a07b00fc32a8f691e6e40ee7b6800b044940e603983c70cbd40de03a80c7015940d618a837502a540ce126903186220da4791c34b1e46016a7edc1bb01aa3f6a817c03d08561b2477a8126a05700cc01e80b320563fac816c5f10ba540ae0cd807ea053127429750279e460162812c1bd01da063275bc4591d6d408e25f85489d9f033c76745bf8b7e0892810c1ab03b5407e1c680689feb12947fa4e99888a11da743c3d308f93a0e74383bf07923a0a743ce99077a3a1a190c4df09ca162218fc321063e16227f1c0711fc53cee79d8224a03b3e5c2fb8222993f15a464f501b87a20d6a80cc1e51f56405e79d8222a02b0ddc1ad50139f320202808c14d1e01403e15582bea01b0f042ee4611858e0c1a108c1e704b21844108500b8a9a02b2804cf570671401e1ee8360a00b125c29a50038bda175a800c31507ba054a7b2c02d01623d927ffc4b70b113ff61c380669fbf0f440a94fd58bee08a200acef300293f1618a81529f83197c2f385c70cae016c00383489f6710ac0934fb1862a0d821afc3df06bd3ebe1ef80ac9f5b0c541bb83389f373bac2584f7589720ce27b2c07f1f1e09627abc31b06321622318c0571e7a3fea311c27903ce18c412c46118c22188a376c6df0d2a120a374c0e502611b9e09f8ffa85e30d8c22042e985d2160417846bb80da1aea372c03f1f591b8e01f8f568dc301cc7d846db87863f522dac0410b691b660398fb28da301047ba46c9878a3d92363c06d1f35178e02185e286ff01241bf46c380923f7a360c3bd1f811afe0368fc480b700ec02d40578076015a02ec03b00b9016601d805880bf00ec02f44af8b1a12ba258c58d096105d60378174844700fc111408380da020a12cc07104b105de0378176869b01041a6434b80820d2a03fc06d00fd0e660398398869301041a4435180820d421a7c041069d08a601f8228844b00fc1124227807e089a093c03d024d048e01e8122824b00f4092439780e60e5a040c06d01010b5e2c882d685ab164416a42d98b220b6220ec58f0839106e2c7841a85a71644169425b80e2096a1cdc073073510662c784188967163425944ab8b1a12aa256c58d09591af636886c68cfb1b4433e46598da2196234ec6d10d391aa637086c28c531b8431446098dc218222dcc6c90b711a5e36486a88c231b2430845ed8d9217b232fc6d91f5d16ce36c85b28c971b6432f46498c96192231fc64b0c7d183e325860e8d2b1a5c34a46898d2e1a2233fc6970cfd19d634b86748cbb1a5c32e460d8d2e1832359c6c10d651a9636086a48cb71b0432d469f8d821a7a2bdc6ed0af51ab637686ac8d471bb435146418c821afa336c6410cd91a3634686bc8d571a3435545bd8db616f22dbc6db0b6d16ae37485aa8dbf1b9c2d546c38dbe16aa35bc6e50b551ad637185aa8af71b0c2bd453f8d6a14fa2dec6b70a7d00562de80148b7316e400a45b78b6e00522d9c5b300293cc601f8f309ff7038408fc03d023d3fe60628f469fa30f447e84f89808e3e22786c0791e1908c602382308473011c11c4235808e08d2119c047046508de023823684eb01e413a426d80f209b2137c07904dd09c603c82709d8701e4761427380f209ca1adc04906b504be022812e826f011409b4069808601a2098c04502613ade03b8eb6831f01dc0c7418d80ee06321aec04906b90d7e024835e9dcf0c747734ed581a23b527fbc2770429037e03780df032e05d27fac4a3005518b6360862c9edf02ec7b74135808a04d27f9c0c500c3010c0304f97807e)) (q (ReplayFast.packedGroup 6 0x15a466c8047199a09048b94cbf887617bc2b2919b197e452c6644cbf808e333c0228cb309f208f465f8cdb0dea1dcc7c1855d0daa33dc34a83cb1e9a122265fccf3008e333c0228cb323423ea465f51a18142024c60c519b808e333c27c84b9199208f48b9c7731eeb3c247c1443b8bde012421d8ce119be0da42b28ce4887710ec7ba915982ae45827bac5ef00923dd42b28e729eeb398c1b48e7888770d8c0228f75027210ec695813f1b293dd62f78049008e01147ba8e631a5638047398d9506d202e473c85691ec2390a7bac3631be9393e00e8f749c1f455c8ac4d618092011c6fd8245229a15a473345ef86c601245e085ef1cc6358466f8df5884a10e26b0c5ef00922f040218bff06d6011469383e9027a037486a8d609bbf17c408f4dd38216105c21c4d61808601245ff80451a4e04f473380471bf63eac6e98c998972452a2f7cbc1009201142f7916f1a6d17be5e08df5014a028402485ef176f11f4675470d89720a6c10b45ef86c60fa45e08bb70e1a45cc21c841702c604e40508049003200bc06e916f1b3e107c8018c990bde06540cb8d610766117c0c745ef808e0124707802f0146042c2f785cd1f563dbc6ef8f8b1c9d400e0cd90029a97466c6a5819918c5466e0cd819718b145ce05280a123351c366fa8bb706d62f041b180a501420124022844122e634d46748477027a1e2c38c870f0e1a467e7c185c58b8a3c126fac0a1012637d48cec15503bd37d605280a11bea05748cdc47d22e546662bc8573085d37d607c8bb706d62f041b184411bea1c6438785991f061b3436586370cf21c0c16a8579085d465e02480451a0e04f465e44ab89563e0a8cac6f50cbd464e2ca85b0a3230e9c297518f808601248b78c10a31b116c23d518b86c610e25e0c367176f0f9c1f48363014a0284022804300722f0423e8c23180e2edc2208439083e04e40ae845f174a03747ad804300da0ecc5c64c1982c6077a5e9c41f08712f0605280a1008600e423d8c23180e30645e0806f0bbe17fc220815d02c62e9406f8bd29833010c05280a108f601145db80390032063c220813902ba058c0da8ba50766037460c80731eb546260ae8440a30f17d409251858d9a460e31b82d2a2d30284049813903be45a2801c0812006042a8c0c04300da01cc5c183b3180145fe37d8120a2fb1a6c33d517b8092010c5ff83651811432e33890ca9e47004c0028f22a2f301240218bd506ca2f2a8bbc049008614141a18c12a2d301140219168a2eb0d9c1b28c28a2e701240218c2306ce3a426fac049008a0d9c69a813f1b3937ce024804700862fa46dd82471be536f6023804317d636f41238df4a2e308ec11e8bfaa1eb43d4169516f814a45b6050847ca2d7010c61151699a0a45a45cd8045008604ec5d75169808a34140218bc89a0b341409f8141195d341665d813d1a09459e11485f7024d459600c8116a2c704fc6cb51618142024c0ef511d808a010c5db8bd302762e92845d08b0d1d2ff611d8bfc9963060c0d74cad8092011c022813f028232b465884c3196d446e88d911ca2bb0b1c179515b808e010c8ad915d22bf36f41228bdca2bb011c021823f04962faa8adc0470086308470d823d1bc94566023804317ce37c41238db8a2af090411e8dc6a2ab01140218d29180604fc6c95153847a30828a8c049008e453e24a84f2a29b01240218bff048238f28a5c01b0431452633c868ea28f173432983670692001c02c51458a5614b427645b58b6a08928a1c5830b0e08028a0c275227f0b1c181513d83ca089289dc0c500d144e61ef835aa26f155424e84eca26b026404b8556a267034c0ee5131816a3db222cc459032544be0fd82308cc70e642a4868d0cc544b62248176a25703840935129807a1792893c0c7034e170a892c3250b11448e154829703ee09ba890c0c500c919063208548a23f1adc359852291a3447c468887b0206254a468c0ff020e234288fc8ad1232040453b511d8dfe1c340838702a237446c39281030e65446e08080ff0f451d3e3a7876b040e1eca3a7c20f04161d3a88cc0470466008405644ab8d9a1a6c2555117892212aa875c5710ae643aa88ac3a1076d444e236844ca2230224150510f865200aa886c53d04160ad41494f3b9e76016a885c58b209d44267158c8f04f6391a883c6790861441603d807708c5440e8548484a20300547f550ff80ea007c03b8117036543f616a863f0dae3c6a87dc07500f2008410c82a2a1f3142476050f780ea01e415050f58d3e18ea879c0f9036543c634685e4a1df124425650ed87fe106a872c07b00ee4392875c41b05aa43a631f8676a1cf01d403b81b0a1cb102c23250e3805a015a266c4cd0b11438635b869f0955437e3598524a0630f0c81850dd8042086282cd0590a49436e236844ea1b3041c3ce506ba0d61ad2425c84b0831435e15681f70465435679e811ea1a70aa486342898b2218dc354828905b143460fe81ff0b11433e759846b219b1a0c865c6910909432603885e4a18f07bc11945b3807e07942d95015862a4052862c3c70622131c1a850c3898e0d3a860c073078a197a85fc24d1c0942f605a80bf16f942ee06981bb015942e6153829503e209b2776c4fd1dd942de2808eaf1c3e131c74950b59d7e1692859c4910961409e81383489f033e0422750b181aa) (ReplayFast.packedGroup 6 0x41ba5cac5c106822e541da8141017200bc02480390aca15ac2af8b99048a015c2e385c90baa1dac64e83af2072324a5ccc141005e326c728876b172f3e647b74b9586c617040248341008e2e541da8c74972b011402480471a2e03740a080b9005e400c20b84391c192e168c480491be608f46e446f58146024c15f45c1808601240228bb106822ffc2e086f51796037409d81230be62e146068b93890217ba5c2c04300922f2c5c9803317092e4e2ea804300922e143b5c19b0ed52e4604982990b852e161da8b84908701c40f485b68ee700cc3b5c0b301011bd602480432342303a32ec0b3200517062e0856506c617040218049181e304c21c865d0de91d9629d904e8deb1dcc28383370ed5197602480431826011c5f4850d22ee090c4338bf70ac613c22e0c043009230345ff85c1181e058c5e58481231d193e2d2865d06dd1706021804906c6110460744f58506020a1a0c6f50eca00646d48340887719c420d4341972a010c421843b008a0d042158b9119660da42b28cb686832e5421d884307921bd43b28047008a193c1b485c10aca32cc667834118820ecc677856719b601cc12080bb09ea003c7b943418aca00b4058834119b6028c0498039057e09dc35d4341816200b40238ccf0072006c12083410d76332413b84b9042d170632783c9008e33d466983af076a33c46238073062200b405885c106a2431467f856319ba090465691a119891706058807300721702327c043079202840238045007200645d08b91172e2eec1d783b5173e2de41888b99174e130c364864f0cc20e5c22284491726063c8d081b49733010c0238b970072156c2b48ba9173243147b49130977701b40398b7907662e7a5cac7650dea210c021836708760284049848118322e52421c6f50eca10ec05080930092210c5dd8ce70902306465e4bfd83ca088a5ddc6f51b4e1d92421c76506c610ec23483af0872107c22f833707ca11b442188530a0e3e0c32e836c8deb0124023804317fa1bd45ff8d610aca157c733877309e245b23b0c63f05b11bd65fe8363182e010c3b2843b0ec22e6c02183af18020ed45dd8c091c9e45642ad856917b61bd45e44bbb8622010c0228baf008e2f9c1e480a10072006426186c90c9e19841cb844508922eec0c7856b034a2fd485e824320791d8621d83c917fa305c1da83af0eca011c022803906d232bc3b08e711a5e38146478073085602c466b8e4719d204e46fa4cd7808e38140228d2f075e39c401c85631d024594862813918151d861b48bfd06c6305c72785691c1e1d843b981ed1f0532be1b48bfd06c6305c1da80470072332c61d8ce5005a02c47278cc7047a0d042b48cd6982f2ff40218765087601240238045084a2e6c66f8caf19960da42158ce5182e32ec8b0856902723a1466b4c17808a32bc0218b9b038a04fc0b3870e97fb1d94024804317fa10945cd8cdf06ce33825fec0430eca10ec1b18047008a2ff460b8ce1180634a46ff8369085639d472791591baa45546c98031047a02e402b85c70be2049260bc43b17fa010c3b28367173645642408bc897fb1d9421d804919be39848ac84811b1d1d9621d91ad0eca45cc8d88bfd0142024c8ce91aa97fb45cc60b80491d1a2ff42408d9c982f011c02283671c2e34fc72a8cd91d091d968d6843b182e15943b24e85879200e421586fb19d302ec120865f0242171c00180568ecb011c0228ce906d2396c70f87651a8933a60248047007200646748e4d1c1a02ec12083af076a3a1464b90c1005a174c2e3808100ae065409c81148ecb10ac1208764982f46b421d8049008e0114021803917f6303c5da8bed0792159461284c304860ebc1da8c1717161b2405a903ca36301248d88ce906ce33ca8d8c043174545ce02491731cc646be1b38e72a35b0124021856b0ace46a42bd8efb182546a68d391a8a357010c5e88481183946a602480431df630928d3c36706d23a928d2c1e90dc9468e11e9018a3370a0c35f8f9900ad462615982411be545ce0218c04a2db14043b7514b8b420bd21a0c1e505061aec04183410bae185c1124f39830644fa6fac42522c9369e2128da69b5310940ae81169b4f05748b24cfd9b520d9c6cf4ccd88fa308a5fec0a1012646725d2c049008e38322bdce8d06d63a4a0f6c6cd0ce210720f5c1ed03d615ea21dc04308762ff48b78ba49817194c7b48ef31eda00240914859898621644334bfd97fa0bf45fe843b008605748b78c2297fb0d8c021843b1bea301242cc5010a0e21625f8cbfd17e11bd6023804317ce302c5fa81e50796131c11d80bf0dea1b9232ec65d0da91d3e0e6874689eb00e479c443b89ea1d3c1b1918908751d3e3a784f90bde3dd46664cf78cc2185266cc0451a7e02840498139027e077c6d34ccd8e9e17bc023801b213e1dcc666823d048e385c2b48df6999b36fc6f182410ad237323a7c4f5087617bc1b180a1012601246668cd90e9e46248ce8d9c8e9f0d8c8c480b90092011c0228d351c1a3a3409f8245076a325c01680570b92175404086bf032a006408c82770092006c19b821b0e9e377266cc363009246247494ccd86c610ec27a918906d232fe052916d1d5513d665f84f506d245bc67e4cad807232b47a54bb78c6e0b6227ac0a5014201245db44f189ea15f42784cbf8bde32fc27c804919ce))) (q (q (ReplayFast.packedGroup 6 0x17c47a48fb706860cfc81d4b8386ce0da45c18b951932328a5cac19b017200bc01c801b1fd617cc2ea8ff700fd2e0e05c836906ce00bc06e804700722e545c18e1b0e1a37925cac0b906ce0294050804718f231b47d585c70be2176423e8ca0970702e41b18367005e03740cd8b83172a2ea402b4b958ace36f25c1c0b906c60d9c01780dd00721c345c18f6f1717159c6e54b8383362ec2386c06d0e19210e1b38369005e037402380391afa36ac4218c6500da02c464c8d6f0e1b07943868fab067a4282421c843193235ba421c0471afa00bc01c81e50766159c6d18d8b00e60c448508f6e8e1b02c47d585c70be2048a2f5c671083110b62e0842d0bd610ac41f45eb8b8217ac1a0813d06ce0374023870d2352385c2b38bbb1ca91c361b48565197d10b62e085eb06ce0da4386842b085a3c2a386c3410bd604f42e0836906ce03e402280430e1e3e0c0b486d5038a1a5424545eb8682170407c8045008617ac386816910860cfc387484380860d043868bd10072210c1da8b911715210e0218bd117263072386c5c10e1a46a41a080dd0bd6010c60e83bd0086028404981dd108600e47ad80c30ace2fea421c06d00de2e2c0d38bbe8e1b010c05080930bd6077405283b5171606541f281c5199a0d0401980dd0b8217642f985d5010202d4186848b0d2a191a2f5c043068204ec2f58bd085e30bc41a080f922d117ae09c916085e317041a080450086006c1788baf01ba210c60183bd22f62f042158bf317ea17ac019803717061c345ed45eb97ee010c1788363068201145d780dd1086300c2e083bd178210ac5ca85f30bd62fa48bd804717ce00e45d28e4f17b607942db831118020ecc5c180b702412e960218045175e03745d24bf785e246025f9c043008a2ebc061917e97830bc402185c110862f046014be985e2010c4218c0317262f22421c341008601141788baf01ba17041da8b8300660ebc60083c30622210c2f98b94908701b4023804317ce028c01c801b0cc217542db8843073207945f9851917b609bc13b8295010602d45fa4b9585e2010c1a08045175e170406e80a50142048c215847d180d2e46019806d0ed602cc30942f18b820d9c1b482f101622e4473a83b5191d2e4617880bb0b820d9c2b385651c810bc62e0836906ce011c1788b911bfe39d47d58c991ba92e461a0802f05e2015c5c885691932383a5c8c5c106d20bc41a080471c0a3dbc2b58e4685e317041b48367068200bc0518047008a00e400d85c70b92192c2ea82f11c0a34bc73a80dd075e0ed47388c8f07860c441cc80831086146413b826f1c550bc62e482f10aca2e441a085c106ce17540178b94974b105c5d2810a972b0ecc5f48c8897230d042e08367008a34a406e80471bfe17242f585c7005e0d8c01c8e6b00e60c442d988431baa38947278417021606545c883b6970b39fc737851f1c510bc62e385f10682011401c82f11b2a3fac69542f180860d0407c804502ce0bc22ecc42b024517062e08341008a01245c28d27027a011c6fd85d9005e2e54733836b048a39841da8c850162015c2e485d517d302045d2c19503c12e562e08b8500920d040228d27027a159473080bd008e37ec01c8b951cca0efc2b38e3d17d23dbc8ca85c6972b2e1402485651cc211a42f74b858bb217040248b9517ee39345fb85d90682170402480bb181e04f46068b85174a090464c90191bb92e160248b84981b303c0248c0d0af6325c09e80a10092011c7068f6f0b9217547904c0d981e04f405d802f00922e947b785c70b9217c42ea8c99192e13d46064c0f8092011469a4c0d8092011468880dd023d2fde8d085d8972b159c02491a10ad615ea5c2c3b50af517662e0834100922e145fb8d890bb201245ca85671b4117660248c630162011468380471af603e48cb80a301263cfc11e8d6d057e09dc14a8d85008e01246bd81e90162095c31385d90d7d2fde1a08049008a2e1468380dd008e35ec07c85c1232e2eee86a8f6e972b0dac1da8d9a970b2e545c28bbb0b820d040a083630092011c0228b931c1634cc7258f6f17623a325f4c049008e45346fd4bbb97760d0407c80a30126423415f4bbb970a2e542e08341028203e402280430dfe05a42e0834106c62e4c02280491a66011c7058141017200bc00d8bb11f56376c10a827705360a5464a90ad1c5d2ec606e8141005e2ea62e485eb1ba52e165ca85c10682050405c80930092011c0ca819b170a382c64a85c304ee2ea404582971bb638bc7d581e51f852ea602280491a66011c7058f611c952e161a0819b0b82050405c8049008e011401c836b170a345c6258d390766159c6988d2100e60eec5cf4b858032065405083410b820dac5d4818f033601241b18093008e2ec45d28c751c22170c2b383b31c1201cc1dd8bbb17222e147a68dba9777159c05280a1053a393c20f847d08bd2ec61a081950b820dac0cd80491762326c2b38fa918fd2ec62e083411762022c1b5804917d20ecc2b38bbb1bc201cc11e8f4c97d30eec1d98bbb8092159c7444bb186d6050405c804907662eec5f48bb107763a225f4c141017201245dd8bb107820eec2ac8e8a977701cc7b08e48976303740a080b900723d6a5d4c197028202e402480470072352c6a98d630766357c2b38073077635645cfcf2f1edd2e662cc842f0cfe) (ReplayFast.packedGroup 6 0x1ec1ca802b0f6e327439d8c690e8520960158805806e20123d1c07b072a0ccc01587a3105a20942c88c68994301140218169223631da64ec10719363c6420e4c9b839a06723dbc7b318d21eda64cc1cd1b69325e0fb82ad04e9325608381cd1975324e08381cd1981322604b809504ea00940c64c8581ce0462640c2a518ff07c410c4c7b94ee29ec63cc58d18d314e46344c77998233cc2408cf898eb106c636c57905a931a624890828d631ac47c14c658b2a413a631cf871f05318654a85391535317e3678f82970307345c04c4f836e0772331c3c70cc531361e19032989702f48a34c2180da44c260ec03f1ed91b6e1e5902289eb02f436d4035806a13d260cc539222d305e1e590c28db30f0c36c46c980821b22363c02d0d8d2ebe0fc8bae982b06fc42c45c1819217023b5c0330ed5304e29c90b28bc703142f14c0f807a3faa35fc0b10d7d11660df8458981b06fc75b4c01855a3b0a5fcc4c70b692fde0c1846297e7060c5f4c4610b0e0c1a5eec3e1055e02b25e6c3dd20692f1e1078290978303e416c4bbf83062e225ddc1ef04612ee616382ea8e9708343a54bb3855208da5d8c025043117862f08001001a409a5d7c2db04692eb60f7823497571ac478d4ba98b0a13ca5d2c49709752e7e09f8f3e972f02ec2da4b959e7a01622dacf230b692e4e0f48228972334146024b8f8b421254276457b8af63bea5c6cc250af7469c2bd48e3805a238a22cc0f508b12e2e14a84b903e2085a5c4c40b08c12e1e05b83c10d752e0e2c48f5716ff12840154b7d8b2a3cac2d844d589aa44e25bdc1f71e19238e05890ab00ad21661ec918c9087128c1d2852e8ee71dcc42188f9041a241a421c207041624623b9c8e311e2083c472470d81a6077a353c2650539197615482328bdf130c25481e50a1e1a9c7a482248b830a5c2e145bf8142024c0aa81a503b10d0624784fb0b4a1b1436642f1898e089201bc047008a0d042e0803705e216fc017836706d2346c69f8d45076a15a46278d25016209042ad8d47098e326468984f51f1a44f22dfc04500862ed2178c045008600dc17885c10b7e17bc8d08baa8bdf0da402285ef2342159468745ef86ce01148d08d088b7f011401b85c1068203e402381c50b7e00bc1b38369028217bc0da865d1a32350462685670ed62e5c691465d808a012402385650abe314468f8d4909e2066c263873e8bdf0ed40a080b906d20d9c0228047007234646a083b30ace34ec691807307862e7a2dfc341006e011402185bf16f6066c0e285c101f206d45c98bb3008601140238bad009215942af8bb909e2130c39f45bf808600dc02283b517262eca2d9c3fb083110b61ff8418867f0ffc2f540b38b623aec78d403785e20bf42e0834105e210b42d98773006e0ef40b1813901ba010c0598bcd00e617bc1f4842b024102ce1a085c105e210b42d98773172600de0b1813901ba028c0218039170602cc32e870d182a2f3c5c4807306220cfc05f8bf90ace3e2c6108bdd22b6130c01b81e50b7d0cfe1e1807301ba028c021833f17f2159c7c58c2117ba456c26181e50dc90cfe18883c300e60294050804300721bd419f842b0cc2210c60f470d8272058c5c180b301ba0294050804300722df232ec04700862fac1da8b7e81670d8c00e8339082e03740238043006602cc32e8bc4816701f4021803901662f3c5e683c310b22f1c85e870c90b3012402380430ad2158c5ea84f110b12e0e19b918a970342a4245470d807201b406e8f5a816700cc03680dd01661c343b54b7d876a2e1c5be807307860c442b58b81017e1bd419f842b0cc22e34421ce99072d1dce21683af0b660bc40b18139068203742e0804300720ecc4218b8b17062e3c3b98bce971f16cc21682f102c6159c5c99178970716cc21682f102c6010c5c14b8b808601b45c483650ace2e3a421c3b3085a0ebc2d982f102c6010c421806d17072e245c98b7c90870ecc21683af0b660bc40b185c10682010c4218bcf178e2df41de9179018600cc02180390d760a0c64c8bc290870ecc1d785b30086210c5c98b88908704e41a080dd0b8200e43b9c19b01661dcc386c5d5067d1bd605f8120867f17cc2ef833f024516ce2d983b50dea16cc2e08369068200bc21682f102c604e4023870d1b06317c64c80b11ad215a46bb824723351c362d9856b0dea10b417881630b820d0438680b101763182386c1630272210c1b4802f01ba00e46308d8d0e1a32646b5484381ba2eea37ac5b30b820d0409c86f5076a00e45ca80b906d200bc42185f31de617542e6876b1f5615ac6418c9918d1210e0528039172a0da406e80a10bb23edc19f8b9108fa32ac2b48c808deb16cc2e08369068202e4017804700720ed41d786f50aca31ec70a876b0786184a37ac06d00e631da2d9c5c106d20d9c1a0802f085a0bc40b18139008e210c05c8b830b66386c37a80570ace32646de46f586ce011c06e80a50142171c2f8864b0bb23edc70c833d067e0ecc23b8e13088a0e5a2d9c0b906ce00e45ca86f5174a16cc7d58b8a8b672e9401c8b9506ce00bc06e85c70be23edc19e83b30ace394c6e580730b652e9605c836906ce00bc06e803922b6379402b81e50b8e17242f883b31f6e3a6c19e80730b6d1bd601c8b9506ce0da464c8e5705361bd25cac0b901ba3dbc12085c70b96)) (q (ReplayFast.packedGroup 6 0xc3408283bf01861aea6c9c3a304aa01ec1ca8d6f06620cdc6c94da3806e20726c9cd7f1b1231a401b880e9b1300dc40c4d7f8b1616443dc4d6f831609840154d4b8b32413a65ec58f20d532ce012802704ea02ac1d64b07814e02a46a047b78d0641a2398c027022d17be5838f8288771cc43db8d530876022412a83950bde296c6a58cb3197a35fc59f4d4b9aa632cc2c88255072a36245a645ef8e6210ec3db85ef1ade352a6accf8315f61b343578ce09967356404485650ace32ca6a5c3951aee2bfa2f7cd93072a34a42c78255072a17bc6a58d589b270e546948afc9b1700940c94d8589720a92698c089211a06c407c817305aa15e422943f587ea02b200ec01d1a6135b6159830c8f6f1cc421d87b704c2095463d8d6d1b0a36346c54d8f9f423c6a6c6c59501120e542368f1b0d9a1b54341869520e612140b981c5036116a608185a89b1716441ca8d7b1b1331a45a34d878a7241026bbc3ff1aed36161308c7b0b2209541ca8d851ade31a459e4d6f8b2a02246b58f1b04061b3436b8b07054a18dc324857905660b546b7830c9b0b16441ca8c6916cd35b6398843b0112098463d87b7072a35b46bd8b4d1aff2d142368d7f20e6444c0b98579036606c407c81c505aa18f434a84849aff1a143678f831afb14244e24d7b87fe0e546bbc46d22261a1434186730d22121420d8d6f838a03e48464d6d84c231ec3db8b3f16ca2dac2ca8d611ad73c6c3668b070c6e358e2bc82d29ac308344ea4d5f83a602b23dbc2610f6e31ee044832d18f634c605283ac995f34c453d4c7b80f60cb41d6802b013202a40bf81b3036204340ef4b078bd61b323dbc255072a31ec2c78d290bdf2a346348a8888771cc42f787b70b2209541ca8caf087631a45748caf08760e5412a859118d22be449c8107072a344a21dcaeb195e2bf46a98c97127a041c1ff8efd16162c0c21d86cd1f0613e427d84f1160d354e1ed82af1a811ede2f787310f6e32be6a98275005207fc1d683ef195d352e6a58a8e9ab3352413a8d538156346a6a5c4f90a222a2c3588ce09a9307fc0f884ba8f6f09541ca87b718f5350613a8029075934fe2ca9045193934ee0de80ed031d34e678d8d358d9a18dc3388c749a6715e420d466f9d6619bc8284d27a30a3e0a692d04d1935348e0b98c9a9a3324740e68d189a4305cc1814d1f839a068a689d06d193934167648c9c99fb11cc1a18e96999f39046c384811c892cce236846f166517be39885ef1a3d1a2e5b383ff061a1a2c8894cb7976e1b3264ec3ff222532661ff9113171b1654667486388da218a4a4cb19164e251c23788638a8632622f7c3db073a0fbc0548099014a348414a8efd04aa0e540ee8d2510c6164465b8c9d066601942b384bb091a125486b9083087215ec2f781cd128a25242368d228bdf15ec6b88d9d1afe36bc5e882450bdd15ee2bd8b8c993b16446348d13059e0c0c0b98c9d12ca33ce1ff8d27207d32de0ee8295196e0ccc0328567097615f424a90d719e62d3459f8957138a2c4c23681cd0a1a33f46144cf3859e0c0c0b980ed193a0bcc4964cb7852a159c65b82cf060605cc64e89730b2a33ca431c1dd052a0954431833300ca159c25d857d092a435c1678303190a03b4179843905ea05a45c888a290c731ec6988cc5059e0c0c0b98d05122e247c48c88e510c640fa698ca8d1a530ffc8898d278cde1062692c26100f600aa690c2611a41348e2a18eac90c716544314d21876632cc10c82a49a3f1cc468dc3170759346654690cf1509345e06185dc9a27254c59e81cd219e2cd2688c5091fcd235618688d50b4933ce4b9896d11ea142467948639e2a218a66cc3fd19b1343e2ca8d09a08a41ca683cf170d1d34166348a89150233fe0e690ce99e7259c4b9903f199f3c542d24731999e1cc2678c59118d22c1266fc01b014609d2667c39f074601ec66f87a3011206cc0d8846101d6333a677c0a703bd333e66d811703a6333a66fc07b07460e7c3d18cdd811206040be8ccf19b5335e7838f82999f006c0f8865105491e8e0c18cd68e631cc4230858319ae1e8c12a839514b62bac66f8cbd8b2232f23d1c73119ae11842c183fb19ba333c3d14ce18926150c2944ccf99be163c12a839518d2338466781071271333e6678b0499d319f42174ce192ba2d6c083859520f51e8e12a83950f46337e1d78caf876632ba3d1c58f0f4533763988cd708c20fec5328af5127a33645854cdb84ea028c0154cd9820e333a66bc46119a7161c1814ccf8b3241ea666c5950b3a2a1a664cf0f05a933162c5858f14f932fe0db80ac990300f47ae473187661cc2416c4c316f91cc61d78730904b1654760473188ba0e8c03d83950e6220944168c8904aa320462790b90ace31ec2c88cb7197b31a45744cb792ae2d144e28b4d039a08342848d74904b1cc403d845d07462094416c82d0afa32be6578cb32172159c25d4cb3854a12e42b64caf8ac20abc7a282a4995b1b342d24ca388de2a12416d0d104ea028c153802b054a03cc7ff482582e60e54412858f04aa20b46348c9d127120b664e893c904b0e5412a87b78b1e29943d1cc6914c1059e0b5838702cd1e865d882a48e630e8c12a807b0316098439887a310491cc6130818b02e60e8c03d87b7066600ac01b87a1193a1cc23dbc58f04c2062c0b983a304aa) (ReplayFast.packedGroup 6 0x3d440ee81cd08da36d2529c473150127ae23785b08d471a8c36549538a7214ec4f547658b2e294a399ce11074634243b28b3912a61e8c4808957122a14ec4ac873300f60e542ca8f1b0d9a18dc3578e5112aa12542888e1504060b4c01589250aee07bc62f49538eca2ce44a987a312ad254e1ca8d090eca2ce47868bab0f46392c4a94bab944a28a451589010b2a2eac5f94f0d8f46245259cc7651a123c642c88f2316722d3429d81cd0b5619247c889c69673342479185951e1a073478d86d50d2a12142378b388e2b1c5425d4f2b8b2216ac31f82d30aee0b0484990829e4728ac2ca81cd1e361b5434a8f21890a11bc5104f198eca34244f28a7b14fa3c3629d8e8d8b2a442a729c53d1c81386629c8e4097d31e842d7910292c31abc72846758cea3c123b2c7651a121e8c5f4896098bf16847bf852292c325842c78973121a14ec36f86751e0a258a4b0c5951e361b343388e0b18be14ec782896098bf165478d86cd0ce23c14481476597d234243d1891f0b1e165447c87651239263e27c8c631f0614ec36b898f0c923e425f4cc5f17d2041c6848e53039a38646fa8b609ca707340838df5146938662c7853b0b561b7c3078675033a394c20d4c5f9a122fa44f881cd1536163c29d910308de2a1a5f4c1ed17d2317c70c8a55039a3a341998a6f152e3c9436a86951946121270cc53b1c313a3624a85a1058e0c0c22e858898bf2fa40e683af1a120ccc21c89e31dce279c23784851d223a8c349836518bd212e2c7884a97d33a345f48f0d0f4625ca786ce8d17d234241ca8f191e42247c486820f0a72163c7864f198f4625ba746cbe91a123a3478c87a3121614f470c4f198f4625b2746cbe91a123c647464f2197e6095463c4f198a723862746c7a30b1e3a344834bab84aa2eac6c34f0d8d6e1a7c6094e9783060c0a5f4cd091d2e2fa40f681070b1e2dc45228efb841e14f43b04be99a123a5c2c783951df63c3463482550b1e14e45f44f15841e304a786c1070b1e290429d86b50ce641445ad4efb9a1207b474bce9713de2a4c29e8efa9e1707141864f078a0e318a77dc58f18ca2a6a74bc58f072a3a5c29c87a10dbe1a54761c1cd0b5e121275dc50718313ade8498c689d2f163c54a89eb1d1b16543b24e4b8a76164435a869d0922083c2568e4b12b13a2e159856c9d0b14ec720427d84fa304a191c32322491d863b085aa9cff39445214e6f8a761adc3598e509cd7144470a84f10ada2e3c7964e5784063852729c3fb02e611825f4c5ab0c1e041c6918be89ca3124c2a185229c9f02ac7884e4b8a1223b2715c5951e3638ac36b4e498b5638ae31f8649039a0c0418682c1056638ac1694e418b2a382a71ec173060938be75f8f829c57080c14e4e298a2613c2712c4391c0107b6083859503da3c6a70cc58f18c9385624a85110975384e0e68d8e9c23104c0c584609c1f01f41524e0b8b22413a704c1cd1beb11bc86590509a7343ac69c4df387fa17aa6edca930a12263a6eac1cd1ba711bc8814dbb952a31e454d4d0988762fcc650c43b1942007403d8301059a0b3c6844d598a721aa26a9c17308a1336e0db8304994310ec66d8cfd00f60e8c1cf8be9031606246a98333190a078421c8ca09aa7194401582130539336e21d8cdb003608646a0c3b3054533f61d8856b0541336e03d843b073e2fa40c4818b074632ce328802b053a07cc1804b07892214e44a4ceeb09591e862488539223d0c966d487a1160e25240ee83af06492db636686831d65252604b80991a810c9619887a11b5232cc1928d53192e3bf412a839516da252463c84f70b422a92192c07b03fe0c9466d4949872a095463c8d5315e2167467e894918f235644ecc50d0a0227626acc5a50d9a1a0c7598d5899fb354c77e8b2b15fe33f45b74b6d9b76107c3d08da9066232cc6a98c971dfa01ec5b6831719b607fc27b85a115512db66a983951ba64344570859316162db42d286cd0d062bd47598afc96db141c2808b6c9ba709d415385170ad936f673b85af1cf536ee3d08da919663bf403d839506620ebc18b83b3075a336c04c81f104aa0a942b380650af62b8463c8ade9b531e843fb801d04c235860448d199a3235826c9ccb71e35358603d8eb5084e0c5c088802a9a3301ec18b8425005605fc0d94cfd8a8633f2434c8690905343e03d8d09862e00aa43dc1cf039a21ea67fc1cd1b591fde3d087f704c2007403d8317005633c6167830290ff073c0e6887e971b121478385a48fef1e841308255066e1fdc0db81dd031e026401383ac8fef1fdc1ca8c7902e62e344ae896512de16646844b8d971a07342ca8f1b0d9a1b54341869520e633762428c8988de2d3a5c6cb6720e611b40e690cc8fef0cc40b9801d00f60e5418b802b1a321fdc5b2896d19fe2d623fbc7f7039a2e346878b531ac211bc5d88d72971b2dac839846d21991fde4b3894b12e641cc2838b8c8f4301ec20583a3073e11846c98cdd0f411fb62c5858d15291e8620584611b260e7c6448cdf0fda061c7e6833707661e823f6c40b08c2364c03d8173074609541ca827719b60cc486883370b2636a43fb859118d21fb467847f796161fdc5704da9872a299463c8a608fdb1fb449c81cd1b4f369c78d47f7927a2c0c3fb8507039a3e0c6d3c6cd0daa1b5c30486950c92326c824848b090a)))) (q (q (q (ReplayFast.packedGroup 6 0x162c39d49619c322582659c539221525860f38961087632cc6648da901120cdc1518b49043133260f38961196610ec00e8395066e0ecc68c82cd1d0a16546898a36996710ec1ca833712ca419c3678d09058e24a25f9c4a10b422fa611684f68b4f162c2d3496192c22e0e29c8e8c92c3079c4b048d5839a23524b0c195087625843fbc7f714db0cdc18b83b3075a0a8c0548bb117e528e62c2830092c310ec1ca83371d1a14ec51b81cd219e28ba48ccf851e35239634e84b08f133c944b086cc8e77382c35a85731991079e0f38325866e10ea13ecee709e1079e21d8bbf064a102c230873b04fa16443c4833103ce253451c850b11ed079e1ca840b08c205cc29c85910d6a1b7c63c869d0c1a412464d81051702304c05b820f03ce3e3c041485d8d3a304a3c4c43b177e0c9420584610e7609f4520853b177e25bc2c881cd1ba62d6a13ec173072a27c448f8a9518c21fb435a86df1b76073434e860d04fa067a39dc32508761cec3c4843b177e39043d9c5390a76241a3c4ce41081611840b985390a761e243d0c1cd0b2a369a39dc58b064a10ec5df89530e76246435a86cf0b2a0cc448985070b491cee19289530876162c35a86cf0816384403d8395039a0cc45f487b314da294479282c70e662a42192c73b073e0e8c21d840b08c206247088bbf00f60c9467e88e50b2201ec1ca885d12de1d1c3d0485d8b2201ec42e85391c91217642e8cb291cb1ee4659473b8876102c2308189177e0c94472839f0746102c23081891c222efc7158e1900f61cec6594b49859a0c02472c39f00f62d2439289190ca214e42488595053a080c87c88e48f4319443d0829d0a82080c2b684f9160d2d262c58395039a423c5a48be914a12d2629c8a50931f10dc2134863879e0f6c2b647338b422e0a21dc43b131e2d3421d898f0e66218c1d78d051692165c59f8395157e0b1c689d0431a131a14690907290c710ec4c78b4510c629ec5a68e531451218e21d898f169a10ec4c7859510c635f42d248638dae192436686830c6e10ec4c78a7b0e662cfc1ca886299430b4c64ec579222529de29d846d18bd263e1d78733087629dc64e83951a0a32845a08b4b08da263c62f853b1455341677e8e6b07b60cb41d64ca188761ccc1ca898f1d0a289c511846d17821bbc3418eb31441327621d8a770e66327429c8591072a32845a086df0d123acc59d4ca199420e5424885390b22420c12a85910dbe1a2471e9072994314e46504caf8a7242d488b4ca18b2a164435a86cf0b4a14244df4c9d8e6610ec53b8b3d168e390429d8a251b1a3282431cca110c634c4634c2b31e1529de399843b14ea3bf41ca846d14ee263c18b89e5075a14ec1f783db1cd6317c53c4a7788761ccc53a846d198a0e5453b853918d2292c36f8255058e1a246a9830898bf394479a8bc096db14f43544b3996c23acc5b54a9796da16924eaceeb222d16b629e8ec8887716b4399843b072a34a44ea4a8b872a34fa4eaca3b151a27541038a968cdf18fc59c443b8e660e542d6866f151632bc044843b0546080c6bd8a9796d616546b54a8b92ce34fc4b94a39921a317c4b745ad8e6616b454b8efd062e0eb41ed83ef1cd60e542c78a391516163c64e846d0d121bc45e08a4318f714ec36f4a8b947a39bc5b44a39872a2a2c69f8e850b2a28e424985431e361b34357852904aa423c4fd4a8b8b1e2a2c64e846d1a7e1a2454c86f117812a2e4f48e6f15152f062a1859b0b612a5e4c785ac94a70ffc425498f99421ccc63d843b0112084c151468b84163b022d6c68b0e660e544c78a9707fe163c69f8d090a7212443d08c790dba095478b844d207e16b40b98a52952f0e545e08a3d1a12083c54b4bc19c323a1451b498f9782254c4c74bc192a6163c6328a8e967315cc1694a5394a63b1a4c7c58f1a09218e650843b22211a2e431898f0e660e54650843b0112444415182b304061a2c54bc5391e551a2e5b3868b193a0714342908d1e1e2f024c7c595194210ec04482a3040635aa431c733072a32844318d77151d218e2ca8733072a328421d80890546080c6948a89131614e424890f88d7b040c69c466f8e661af459c8863062e0eb41f783db1dfa39ac0548099032a0e540ee898f020e07b45b5866f16c1263e2c78a8d13de2a6c54b81cd08da263c6cf8db3097e36d2431c6bd0e662ce46918107072a218c2c78efb1a2628ea691c58f072a2a3454989ef07fe14f436e8f171efa113259cc1951941218e6898b648d7b0654650858f0e663bf41ca8b390d7a0c5c1d6809901520fbc1ed8e6b03ba218c29d86dd1e2e1ab47288c9d16d1218e521886314791af659c819519421af43998395020e163c684853918d21ad436e86df04aa3c3c78b860d1c96083c16b82c11a460c1a725cc9d147934262c78a4116ce14ec6824c5f841e2c1a5d5c0c70b852ce60f686bd832a1ccc35e8ca10b1e0e5459c86dd1e2e32745474a5385820c1a35ec58f0e663bf41ca8a530a72124463487a10d6a150434e8ebb17561654849858f058216042c286bd09da0ffc2898a6a975714e42c786dd0d5a3c5c5d54bf3831e0c12529c1950b1e1ccc77e839519422ce436e8f170d5a294c18b83ad07de0f6c7358bab9ca232745454a5395120ffc529844c9673065477e853b12a627a418b83ad013202a41f783db1cd6) (ReplayFast.packedGroup 6 0x14e45144f078b4a3afc8774efb8b1a413a776c6790d953bae03d8fba9d9305cc0d7444b8dba3c5c2ce8f95089605cc16083029a67433475945718ae2113a655c46d0b1e1aa465586ef212119ce08186398d6a18e43398d3299571b7478b86ad103a32ac2924ec7a116121216bc20f05ad3b062368ff091b311b423788d89bb71244292422b830620dc232822b1bb53aee10588849d6f1adc24890de87eb05140a481ae86470f6c19183ac87db0fb41fa4b9180923eba342c68517213a1618f8360960f16345834e7f856244ba728c599208d393e1a984ec9c973c5c22746858d0a19cc2164e499bb6119271ec59b163536d604c847c9b131aa437785b09adf07c46914d05839e0c32644c59520e210b263bcf091e352e461ff844e9673125484d45738b5618fc1698573209d20761ff90da8f6f1edc2808503135d1ede588850d13851e8e2cb8abc802f005c133c7a3030608ac23e809f1c9d08ae04d8b38802f20741968017058e394c1158300802f11d419b843b002e0ccc21c879704ce1eda40ec337066610e419684b9002e11d421d85110aca159c1ae83b7224236ec72c8c231d223a8c6f38367048e261a115cd4904551c2e6bb8300845736d46be4017866e0ccc21c822b002e0bdc3db80190086011404980a1006e045c0ef8b910e151ede6c68475066e10ec1968d771afa009420a881d1c9519160a984f0802f08ac23a833708760ccc21c82670036005c051826f1b463c4418087b705821654322426786660cb41338ee3103a32246be82f518ed322603b8da898ef0cb41668d491c7a0c1c728909702dd207619685110aca168c1db8d0500ea35f2133cd711aee0c0c84b82f51c9108ae23a8337066610e4133822b0032024c050811703be06d41da8c77100a00dc081870a8457099c1638e5308ea0cdc21d832d1afa0bf419982c7060605ec0128131065a1054399835d08ea08ac72585650ab20f8c1db80850159099e1638475066e10ec199843904ce01246c483030f6e06a41db83e50aca157c5c78037102a201c40e854319111ede0b98045008605a40d38037076e201c40583e50f6d099e6b782669cdf15941db4d6f858e394c1968d7d1ade392a729c0770605394618181a907060eda71ec1a51b5135be1968565076e06a46d44267858e0ccc1968d711afa009424d84150e6616241ae8e3d05c636a41808d6f02f6099c6a480ad0aca15641f14e3d858e38f4725cd49060139260b68d6f00c938f62b283b7224205c40d38da89c5734ac7008c051c863ea46ca4e1982620ba23dbcf9508d61eda6edc3d908f933a667486929b7711bc2368a7e9b6b028c1374c638b16318a6d4c303060a01e46bb4da780ee01e41824d8d8122026c0ef90e69afb35dc015817f060535ee51e8f95146935de16682cf005535c603b8075036535be0ea81b5018a05a26b5cd710616373231cc5910c71348e153826e9a33102c8728bbf030611941ec8b3908f9344e2ca90fc9a0b0b3424d858899fb00f47b14cb78926150c84a4cab84aa38f2644c46f10d2464a630c20705a5317e27984ef17d30f7c0a94b39814e3c42293c6dd1e2e1adc3599073222605cc2ba852704aa0c12322c0f921f918ae2378b7c851f18ac322830d038a0c040da825500fa0a3a4bfc20d12fd2a4e0838c9a85af164435a86b71e1e18b416b829100fa43ca536c6a90fef190c186478f85060b622d6cf831d821b342bb9182864b15cc87a41e7996e3e0a00ec78f03ce10ec1ca83250b5a2a3454987ed0fee27bc6d4846d14da10ec0f389ef0f1e2a6c00e81950112444415e8567066234646ed806503c632ac71c8f6518511fde29e86dd1e2e3acc54245ad88761e3c2d687f70b5a022421d878f003a3464537c2cd19f916b619281e70f1e16441ca85ad072a16547208a6f0a7a28ec78d86cf1a120b1c4ff4a6f94de29de1638ad08b5b291459c85ad16e129be2ca8d1316c925862c8907492a7159c152478f83ce10ec2058bbf08c20cc46c4839f0746384403d8337076600ac16689610f1e27bc5498a9b0fda254c537478f881611840b98a771ac21e3c56b4a778f1e2dc45228b3116e614f41078eec8f1f39043c787a192da14f4485478f8b2a07347208f1b0d9a1b5c304864920920c34143878f0f4125860c486511ade0a824a9c53d1e0d08ae11582e8881b11b464441e792a6079c2068a8f0876007477e839508da25846d48a6d01120cdc88882a318c215842b38d1903de317c2788a9892c3254c20681e713e214ec21d8a8f072a0cdc3f686dd1e2e3acc543440d9a4610340f3843b011200746d48b491a311036691843b0b22254c0f3801d00f60e544b085871d6a3adc0f3843b081a0eb41ed83ef12a63bf453b8d0517d22b4a53bc43b03ce254c1ca833714ed25862c88961066e2b4c29c84910d6a23941078a0092c316441ca82c712c20cdc6b08a770a72124435a86b70d6639fc10788e494ef2d9c5208a7716dd35862d084a10b11348e21d895303ce348c3fb85910a721ad434e8c131a7f083c10689809a6303242e14d2383ce10ec3fb843b0b22254c0f38395066e2d9c520853b0dba3c5c7598b5a999301540a1495399920b344a98cfd84c20c025f4c5830afe2fa2664c43b03ce00744a98d610876079c3fb895292c30074163830302fe343a4a9c43b12c20cdc4a98e8c8e77)) (q (ReplayFast.packedGroup 6 0x3c42c44d67840e359a0d3c21108720cb425c84b5224201d472f8e211b960bf47bf8459040200ac08681291fd60bcc0d3857f01ed388613b83b5224209cc13882af004a029c055835b08fa38647108e9c9b97390c6eb82791c4d372653382071359359e6e58dc906ce2f62108c089076a084406482bf066e0cb4055904d1acd3e06822850d208d3aa674a91751d51359e1ad91211acd2ffe1b2836b17fd0fd67c082f305fa03b41fa504d8ace0842823c50112f94116521850513013a9e29a854f04d908460448211076a15b419b8ea69ce30bd47388f1512e9410624b85351f4612ea753c541076a448475384bb042a00a489c84390af6285450f8f5188de02ca753c3b52242126489c8d67887215ec5014211876608426a3d04501651dfe158820088b30b2482042dd808e3d42108c55901121dfc7538e5f097212d48908075094e0cdc1968439042211646a381a7035205a40b880ed212e0b8c16e82df0056450c2c44d4788c6351c7608e7688b344846b381a7035211640b48171212e0b8c16e858884230bf47138c051c86375c7368e7b0062091c28f82109acf44846b382fd1a8f0fd409c8d469acf411473d4d47a08a37ac72e8c271ace351c01880bb048e18c2822ca0d0a86283a7f5c12902d13a9e72f8089066e09c40559015097209c41da82af0156029c5bd912108fa10e474e8ec108c6069c7f582fd1c4304e42d78deb1cba309c7108ea70186468a72fc55920f12fd672f8bf4a0873abc2d78eaaa0830b2c0154e719ce239f27fbc2b1046539c66048e711c8e381401d80bb00e60f147fb503b88ea11940be847d07c20f4c2b640b38b2a02ca819c46f16a9408e7008dd7047a301280cc18108c93ab67c186cb0dd62aa45e08aa69d472c2c2a18b089d3b3ab46f38e591d3a3a4470e8c231d460f1c263823b195302ec65450039a5a380c7228c071f52365a72fc24704762f9a626cc8b1c8639b47008e63180a02d4261802d1899074e6048e47048238120d6c179021a074c0d64473880a11cc2cf4db39cbe0c2c6d94fe79fce16c27ffceb5005604442134ff7848218ba7f8c46916f93fae6ca8e77090239ca7f3c46d15453f8e57f846d0d093f0e0e981c29f7702241db48e3980a238c6454faf8b0e0baa7d0cadd08e62b6a7cdce43061636525facdf122ae2fd22f0c0410bc13e3e572847315cd3e3607480eb0b1108ae2ca822a9f0f026405481de9f030b2c17541d580ca07540334d5f83aa357a78acf151be209145fa4f7f806e1f7a7bec4390af630943638ca69ef711bc3f34f6f8a063e0a7b2c5a30b113d8e0f48fe29ec30d0c7324f51808a0ba27a2c41308c1386617e8e189e2b090c1268be69c97125c1328d638a6215848884d4b9e8e0e4a690c20f0b591dfe01b877e9a33060c2324ca986ce16d253bc2fd05d128ee2d084ee945f397465482831bd527be31f8d6291cb392c36e42678b3a28ec2d8422b8b3a2b2210dc59d08e610147c085b0802f005c10d822b14ee005c10d822b16b2005c10d822b04ce34645b28b710b3211ac7a84267802e086c1158b710b2a2d145ac83fd08de239416382671e8a2d92472c01704362b44115c22b0436005c47282c71d1a14ec4fe48e58456086c00b88e51a3227bc29d8a2f146e3b042ca8f5093df3a3411548e58456086c00b8e971d1a14ec5128a2f146e0ff42ca8ec11e890b5e2c58d4a8457086c00b8f150436005c5208a950b2214ec16b8d1916ce11b46908b5a8437086c11588e5058e0b044f7853d13fd27be2c685ab0c7e0b4c10789fe91cb08ac2c68a9b11ca27ba147c1c51f0908ae5c1821b058e280411584910a7216341078f9a8457086c2c3828f04562a3a192c32509592dfe24f8b7e9a43101436f86891a413bee2398f2e94773dec2184a3385a605cc2bc844e843728ec10d8efb08da16545198f5d8b1a2392519ca331ea310147a2463b8a7a18ea7a2cf2f1e3515ce2c685729e6b0ffc797c6cd0d063486690844e9e333b247ca4527892214e42934f078182177277dc539043635ee2c68c6498f705cc7284a3b8436165463d8e971af628ec29c8e0a9af714f477d4d73a20e1b2a63dc21b0b1a3a5c4f488e58a7a319242ed0f5182518ee2c6844b841e108635a869d1e1e0b4c2bb84b08437086c2228f250b1a0a3c35a86dd1e2e11b418181731af6113c107857511c90a3e792858d153627c4543849118f611ac20286890896113210dc0171e4a0b5c42e830303062dac23a8a8f147a083c147818316aa11bc54780f90226069416c88dd0c76073c6d686b31ae6108465b821b1ac22da242ec30303062b3a345c5391e0d0a3e5b58a3d1e4a275c15a885d051d149e284868a85af005c16b85271e2b0b1c5694cab88da2d9a293c2d7002e2d1c2c78b71148214ec74b8b670a4e32ac28e844b16b50b5e792858d04ce0b5c5228a3d0922149c2258a3485af099c78c8f251e2a0b041638ad7159e163436e8f17103a05cc2938cab0a3e0b5c52b4f159e4a163478c86dd1e2e099c78a8b6b103a2b5c795c173227d3c5678c8f2504ce163436e86b70d3e3c5c1818173103a3c545474f258a7a14e45224f2388da237278ccb4d092228a42c68f191682149c2258b3a9e33060c89f8ac09e23030c1f54573841e15ca786c509132d3c2e061862e8a4b09542a085249e1311ac3424a298a7a) (ReplayFast.packedGroup 6 0x93c0de8017142237246628aed109615e425a82d314cd12d631f8e9d0b5506f61278497037a410425d83a717a23e8c298854b06022c2457189ad15fe10e423a850508da3aaa0dec1a7141a12e424b824f0a4614440d381bc83ab362c13641bd874e216c2ac85670a62435c0de81b303623b5c7ce806317ea39ec7318e6d1c0106f61d78c1503aa06d40738117032602540de80650dc2057425a8a108dc32fd4370900283ab07546b38a108a47144424b8da3034e15942b38559222a0edc2988843202a12e403d8d7721ae09ac140802b02fe06cc0d880e51dae3e740318d2b17ea398c73b842b13a1139689a856c896b28bc2d78aa885033054181424f896a0a0400b824f034e148c70a8495065a2e8c5e88cb5042a006c01081ef09ca0edc1f783830efe10e462f8153229631323bfcea52121139670a821503de008400d8bd117460cb424a83af04fa3a948488b390b120bd427284391c4e38047318e43191639cc038803f077a0d9405a85dc8a470a043bf85230f6e005c3c4477f8502005c25a824f034e1dfc1408c988eff10e472d8ca7050609ec6f48cb51c69148e7c08a1b1ce112d627c8f830daa1a5414080170a22069c25a84691a8e148c3bf9065076d1dfe1cf8c151f4a06c2291c58b18ca120c29d83e515d62bf454583b6896b069c73789a5073e144418b83951e8a441414080171efe13e412781a7096a12e40158c990a46116421c8aa90b5e28bc7f0877f0aad2aa66f38ca505063962291cf830d9a1abc75685af1552148c5534c99802e38dc6a349a589f23e0c36b86490d9a19c42888281002e093c0d38c99076e156c68584391b6207147c889a5085a2682685cd4708da282264cc4f91f061b5c3248281002e069c1ca8317075a02ac05483db097209c4685819301ce10e40da81c51bd60c347198279193137ae6f585af1bcd342e0d881b31dae3e746de4af583623e740d94281849e069c24b8281208212ec18b8ba317a20ebc1d38fa30ada15042a59139060202cc21c8af503623e840ea857a95eb064c04a80650af63e82140c1a70502283683c855b076d0a0628884f9092e093c0d385590a620e9c7d190d710b60e9403d828115ea06c40d98ed71f3a39ec6eb8e011916398c7218283098e283257ac3951f061b5c32486cd0d0605cc60a8c9915ea3e440e2904c95eb41cc4d242819f061b34338828104d635f2140c805006e10b4405424f9982069c84981a7049e0edc06b82bf055241bc00b85691a1641ec14081a7076e11e421c8e9f1d2638d47578e1f0622147c2638662849f41bc00b824f05031edc1408789a0ce1b542ca858b209e14ec33a8af485033e04501424f849e41bc6858cc11e82410a127ccc1062e41bc1d6807b072a005c685907b1e820acc0d384f91d9e12d425c8f830dae192418681c50da6187c3668671002e3dfc140845908fa3d1421c8dbd00560bf4100821f05be0b840b4858901f20fec20d824f14090a0675682f513e62a9c54e8aa90b5e324471682810f11424e70a8511065a08540f786450ac60edc70a821503de14442b0827ca1231ccc17a84391cf1410e23e84392085422e2b583b69e8b06047a2507b854e09c2660c0ab198141be24b85670ac212ec7d18530a0db073c6d6500f837a04c27a0c0a71e81342e89a900e9983026415f4cb583e209ca5e8c1f304292e8e0128214827704ec6608ba3027e32d25dac0dd024504ee09d8bb50282342a09dc13b027a2f42741c3c51d05358e24b8d62a0d70ad44eb5069980a390c1208e00998b1644662503385d605441794e3788de281a719ce370b5e38ca343c46d206518b6343862d051532665048c991409413621c8db19cba16bc6d85047892e41e429a81f11d4d148e249853b0a4539766d6830b1cb136c66d8830b1cb938ae17a8e2aa08b0a64180503b8b0245446bb4f278a9641e2738cf8112f1286e2818a1a834f069c0448017076641e42ac90409cdb131c4ef46e188da275a0d3cf27010a0ecc1fa8e7104ee0ed40d38e15092a144425e9121042a07bc81d82bf0ada15440a98c5f0b420bd47218e6d1cf230143708e629e4f39c413b81a71e4e3852738c089076a069c24a85111c2a0854042903b057e39c281dc0290156154c0a98e6a9ce3085401481ef1ce23a962bf8c5e9ce308540f781f3076644846b0903b1ce10fd619b84388527168422c8588834f0cdc0d3421188de2bda0d3c1a7042209dc1d990411d4a0acc06482bf065a028c05380ab054e0aac154835b07ea080c21c83b506b644842bd807d08fa410c57185950f6e3c6c36686290ce20a4c29d841907fa2c721fac07509761c542c2857d07ea0bd421c8e7b1cf2389c7318e6d062212fc28f86629d4b069c1088277076a15b41d99041065a44e42a083b3076a448421c857b15c644842c5859501663c6c23486cd0ce23a943db842d0d52106429d83fb08be2c8a752ce9f184a3a9472d8073077600ec05d85dc834f159c1d981a69acf26b415a8ae31ace299a0d3c337034e0bd425c91210872390c6eb8c05048e264a5facbf517b6455c6dc41a7866e069a6e5c207056a0a2a0d3c21104ee069c1968075008e11646009005043e12e425a84391b960b842c483fb208a212c576504589f23e0c36686d30ce2187c20c824f94b6268410382b5049d212e4258e9d8a762c2a177c2ef1c43))) (q (q (ReplayFast.packedGroup 6 0x118405080450032099c82e818d22ba1ca2133c0451a86006408a8837034a36b409f870681c7028c20587a908c205cc07c8047008a038c084c7c905820bca07ec40b014a028423e846102e603e423780fd107e165469240fd881611bc37940e385aa1bcc31e860d1935028e38280a30dfe164c071871710620ff42178df30cf5038e05186ff0e0a17ac05280a108fa024c0238da301c603f421b871903be073c6c040fd8e0a1bfc05180a5014211f407187d90b42219c1a38047008a34742f587b90dfa20c466f813905d246840ae8d8119a2074407e8adc81c71c1437f80a30f7235fc38b88310fb20ff437e8593007216844338345098e13142d882670dde1bc433886c50d2a414407182c3090a0424880471781461bfc3828da30bd610dc05186ff014a028423e80930e32077c0e782fd1b2d17ae05280a108fa15fc0498049008e17ac7488e1d1062336c3788695141a1d1c82e871903be41b2382c0a3107d1bfe0518ca685ef39e473184c31c01028e0518cb501460bdc0e6846908de1bfa17bc2f701451bfe2bf86f38e6e20dc3f342f78b263c6c36b8649061a1b5434a848b018600e41df857f08d21b3430482f7006e177217bd04b0de5028e17b80a501421bfc382847d0b263c6c38b84890daa1a5450685a10d961bac09c857d0146024c00d80b30a821eb43b387850e7e1cac38e8bc10e86415c3de87208f0b15fc41b845f0fe62f041d387f88ecf028c049801b10921d9c3f48bc1109a1e1482b87bd856a081c15f82151b9d1eb678d86d50d2a1b2c33c86cd0d0610147288eb3090610c403783bb19f91c5e2c98f1b0daa1a5450685810afe1c943cc8837060631ec3d64705814a1bfc050847d0b263c6c36a8695141a00dc17b85810afe1f0c39487050f8e1ef41fe88371e5e1f32244c6d70c921b5434a81d109121c4e061830c8e0b10dc82e87288dff1f242c98f1b0daa1a5401b82f70afa15fc05280a10b4220d423e88070166150c5068c2b0a8220ec3f38737086e20dc410852f151620ca17bc6ff012602840ef80a5008a010c23e870505ee34b48b18c068e0b028402380191c311bfe2c9857f014a028478d86d50d2a1c143838a0d0b421bfc389870f08fa1c5c41b87108e2f164c2be8f1b01661b342a085430d061c5c7598d0b872a14ba615c049008e3874748882d106a16843e4498f8092010c60884c718551be6089898e8de71bcc41b86f881c7038c06e841a99e703e40838821086e1e2a677c541016520b6263882c8bd70ff402480471c3a3a4466d85eb0ddd337e65380a5014211f441880190e32045c21e810319f1336e2c985b1098e1f642d08866996b11bc2368832994f11bc41f4c9988de1f223c2c84d0fd2415c3c24c6588561e3a626c2c720a9312e0248047008a16843ef858505e5302e82b826514712f462b082a496db13a47fb4afb88d23a0a57ac5391bb500d605a80348fdb16443f643418b1a0d0256ec03d1eb51fde01e8c0a8f1f04fc62583671de63edc0088003204d0a263c7828705121fda3c7c6a90d6a190c787878f06192aa62c68b6c945f127c0a94a1b855642ea506c1cd090926962988c0109ed238e03b807b08c9218e2bf858101ed201627385888fbf16842794063866e018a322c7df054110ee11982e8837b35c40898d8c834f126c10984ba81d3325c3ef84ee80c706f40d380631c2a1444109832d087603a415087df0ada0fbc1d786451e4e325a3efc54b0aa609d221dc063065a06f470a82130a22069c72580e9054201e481d843b076e0fbc2af8645008e35f221dc281087503a60de80630ad603a47738fba81d315ac2b08e6a80c706f40d3806301d228bc3ef82131f0e238c1508805054212e4431855f075e41e2471c213052a1c342b58d63014206ec7dd8d0f065a3d141d640e9837a069c55488e30fbe2694150886307ee077c0bd81b3060603a408b49a5852a336c38648e39c960a942b5832d1f7610ec60a916f1b51201613a809719dd064e0db81928fbf06d4370c1b101ce045a031c1bd034e1b8415080631b462014517821300f20cb4015810d036605cc0c08fe315d91b860d381bd100a159c7688063027209dc0ca832d0dc11ede16581928dc315ac1ae86e11ef9018e0de87df034e0a844028a2f0972218c1d783ef065a0d7425b90d700f2084c09c82770872018c2af907919be09d401580a701ea03b4079818108fa16242c98f1b141a1b343db8671085a2b7485b8afa90c73eec2b688630a563f823efc1bd034e20145178213027212e4196835d1da209dc0ca84390ad6286c7dd8f7d0af62bd41ca807b0f6e05cc6798add03021f7c015480b87de4452402c139037a09dc0d38e4b087226941098bd1054201e486b8063065a2012031c195036606c457a806320d2238a402c173030605fc0158805006e201c784880a97a309dc0ca856b14362f447dd49a5834e06f47258277032a0a8c15290d7057a15ac0328fbb134a2f4621d8c1515e92aa62b38d84945f0a8c4a984bb1a92125c3c44a1b8ace3b448698e79180a238c1228e00941b3a7c6538e1f1cb63a4c7558d4500e60f1405a8c1d0856461a4d2cc051bae238c11e8e00909737a4612823d1c3d1e2615182a5057609d2376c46f0dd91dfe17185888dc32c2457185238a0a26b225ac54b0a6106f619b81bc849f268c2868ada837b) (ReplayFast.packedGroup 6 0x2a2e5458245047e2f6a545cdb904962f9a48dcbb30d8e12d243ec87d12aa040c48d41d39e2a074a426c7910ecd1f760e787dc8fe335a41228bc28fc3092c11f8bc48fbb0734437479182ca1bda3b3c7670fba21343c887670fba21345ec47dd8ece0924125823f17c91e461218bd68eb3167471e475382ca01a23a6cc1f06d23a3a2b9c5731b4e1d622b9c7dd0ae614346d387e08ae71f743f885090ea61f743f8850921f61d3427d85730f1b01e429c853d0f2212d43c647f1951618443f84a8b8eda008410c809d012201d403c84f904620bd42d882a3057d1f8619987e094db026c04881dc8f3b369c3ce4a1b8c221e724eac2fd05d9263e03d8075076d246603a80790545219e2c0858509d9214e101829e909b0914126824b1b6d2126202844e907f0734536483b8b022ea2308c07900ee184241ac07b00f214d2416c07b00ee20b42314833884a0ce2418c041016e3daa416c09f013611f23eec07900ee1f743088800831b009c2088465031a117a192c509064920a641082610e152086015818b1b510b1603c807b200903ee16280fb05a920667cc86be902b3afc257480f8d36201e8c18577095d1ff622d8ee08ff312bc3f9c57705a51fa604382a48fcf0ed41c947e5891e43823ecc1f11a1d1f3600e845e8f9314e44ea47c79166083c46f47c392b2040c48f47bd84ca09ac10b47b99f1a00aa3d6c261060d0c9610683248f530f8450d4799874e2fda3cbc3e107b240a23c5c1bf06051e1622c87328ecf1d9c5f88be28ecf1d9c120823d1ba11d9e6e182471bf11d6e00d870a8e9f165429e8d208e8f11b48c944b5893a12d23a1c54b20511cfe2bf8fae8e6f0f2c5fc472b8162016a394c0c10bcd16c62d88dd91c8e08ec70245b18b62092411f8df08b63371c1218db88ae311b43758f170ae216c2392d0d90fc91c864ed8991041e260238ec20704162a52383c0310e0d1c66126805e8e2f00b403f471199ea0d9c676470f89a21622383c24700ad1c161b983588e0700b402c418d837e063237fc1c102691bf6038806f18a91bee1e082831e151bde068901e8de706e40ef46c783ee0ab4118468f81da403a2f5c3d7063a0d822dfd03d069616b600680130dc9164e29d8548898b0f341e0848288530ac411b43258b5a15bc1924347845a085216ec49d09dd0b0e2c68eb6851f171483341ff808a36a4076802a83d7131c2608e6683c306dc0c641a580763ee20c7c1fb0469055626e901482472ebc1b08e8500520b8411a410980f20ab405640fd87860c441a440e386e64002052c27104da07fc29740a38ed640b46074039892e14c201bc0bb00b500560518047008a00543cb82f3058e1e6200ac0a3002a038c07e80a500723ae401b846f01661504084403981c603f417e8038814b005407180fd00720bf401c80a5014211f409c815d02c611bc6778037008e0114021846f0166055468e8d8117de048c668415580920114263898f1b3e34dc67581238172303c0178b948213166402480470b8a04243ad881509ee127424a848d1032203c29c8d108213012402384371c5220a201cceb90d9616642c580a5014211f40248047008a00e416e8c990dee02cc6968e651c0612241e58429105a07ac7f740fd81c6028c3d480fd01f2042208ac49d20ad042602380450212344a07ec0a3002a038c3d480a5014211f408a815501f9045601b8807014a028423e8437104207b4091811482ab011c02287c922ba3dea091c047008a1f2417985870de5045683386d50d2a1bec01c8cb501661224806848281fb1c3c07e828f20cd03f6022911d039e330c09e8d0c81c7028c3ec87fd008e01148ae401581c60294050847d0092011c02280150b16165483386cb01fa11bc8b58e911c3a350c67c8429105a037409e811f03d63f5207ec01520ce1b3433880e3014a028423e8093008a010c3d480fd196a1e2c41081230e1e04ec08181d90836065408a41238f16208401b880720ce1b343388d3919e6106408ac3fb0de503f601b8049008e01140218e911c3a350c6118cf9016620b41e5834f01ba04f43298ef30245005607180a5014211f441f8049008e0114021803908de16748b58e911c3a350c67c8b770dfa00bc214813d01ba1c640b481c501fa20c43c58853090a1a44347868303d63acc7ca8311002a3e5a07ec46f090a37cc34840e3814a028423e8047008a006400d80e30232045c0ca813901fa11bc8b58e1d1a8639dc0aa80371b5a02e47d491a31cb2379c10a827705361b1c65240fd81c603e43d488211a7220fa071c0a301c61f24023804505e60b1c3f340e381c632d405280a108fa03f405280a108fa45ac0498045022a1c646a1813f0349045605280a108fa39dc08980a5014211f40aa82c281fb03f48b5859d01f202840238045003238746a181e1032a04540c781391aca3fec2fc8f371b2608f45fe41e1808a350c050801903c204540c781391aca03847fd85f30bfe05d20f0c0451a8645ac08981e1027e02e438882678b3a1eb20f0c0a1012606960ef8dac81fb45ac2ce80450f72350c07e872502261c0c09f891881fb06540f040e3814a028423e80fd034a038a0f0c1e119fd06968b5840b08c2028c0228267068e1d1c82e81a51a861c6409f8dac868f065473b85bf05871d3c6d64267a2d61674205846102e603e469280470816)) (q (ReplayFast.packedGroup 6 0x8cc11885a105ca04b467a405380a6059c31a8c3880c31374119405380a631246168b790dce038411b4053985a003404a80a700a60d345b68c3d00c22de409f8c31036e06ec8528c450be63eca029c09500a62de46038c310fee2fe2603cc2d01c3038462147f783de30cc01881f7186e01c40fc800d186206dc18487f70aba158c6238c4106d602f45bac3bf03491fde61b8c3318720a7c13c89768be717cc2fd8f670cae1fdc0f181ef03ee30cc61b825704ee09e47898c388fef08cc5b684bd09ae30f462383c906d218c211bcc31037631140068237069a09fe2d78c48846f30c40db800d0152029c050809b16ea07e40f781f7186630dc18488891abe23a40d1860f0c1a16ac323827f12ee35b414f40e196f204fc11b8c4901c20c2c68e423796f204fc05c8ba9046e00040018adc846f04fc00680b9046e015c00490d4846f1b9c01d800d01723d2a006c095046e30b43fb800d17b32f647a347f7812a04e43fb8bd79e8e2de23fbc237185a029c3738c4918761fdc16f8bba846f029c0928b79001a1b9c09f8055189230c43fb81b7037607bc86390a5188a2db425e8c3d1f6610ac1e485fb0cae0d3a092c09500a5048e2b48c3880a7363461d400d814e2de45eb8c47001a431c86b8237186630dc1238cff00e230e46168569024631046188d47017a06dc8528adc801b2f5c62384d71892003461681c11b2d00365eb8c4709ae312426e8c3d07962de40068c450376048c618400d987a10ac25e81250bf6195c318835100a600340088adc97af2de40538bd7049609346228c33187630e45dd90c705be0b6c1708c2d01c230c40db8f13185e429414a8ffb096a17cc2ff912d02ee16bc61f8445064631221a6c0a70466135c6238b6d187a08c425e8c43069a3ff45bc836917ae31141e486ab185a10ac3188ef502492f5e0e081bb185a0384618434d988e029c118812b185a0d342158c45037630c460380e0869b029c118812b185a311c11984bd024a17ec77986570b9a301c5bc836900ba001c1a647f79866092c1238d1c8dcf310c09c86e7188e0e1422045e18bc230e2373cc3b18862ea409c80a70fee30d43738c2d02670b7c0994ba987960f041e38c3d188230fc1bc8ee68fef09143738c2d037230c405c8ba906c60da41b58c3d06b23102373c13f186206ec6cb463188560d3a2f0c5691881048e0708c4716f202e405485e11866091c61c8c3b0aba31243188c3d09ba048a318c3cb0c6210ac62281bf185e42940378adc8c631fdc6408071001a30dc1a884bd21ad17860708c47063b07bc84f40e196f202e40708c491b3e18c41258c3321a6178425e8c3d06d20c7462281bf185e1b9c2fd8ef30cae173402c80070d820d2c62083c3214d18c65bc80b90152368c61980310c62015c61785c7037e17c46228bd70856358c61e4da381c231245bc80b90bc230f41b4831d00be31142e381bf0be21b9c6174d9f861630e2070cb790172038461781bf1b2f16bc6224d939e9a1b1c0388c368bc3029c27490c6863b02e41b4842b07921782070cb79063a30f41e580e0863b2de407083c1078e310461f831d01520dcc0a940e181c201bc7aa4bf1848a0f441eb8c41187e0dac05e8bf082cf1ae40678f4700ca059c0678d8d9e8e059462147918f22310a099c231004a04ca6c5cca5049630cc61d82df1e59361602382e50b123d5c0788eb50829347668e8c389b0300f46bf8f6d1ee6185c00782289aff002400591669ad308a42fb912a857309e415c4d6781de38826b1d0351885351e1dd83bd1a8730fc2f58c3c825f04e409f812f185934b621581369a4b3104690c379188534762ae8c469a27010c06780ac9a2301c47b64d0d829230ea36dd0b1077a0efc61e86db188933fe11e8c3b05be30d267acf57005533ce61d8cdf85be30b266dc481188933466218c071ff9330e6218363180e019a65ac4811861329e06690b116f232641238031194904de09b8c2c871f0e3c0344ca5817a016a64cc36718f72de435cced91885134e2698c3501861ae47b4868d0796010431084bd21ae432461b46ab85be30ea310c3670d561b0212cc51f00e2188412c4c55829e3b32615c36306ca3b9c61e46e5807e179c372866500260e6a611c0712349307e7438c44981f090c1208c4716f2134c76a8c4089a7143c623873716f230ec2698c42980f059461d4737818609041b3873697f306ec6224bf78ab6311a5d4c4c1175200040058f3a97e301cc1dd8f588db706ec1ee847c8d57003406183bd0082177234bd0d7186d143e287824d0cdb2de431acc3b1db6164e1858c308a1f18d425f836501860ef40208b75057219b41a586551ed21aac346850f0db6164c36e86ad0e823db2336c00d01860ef40208f6d002600340618635057209dc25f8365077a010430b8697044a143c61a84a71fca30cc13c8c3716f6146487886da8c6b0d941de86350cda3c425f2cc3b17c705446214bdba02230ea5ecc14d1875134e0b28efe899b134c26644d586ee135247ccbd917b6240408188f897b703fc08089e497b32264438810711292f5e09f8124978b0f7c5b684e900520d825e1c0dd15b92ebe0388adc8cd30f3432f439987d619a43308398975309147ac4b9587be0d825afcb5f0a1227322edc5db07d50b762a582dc96ef00441a44a8b95163764702823d1811) (q (ReplayFast.packedGroup 6 0x185430b8f670bfe3db412d8177078614641bf40e383ca014462482b1186a0abc61b81e9055630e405f80ab01da30bc07880ef097a0c842668c3d188e090c3bf861b044901460f280ed185e01bc07880ef01c630e415382a9186e30d41e6861500a212f47a98bdb16f2091462381231de230f2091cc35007e0f2c2ef805302463102028c3cd0c2a07940718c39055230d401f80ed185e0a9c61b81e901de0c2403783c70bbe0d8461e84c705e22f6c61d8b79017201446188149118d0d860f280ab004e0d821e6c0ed185e07940718c39054e30dc1548c3503d202ac06d80271ece17fc12d81770a32147c1bfc445075a30fa071c0e3186a0dfc5bc802501de03c41e68c3b01da079415680ef06120b7c31a8be311110f361268c4718760b7c11a84db0e1d0dfe0f2809717b1038e0f2809701c60904607824316f230f41bf8c4681c702fc0718c45079a1122071c5fb07820f2c62080e3187917ee05f84498cda03b4617806f03ca02ac0138449187a131c371444986c2054c25e83631eb107960768c2f01b60794355860308920f841ed879118891126355860303ca18940768c2f0bf630d403780f101de007c012800d0d2e12f419084cd187a311c3a9877f186e199c23e85190a56311461f83c908921b923bfc0db004e07a46118f5302ee0f0c30a8445187e3d9c1d6851904b51d4e0068243048a30e46898b788d2f1aac30181e50c4a03b461785fb186a036c01386970efe1e5c61f87531dca11140bb4797804e07943bf8b95187a18940768c2f00de17ec61a803f0d2e179c33283110aae003428c8e9907351dfe0f2862501da30bc2fd8c35004e03c434b86ab0c06036c622877f0f2344b461f477f8ea611841d64753807e14642958f63186d1a5e34b8c4507921bfe5ca8c3c8d57079431280ed185e17ec61a803f00de03c4077808f0d560ef41dd8c3d187e0c842f546ab804e03bc07881e501da30bc03785fb186a00fc312808f003e006400683b9015a1aac6228c4121623f74373cd9f18611aae1df83c9187a0c8469291388c4b006400f800d015e014c05683d51881079600c801f001a31240f280af00a602b462083d31b2d079662486251b2e0f1c0139007187a30ec0f28be30dfd07962fd8c35098e00fc0768c2f00de179479b80f101de00941718b9304521b8c2c48c3703ca303c8a08c331872125c3de90b8878f0f2c1e38d428c4b312400684bd0d56168409a8625189216bc62287970d2f003423e462581da30bc2fd8c35007e03bc0128667186e07a43128257187609dc0a68b790d2e308c11e8ba318651aae62480ed185e17ec61a803f00de03c407780db004e00942c4849d0cce30dc0f4862504b6147c61f8697011e180c0bb84451dca365a34bc0270032007c00683c10796310461e83ed1fbd189603780db0c4a3d9c30185df02ee0f2c1e38445187a3bf461f4667860609d22fdc6ab0bf513ae27184eb0b1118d60068139026918be01282328bf7009411845f3824e3bd407e45cd86ce330c5bc45bfa05e30b223cc23307d7138440241e388fe3112092c02906c217ac5ca835d07ba30fc624807308f230d40f181ef186631140298c4707d62de4125803102490fae1f58c4488f30f7462281e3188e0df45bc83eb8d7232d21bec4c117e1078e1be8c42826f147c61b401b804a003409b83c100a612f401e801b186a07dc26e8c37188e01c42f2865f0d1a199c2a4851f187e30ac1f5401b80a6078c010801b001a11e40388073186e30fc15381f107ae30cc68980ad16f2034c11e8c31044a04fc7a485c71f5511e601e83c100a6078c7f743918856131c6b44011807a014c09f84790b26171c2e5864d0be2047c0048011072231245e28c3d077a1b0468884bd0d2d164e0298f5700b20d8c1b3836b187a311c26e835c88f300f40298001000e000c018811f186617ec2fa90d30cae12f43608c3d09d231241c8c3c11ed900de1208036869b04e40ef4279859603c43bf412d85563de2091c33b0a8215a427840e182963dc2050c07104f218ba046cf3717250036006812d1879014e05e80c101c100360298c41001a30b40dc8c310382336a006c05318820ef4621808d18620304006842b188a06fc61790a500de2b7409c813f16f20e1c04a8068801b014c620808d18620ef4060878f16f2310c0068c35012a36042618c4707221d4c61d408d80a631041de86b9036e06ec5bc8c2f188a02f42158fc680a7014c5bc87911875014e0298c470246023461681b90b2502360298c47011a1b9c2ad8c48811b003461a8053188e02341208122811b003461a8053188e3cfc05d812280a7003461a8245011a02e461881b9036e30b4617834d00a640742fc8ef3000a3cdc2e680a1097a089a1a6c08d017630e4373856318910236046800d186a09140968c3d098608de1b485be825b02a46b1408d801a30d4122808d025a04ce62283c9026630f2096c00d186a07040dd812d185904ce1e28c3f1a423b9a096cb9f186104961b58b74817f02fc05d80e198f630c2050c05700ba02f41b48c4108f230f2029c1b9036e30b47fd8c2e801b00340928b78801b014c053800d027204cc61d400d8142014c0dc8c31017200ec0e08c45001a015c2e580e10d8e30dc1858d1118720f341df8c490ac63102070c6ab00a5028602980a70142026c0188c3303de) (ReplayFast.packedGroup 6 0x9fc00980e3185e096c61e8051185a036c00c801f001a023461c8fe91882049c618878f16f2344c06783d91e8e30fc09c80730241049e093804d01e2311400c80e3185e023461c8fe91882004c0798c3504b630f4263801f0d7242ec64c8b7907b2330460b823d187e1954619868d052a04dc2a44127809a03c4622825b187a03cc61a84c704fe004c0f4408d84b630f40798c35098e03c4622804d04fe004c1e3404d802603cc61a825b187a0144616808d02ce0134624408d802603cc61a825b187a014461680db017e30e415582a7024e312461b85f9098e02320b3c01300a230b406d82af1fae30da026c4c71b01004e0798c3501e2311412d8c3d001a004c05f827f187202ac15582a708ee312461b84c7172633dc0b3401384b630f40288c2d188603cc61a80f1188a00f406d8227069231241bf83e11eda177c56e85cb0c2e04e400984c306860d14623804d04460e42026c13901e630d40288c2d007a036c11085b7009a3ff45bc401380a230b406d8add027200f47b686171ed203cc61a825b187a007c37182290ea6004c623834b00aa0e4677f8b788693089c0798c3501e231140718c2f04b630f40288c2d007a036c00c84c706923db456e86e31ed2185c09c8c0f045230e40098fe9069631041b38f0116f10d260788c4501c630bc00c801f001a01cc61f83d908b63bdc056422781e231140718c2f001a02ac1138073231a30fa113c3491872025c0798c3500a230b401e80db1eda2b7430b8139044e31241578c371e6209045eb422784b630f42638c0f044d0d260798c3504b630f40288c2d007a0aac1538c49186e131c0388f33172503ce0788c4501e60ab461b82b1189201c41548c39017e0144616803d0bce19940b380ab001a11da0b3c0e3185e096c61e844508b61b6461f40f3872203c462280e3185e096c61e8051185a009422480f31892059c5bc813f186213a461f834909e903ce0718c2f01ea03cc012847888930e440788c4504fe014461680db08922de40b38c4906fe2b720b3c0e3185e03d412d8c3d00a2009c00c801f004a08c4119829309a2311c0b3850f187111260288c2d01e2311413f80db08923d52274c3d90ff911260788c4501c630bc006807310b230fa1c8c0f1188a09fc0718c2f00a230b406d8019003e00346208fdb07a630c405680d116f204fc23b845b187e01cc7aa427f8032007c00680af00a602b41e98c4081e303c461a802504fe02fc61c82a908920d2625e823284ff096c61e80db00a230b47d985f501e230d4215803d1ee6344461b82ad06fe09fa078c3911872096c61e83491892131c0788051185a10ac06d84491afe3dca078c25b187a014461680db054e30dc0788fb2899b04e43864349872230e4155834906ff038c6178027004a01c40398c3706fe30fa1a4c39118720aac312834887230e44336447f82723ff462143d5898e0f1e60781e8872302fc0288c2d04b630f421580e3185e009c012824103d2131c624834900e201cc61b8c3f055e0dfe1ed852b04ea062c1d6434980a230b412d8c3d0856036c7b941e9a07a16b41a840e381c607a46248051185a01bc12d8c3d01b6006400f800d055618941a480ad1a26034c06b8b791862310409f83bd15b90d260f48c4900a230b4037825b187a00f41dc83db07c20f542f38c3f188a310432b8311085617341a440e381c630e20f1c3e108f9038e07180bf06fe30d41e3825b187a01446168019003e00341dc83bd015a310406890b116f23ea461840e3817e07a4624837f186a096c61e80db001a02ac1578c3701c60f1c0bb83c9088a078a0f4c1e9187202fc23f41e9899a02ac12d8c3d06fe30d40288c2d01b600341538c3703d20e443688c450c2a17fc74c8176899b096c61e837f186a131c224847f84b630f41e58051185a01bc01e85e70cae179479b837f186a131c06d8add0dc608a4607801318720d2c1b180551da22de2224c25b187a014461680db0032007c00680af00a602b462083d3079e31148178c3e86ff00941bf8449017e197461c444982e60dfc224847f05520f1c61c447f86fe18ba224c25b187a014400c801f004a00341dc83cb0792312462282b1047202b416580f708263bda1bfc37f188e112402980bf0bc111261bf8c4709a2135c12d8c3d18920f2c0288c2d00de036c0138019003e009456e81391886112461c8f8905263ad41c2843e88930dfc62384d71892096c61e83cb078f0144616806f01b62b7409c803d0bbe17fc0ba81950616076c618437f82e6096c61e80510032007c00684f906fe0ac41e383b9077a02b41e6cc412162035c37343c780a2096c0b984f906fe0ac431284e1185a01bc61e803d01b6009c00c801f004a00340478ef31f6631141f0847f08260a4c118437f90c6219c276858301ed0d8607980f509d50c2609f8c3084b7009c621825b05e30dd41ae425b84b6014461683b907a2310402980db07ae30fc0398c4315ba04e41aa844084b7009c0a9825786ea310a112c155188d088e002805a83cb090401b8005800a088a091c4e90ad903c62fb8b9281c7181431386010c2e07a412b82b50445014601380511892038c37f81e500a231241588c3501e20abc61b8097055630e4798824117b22de2078c1e500a231241588c35007e03b461782af186e07a41558c39017e02ac03780db004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c61a8cd116f209045fb84c306d206845cb8fbd011b0064622400580763db40d28617000901760238c3519a22de400d8241077a02fc1b385b50986311c39b85591891011e00d80bf19a22de402e82b1055a312461b80471882028461e83670a1e02740468c4681430174055815500ba0ac400d80471d15013609b8c44808f017400d8cd116f2011c026824d188e0e2c621404d855a30dc1b180bf19a22de400680a101c6171c02f830b02720132071c071017e33445bc803b0cbd02861588c4907960dcc61e409d8062091c02d85cf0c660ae2023c05d055a30dc1588c49003602fc6688b790142311c12680471866188c28f90a6808f02846238047002607bc68781ef003633445bc824d00ba0ab461b82b1189202740238013187e147c0158315063630f429b8369137102860508fd118790286853805d055a30dc1588c490796006c05f8cd116f200ec18e82591865023618e8c3280bb011c00d80bf19a22de401d800d00ba31047af8c3f00e6028461e808d07860c441268247188e30cc61d90c717760b6c17084bd09a216247b68f6906960d8c5e98c42814301746208047001a0f4405680230ae6311c26e837b2035023602e8c41008e00341ca808d188a0f4c08480ad186e15cc5fb8c490a3e15cc5fb85330ee1023602e8c41003633445bc808d06d22fdc6248311078601cc05f8cd116f200ec009800d1eda3da405086c905e20d42050c0bf19a22de401d90390b8e004c00684bd218e30cc38381391ee230c4096812e811b0f0c039801b017e33445bc85bb034a12f401890c718650176023801b056633445bc800d00ba311c2b9824d06d602b404681e9187a143c62480a107c20f6c11c8c45187e33cc21585f301fa000c32b85d100890236623801b07ca0acc04681231879023625e8cd116f20dac00d80bf001a143c62483e107b6311461f8fbf0cae17442408719069a30c202ec01b19a22de4006805d187a0ef404684bd09ae136c2688c4901c603c41238c331876134c5dd854905b614642d78589188a13d461f83d908ae3baa078c0bf19a22de4022800700621b046198655097207bc3198fd9042d038e6688b790b8e1934310408d80ba30f400d8cd116f200348638c33048e08cc050911880bb1374092401b803630e2029c6c71e5a0a8a008c011186101161b38ca48037006c2b38c46803733445bc8013001a15cc00d84bd0492011461a813321a6089c619803102ce30f425f83691892016c1ed83e10b8e30fc622864d01fa30ec2158cdf1a59011600d8573001a13042618c49187a0aac5c8401b99a22de400d8047186a09143b7801b19a22de40238c35048a012461e804501e230b427c8013001a312c11b8f3f077a04e40978c41009b3dc4618401b8ae633445bc8013003609141258c35186630ec79681ef05c20b6c67a401b809a31242b98cd1001a006c61a825b1f9a02b461b80e300e23d4c30b8c431752307200dc27f009a31242b984f919a22de40068fc90772006c61e886700a631041e783d3187e311402e8f2d186603c4184405d99a22de4188808d0cae174403983690ae600342d082230b76017405c81390e1a30c2029c5730026014c1848c331e5a07bc2d08cf480370aa42b98013001a1b0c1ab8c411dde08b400d427f8ae633445bc827f186a04cc8698c33044e0c240b38c3c83f707ec119430999a22de41b480310772004c006903100b630fc2e383d90c9a31141a7863105e333cc696427f809a31242b98cd116f2003412d80ad01c609fc61e83cb046d09fe621831506ea0d6a12dccd116f20ee4113823706fa30f2113ccd101e22de2026c57319a22de4006804d05563104056805307720f7c1ed8c3d187e3efc0398f69044e092481880311866434c60e8c34849333445bc8245049630d48698c32844f00342b9804d188233445bc83db187e0f7c61e8fbf0cae17447b4807307c231141dc836b00a6307461a84e70446362c02c8c2d02721c34184422399a22de40098003006230cc79681ef19ea0b942df422187b60aac68940a18082014c1dc81ef03ee30cc0508c3683d330e405f83df07ae312461f823303de07dc6198c37049242ba0b3c31505e2310a092c12500c104de5e68c42826700340938fc8825b04fc67941279766034c61880d71882004661d82df05c20b6c0088c2c81e70c5426a40f1817230c40788c4302c630ea078c00d017230c405781de81c72de405f8c3900a6310415582a9054e312461a8c37098209147a9861d0cae038c61e808d0622429a071cb79017230c40718d0d0026003409840e3817230c40298c41001a30b407181391ee1038e05f8c39055230d412282ab189213041538c371ea63d242e386191de6014c620811f000601741b18358811b0da484c4051803204ca026c0d70259006600683b908f9004e12d8c3d01c630bc00983c90786311460a8c3e8027038c6178051185a036c00c801f001a03c46228013009a0234624837f07c202b40798c4121623fa40688c3118722de409f86f481e703cc0938c3081e703cc026808d18920dfc0788c4504fe004c12d8c3d00a230b401e86b919323f045bc40f3811a31240798c3501e2311400c801f024e30c435c87a916f2090461c4127809a0234624837f01e2311413f801304b630f40288c2d01b61e3c090847f16f102360788c45009a) (ReplayFast.packedGroup 6 0x7f4164858503e614dc70a82230fda2b5c5f4815307ba0b0419d804904ea027c1ea4223a0c22b3a029c053086e0ee20bbc35d097a0c4c58e8839107a11b40bb822286270d7425e82c1067610142cc858b08d610bc33d867f0d061b143788eb30626198c1e643d59aee2bda1dcc153013e0cec0248d7708b20ee45554275845609d21dcc5951e361b2c33c8aa106db1014235842e84eb1014235842f0cf61a0c3628eb30a3a148471d426f8a72318a0bbc507066e2d62029c3d5086e054c77383dd20c202ac1ae8be91fbe05dc58b8b250b321d0c59183371642014c27c868b1366083453540538e862c8c59289b30a122df42c2858109de15b4750851f1c7209d41379123058e014a0bbc4371dce054c1ee90610092027c1ea835d02721d0c1ef8595077202a4055833b066e35dc01582752146036c07784290b4a1b4c32d836d06de0fa40bb8d57175e340a0bbc03b00de177c2ff81768853141c57c43dfa0c2027c6bb8afe87ab012421b8153013e3b9c1ee83d4821f043c01543d5a0c211642378ac2879f04a43c2424d8b3609321e6c59d13d506361d1818c878f06ec0ef43798b060de21c8c241217d088603d822081c306e4070409d837202721c5c0751f950dfe058870286fb00b4395437b80da1bf2177c2cb05dd0d062cb834086f3104475243598a7a2f1a1a7c2c91ac10d3628389d8869311bc58b43459dce0d641db42e78b16164454742e585ca0b9c18f431d84f61c5a18dc45b1dc90c26157852b20a50bc61f8855106aa39aa096c57d0b0a04b2161c11116fd072666b81c8857327142848b44806f328c5428a9b006e0a02133c01d1f7500de542846f039a24740e781d11536099c01b8a8c85630cd403142ad88d22e32140cf851d7100de54d8eb90daa19d453d840b14ca00dc52a42239f061b5434a8b7d1eea088c24286410e5109fe116820084db35cc2d2425b87fe43b422780f91d910966083841c84af041c0ce424d8926150c264424b97460462124c26b040109161e08d16847f35e468a813f17cd08f62c886b70b561a7c31f87f3095908e600c858320fd08de2c886728463070423e4229843a3e9c10c42279fea14d2112c3bd0f1d088e1f384711ee907a626b842883cb1cc419c41a5863e054a0b3c02500521c5419c415590fa05540808107115d055646980ff14f104de28a8ba48267145425d412f9fc20c02096c31f06b9049e2368ec6824b1214683844c824711b4866844e823f350429a4115805209b413982af10850426252801881e3099415140e38a720b0a06cc0d901c61fc4078848122bd03c66e0824517c1038e3f0824b047e2fbc2408bea81b303646ba8ded0902379206cc0d901c608f46c184811c45038e5ea8481185103668a98e1a817f152c08a40938a9e402a046cd1b076d017602e895101fe29d202ec1010206245a02dc46f16a1014616387b6809f1a3c1764037858e00da026c4051df5011e1528203182501161998062806f20dc1408d188063099429a401b805612941358019874e14d2009c32b005500362c2857d05d5002e1df865e800b02e46324003874240a2000c01900021b6c0008cd10006006402880d88007000400c80d71882023461e83bf009900060718c2d003202bc04c8cd116f200ec0028c3901ae034c6208c31027e000461a8f3f048a468c6238003186500060718c2d19a22de400c80051872034c61880011e5a30cc6c98cd116f23cb461980310032049c0718c2d01a630c409f80d7188202bc01d824b1f121b1c62381f9186e136c68885cb0b2500160008cd116f200141238241003630cc0f78c34800b00640578cd116f200ec0718c2d000a3db430b865f0b8e02640068c351e7e1b8c0f2800b097a013c0228fb1187900360008cd116f200340188c3303de0064007c097046100360008cd116f200ec00c80af000a197c2e38097002600347a5812f186242c45dd800f1865001600c8093002601c40398c37187e00143ec8c328037006404b8cd116f209041188c34800b00046688b79048e1d52000c001186a00140098071186e07dc0398c3f0032024c687400f99a22de41238019015e026402d8ca7001d004608f8f3d0e0d0016002800b879a0062002ccd116f200ec00c80af0cbe171c04c80930122004c1f280051872036461d82db05c2002c6198031048e329c0d2800f987a0dac112400b83de33d2002c01919a22de406980108003038c6168019015e02646688b790076000479f91a3048a09046198c471872035c6208003800a197c7b68add0b8e185c001800f00b208a41b384bd202a30f2002c071171630da000c0e3185a0064057809919a22de4621813f186242c40698c39048240d461e8367000a00040059017006d006602e8c3d062a017461e801b02a6006c02e8c3d07ae30fc039835d097a006200dc05d04ae30f200cc0190036011c61a8cd116f2090405f86e28033310c02e8c3d009200345d48c49003231141df83c5188230fc1bc8f5f0aa6216a071c013001a038a02ec013001a0174071cbe5026102861e98fa4813b052c098405d80ba310400d8047186a33445bc8241017e027425e80a118922fdc11b808d87920232050c01b008e30d4616805d188202fc00683cb07aa10ac60f409d8036011c61a8cd116f2090405f809d1892131c1e581a10dc5027602e8c410036)) (q (ReplayFast.packedGroup 6 0x1dbc11690670d9a12a402785a10ae606942768583093a127c08783cf0d8a07f40b9861d0e3239040f985090a1a16fa30ec57309f241840c383af0ada190424d861d15bd1dbe2d0903286af0b9402785a10ae60d5c11686510ec318c42c447078ae613e43288fc509d919462c1849f0edd0d5e27c84f109de0d5c51742e5809e15cc17e844105ca18843948f4508161942254c04f0b4213e4254876107ae0074383903307de15b43b8c3b722460c02383c4f90b4212a41eb801d009e1d842b98357045a0fbc38383e286af15cc27c84f109de0d5c2c184a10edf043c213476185fa11041728621177e1ca2254c5a10ae613e40d284f109da08bc24e801d06061b140c280ad07ee15b41c583b685cb0bf42208e7682630bf417681c10261013e172854b09520b942a080b30e52152c2348573009e08b4395809f1e8a1cde18f83a300551cae00e831e8e530d24283840c863f16dc22f404f809e10e41728541016611a42a585530aa216842b984f905d60bcc095814d015a0fdc18f8ee7003a15ec4cf850915bd0c7e23485a1034a1f7c2bd858308be0d22027c5a105fa1ca4163804f06050b9627c85a10e6e1d4c21c872b05ca219c80442e587ba054c23e82e5063e02540dd806505b605ba3a9c4f109de0f7451747378e561d4c39b475584320a723a9c4391b7a0b6c2d090088e6f16842b984f909a213bc17981290d891cae17e843f0c421cdc23a8f390e531cac38c86bd0e511cde17e843f1b79027e04f85090e6d18860ed8d950fba1424286862089530b04163859520ce1b3431b871905a6382c0f984a90a1a2b7a39bc1f31d191cce2ca846d18ed1cae574850715b11ca645e850711891c6652c850714c110ce2a8835509e10f461e881a4823b16841fd85830b0e1f7c179833b023a10ca347c68f05e51c5e11687de8a3f060428f4715825602b2387c1cd0e1711bc14047038e062d0a383c63109d51c0e54881ed12d50d2623683488dff02240d846fd8d8e09f21ebc555226e0f5c81446238c4640a2139d0d104e51bd6163878a8de334ec17946e788d6440a372c3dd03491b8e2818b268db703dc01546d9812e3b4a368c2030d93423463485f48b7f16fc595447f8b06161c23f45bf963239445904015802a16fa28ec0150a39010e00a80428b7700542dd4361802a0d822dbc0150b6d07f600a81fc821f005408743d5802a0f521e7c015079d0b0e00a82c2844f00541134167802a059a362c01516fd024e00a80928d87005467a4013802a004a35cc01510510a4e00a82928d5700544104697802a1c2a345c0151abd19ce00a8d7c8cdb00546874665802a3ffa22cc01508b10fb600a83ec8cbb00546bb4657802a36a232ac0150e29194600a87328c8b005485d4641802a194231ac015206d18ce00a8fda815b0054056402b802a00aa318c0151d6914de29e85368c5f071c18646278bfe415a312c46b050114de10785368c473b9c27b4621839e233230ecaa91405186e29e85391439186624e89a48547022415146178a1213ec4db4615802a0e9c24b853504d60cb4410460584ca28e4018401b802a41fc0c5801a8bff00547fa4011817600420c9c01501120a8c2fa82bb057a42340d9804307de3eec1d083d9073e064c00e87888327009413081928bf708b451d41319ace04c22fcc3fd1979096e236825a8bef01cc0378d008beb022415245f3884a045a2f3d1910b0641da2f2c24717d90c1e13583068bc3099418244fd89fa17845b7850b165d178628284ff165513f64dd89db09fa277a2dac46f171916b62c285810b0e13cc73f88668937141c28689a683df126c0f784ba800b2bec60d8e9b1d1236940028d3c808701dc65f400f8b5a019404c8fc5008607bc2d6800f00ca024404b90c70b6a13847688219042a4484196845900560a4c07a83030c8916d62d68065012e431c0f7800f0b6a16b40328097218e07bc7da45d180da01cc62d45cf80de33f22e6c58d0b1e2d1a2dfc07706c116ee2c485b788261044015436186a60d8401541fd8b0607f22dac1ef171e08622d6c1ef06660862075c0eb0231166e04c809508f9164e25282630a61153e13282a08a6f164408387608a43062c28fc41301ed147603c8bdc88f3123c10684788a1f007483044f589ea23dc27d88f289eb13fc2848970801f003c03244e780861ee226ec71d1359135e2c1852e80af00bc05c814100ad0f5628a83d489ab099401c44d3a0ea326a268c5810b0a13ba256c5c3076d124e7928a410a762dc223fc1a509ed11e627f84ae88af43a487644498292076a21bc58d0f9110a603e885287bf03340324313816e0c4a03ac075053d0f560d3910e877312e47d6438f8162438a02ec05d119e041c4554101820205de0bb88a4820303fc0808a5a86270eec35d427581a20e3a111c2230f86040407f8a7c8447235c4408107116507f607b8b7e83f3073488141f3934e14e44d5417782ee24cc081887482ef041c07f88be81d3073c43b409f94c22ba449c81ed1609014e2c285810b0e434407440498b0a10dc7738be900a607cc0fc81fd05920b3429b80490b0a16041ae8c5f1c2a13e4773815307ba418419d8177013e2a8a0bbcee702a60f74830822b04ea088c0bb4275969e32bc5a94223995e2a9204fc599080a11ac2d28eed085d012621b8ee717d20d740a983dd00a6) (ReplayFast.packedGroup 6 0x1f740cb850d01d104c62d08015066e10e470a84f9092a0cb462f800f0ae608b40158f8d00c63fac098815f813202a40ee4131802a385419685730b4213e424a8c5f045a116419b8439001e16ec0a98b8f0a8204c42bd8349016504c600a84f9065a054c2af8b8e823b166c25640a58a7a1ad200ac15f058e0054052811d0a0604c45ab8eb91e7201345b14131802a029408e80a38a06028c4b5411d802a02940af82c70262047475c804d1e72274a098c015014a23c4051c1cd01460a0408e40a5802a057c163850909f604c4052853920aa27720afc0150292269c2818b00829313ec28489a88147028c237811c814711bc05141458052085a098c2d7014504764e5850316ad029627d85090a7a25f2051c4fb16bd027e1a68617069a1b8c4da408d814a14ca042c7470291013e2058588802b013c198801480a718c41494015802a11a4677804f010a00542d084f900a60fc41aa83d907ae15b44338cc11f761dc404f40538b42013c0298085045a005423e81bb037e023423a80a3093a4642051c0150dea027a046c57309f206bc08686c51c9e00aa042c4f9009e00542348cef086613440514015810a005424e854b232100560f9809f010a013c2d0857309f23d1400a855106aa0c3a00ac053010a02347a281f3023a013c172822d045e16842b9868b02f213e42b6838b00290236095817c802b15cc27c81b10d8a0054276408583e6165478d86cd0ce204742d0857309f2021424e854b108613b422c8293057207f2042c1f305ca04741168053009e168427c8085011a02a42a88355046206442b6886709da0e7466085831dde086409480f70f120bb40ae81590fcd023602781f3023a13e40a28541011a0b6c43383751b790236027805305ca07cc042811d045e15cc04680ad0256168417685951e361b3433884f90262070c0b1815f072607f427582b98b662cca098c1730b2a3c6c366867105d63c1415c8cb315d1023627c81790ada0324046408583e6047464b82e5009e168427c80850aa20d542b68cc105462ec4190408583e60474027805305ca08b411785730d160214056812b038604c41b081798a820512098c22f0ae602140568179045a168409883eb06321052098c4f90ada04c415f4085810a0edc19383ac86c315cc27c836110cd04c664b875502621584190c57309f20c3e36284ec83e7047411685a10ae60b1c0f9872b09f212742a5874309da13ac22e830283e70b1c172811d045a013c2d084f903e612742a584ed026213ac177c0f5060507ce2ca8f1b0ae6007418181f304620c9c015818502e60bac36586eb0ae613e414782b903821504746856d0a7614e40268641146d0bae36a86950d9a1a0c0a4846d103a28344a7414982922d3a118c55106aa0f8a0f9c01d1f76005a0bec17d1f85052628489c8828b3d440f9413186a61054275411d80a6013c2d0857309f204740a482eb029a0bca08ec13100a6013c2d084f9023a20ec8198392823b13e4118811d0ac2134208ec0530b2a13e478d86cb0cf205142d082f302520bbc26f81f3023a1622177c4f90ae61b142774231809e0d4c2ca84f91e361b2c33c8145026215cc2b684df03e604741494149846220ea0a2c4f90b420b7400e82c7009e014c21981310b2a15cc5dc82f3206605340a48145025204ac78d839305de1b3436583530aa619c433c80ad0642105408e8cb1076e1ae4064821d1ad61d9c3b989bd04b22622177c4f905ba15cc277856d09420c043208d228263013c1fc84f90866014c2d08573026213c441d85530e2a0bca0e0cb33232504c61b9804e80a7013c2d084f900a60fc42a88355086613b421e842e80a7014c234804f0b4215cc27c843d0262161423e80950382352c118c35308b1070627c837319de13b2098c43d0462014c02781c109f210bc2d08130838308c41178053009e16842b983f9015a07044ea41fd867613ac1fd81fc8463014c23e81c114ed028e2d0823105e5014e21e82fd00a6152c6de4053887a0bf473b82e51ce60efc02784bd0ae613e417780a3058e014c71380711b7a2f141c98e631ff21164645830f1061028e27c842f045a16842b98dbd178a0e4c7fc8f471eae16ec6c28c8b019a139c6958d950146338a217c4e309c20e4c780856c85df10f417e82e51ce639dc2d0800d05de12046ca82e90372386209dcee302762362172c3f3009d07f65cc81f393461424578404f83e6150417281fd05920b2c0f98541009e02cc394866d20c107f60f9854103fa0b9623480b283fb07cc2a88541009e168417281a503fa02cc394840b07d640ca0fec04f0ae613e40fe87df045a0d5e31884270656043a0fec573094219420f9c04f09f207cc2c382c709a2219c16d8ee70e86014c0fe83dd049f11d423e81bf08c907f68308729170a2b8428689aa83e7013c2d084f903e61d4c11681fd0882093c1e983dd07b215b427682b31982127c23a859506ae363c7dd849b079f073449843578ae61aaa127c4f90b421d4c1168573034a13b424f810f0b0611f40e081bf0db507f627c857303fa1c1c1ee865109d907f62b984f905fa18840fe86e509d907f62c182c3084d07ce02785a109f212a417283570ede08b40f983d703fa0fbc2b683e3043233041d9878883fb419c36586790b2a0cec77384eb20c20fec394842f049d07ce27c82e506ae))) (q (q (ReplayFast.packedGroup 6 0x228a0a1c08504ce0d341fc8f830dae192436a85fd0d9a18dc0a182b5055a18bc487414391f627840e3862f01fe050c16c43f9810a25d429d8c62869b099c04282e90a76005c4ba834d13c10ab67c186d70c921b4c30f82ac869b3e0c36b86490da6187c4f982ad856a3e4410382530282079a133c2ad04ce021417d81db06da071c1a64143848e050a1b6cd9508663662156c267010a3e0c36a86950bfa318c29c835313321f3c3e8892914a2121407f848b077e10ba137c6cf06d9099e022808504ce09bc1fc4267810a126c7c186d50d2a0ab42248aa50b2a073c5c6848b08d20f9413342ad810a073c2ca87f5148e293c156850e89373e0c366858b1ab22662224c4910a720834412443b9dca0072219c515088110be0a18cc9017a177220ec66d1f751056042826e87f32aec52886bd116d0fde67d8c25028236ba1b6c58b0d690b8e29d86a8803f007c171409f813e13f218ec59d06d9059e058831c804300840b34225817208921f8c32d0ca90fae25085fa878f03541e343e380de17421ecc58b0b990a262c8828887af163435a43ad80763d2a1c9c84d0b610e2e6d386aa83ff369c0ff43739b4e1ae21b0cda70d2d0d5645c8ac7039e1c2a1a9c87f0a7221ea1a6c1cf10e50bb67828a0685d302146314217954a14f44f941c197122b320b8c6310df104ee55d8a5103da24a2042c085066204ea0acc5870b0244bc26840858276021417683f3064e0ccc7dd857305d2197400e831b0605021600a82ed09f204ec04283f9057a026404b856d0aae15042b9821707aa385410190670d9a1b2c33886eb02e2009c27c81a70ae640ec35c81ff02b2070210bc01504563c6c10b86cc810b04ec199834d002a021427c813b066615441aa843310ce1b1c18082e8831306241a984630b0e1e2a1a9c18908c9085e338821685c7009c34b865704ba06140564085810a0966199813a82e308ac83381710daa1a541184085869a04ec176857309f2021432080ad0aa60fcc2b6408585d200541158f1b0d961bac17182590a82021212cc4f906c21c142b64085a32611a412c808485c704ec174801509f215841b0838b06a6005417a8373037e36f212cc01d0312334c2334217842e0964171438b85d2005409d84f906ea0d821b9c57309f20dcc268830286e71b1c3ad8f8886c3219c27886c706010d3600a834d0a0613ec4cc434d8e06142427a898d03da270a02dc46d00b50c8627d8aa68633062c181430f831633c2042c46f01090bb600a813b06663a34175c2eb13fa14e44ff42eb8a7614f456842e9802a264c2848aa485cb1ecc3d042e3802a239c2848928857f28a4512853b1689096600a82590a1207b4528425984b2260a10bc0151e1a2aea0fec1cd1f2104ee10b813b03f90ae628680151335085e09d80150a1a14044cd41fd802a26542818ab4827704ec19b8217002a2acc28481fc845f186c50c853b1651085e117821685032ffc60183691cc1092e7318369180908be19b813a842f141c10b413b827600544cb850d155904ee1178e1504060054125850d0b2a419c09d86cd0af218dc1698a48849700542ca906702761b342bc863705a6260a118c92502f22ae20c3c5b7030e1192117c217002a141c2848994842f00544cc850d156507f600a89950a0e26620fac5990b2e2a0a0f9c087076d07be34581b483c312548a7831518bd070e1b48365174106be3ee848a83230f540d380270ce505f614a830082e33c6c36686710c6e04ec782857905a629720b7c0c909c90566216841d1e0a03e42908a7f03da256a09dd071083103a62d08553045e13ba00ac015066603a2075c8eb02f226c2074c0eb027603a400a806305fa005419b815882d7301467181411b2905660ed811b19c636540aa85030fb904ee22080eb802a0cdc21c80e900c613e40b580eb02760e0c03283df018a3b4404b809902b215b42a08557076e02cc1d383488277005403180e9066e05ac0b780eb096e419c3668671065a10e42b984f90276112409482e3005607d46a4821307f6105400c8159083205c458941598a1a14044c688f31926270a09dc01500c603a419b816b02de03ac2b9832d08b210e40b486d9218e04ec2bf82f2827705ac00a806301d20cdc0b780eb087205a436c90670daa1a5436586eb0ae60cb422c8f2909f2418c2bd8159034e00ac07b813b036e313c8429133018e153c0c8415980c63e8c5d18f130ada0c042a081e1016611a4230834881d703ac0ac416f82d615cc00a832d08b20cdc21c80e900c613e425d8655174a160c094815901ee04ec0b4838300ca033c272413b8ae613e436c81b7189e44cc09d4159a0ce1b343388f290872165427c80f902b232140b7857b083a26bc2818b1082e33a3429d8a1282df419c366867107ca0ebc232841d166631da0b5c573002a0cb422c80e91e520cdc21c806309f205f40b58129025600ac08c821303de05bc1ef8ed11f3505be21c857309f205c436c8f130262074c2bd89b1135e23ac66c898682d715cc22c817d02d60cdc27c824b034e06bc0b7800f05d106be36c843a82fb15cc27c84bb0caa15f409482ec82d705b41ef816a82f311bc506413b89ca04c61fb83ef015903a600a8e15092a1684031857309f20cdc196843918be1164116800f0b7600ac23a8f8d1672361407a813103b604ec6d68cf91aca) (ReplayFast.packedGroup 6 0xb723aacfbb072a34a2370c3951d95199677391448c8b102c1a7851e8a9f083458342a7854e220c10688948a3f0cac33244c187fa11bc2cf4461a0ee464400c907f0b3606fc28e432188161182094c1290a3d0a9e1078eba842f1d4c00b408d874202320eac1e3002d06b626087428047008c19c407580f201d20a4c0350456052404481ad0a9e158460541ad8456052425381ad0ad607520d6c22b006a052425381d50ace0af47dd83a507420bd40d68a9d00ca054c0da41ad85ea05241158035094e07542b085931f760e8403d864105760224198841d035a1b84322843d1b79075604482290be9052601a84a702920fcc10b84f90986027a0a4c035042e15cc11581490642152c421861c829300d427c822b0292127425a854b0ada46447a082a71f3e3c4c0ea81b08ea70cac30e4217842e08ac01a81e30b2a0bd423a87531cfa2e342b3830b1c891d4e6dd874f1d81085e253821718c51b8604486e121191d3612f91108e6b160c2ff818120fd078e840858303c51ca6421853104d600aa0f1c3a723221e640c481e28de33a1c1db46db8052086230ec7290ce50b5e3a78a04841714f4105427f861a091476e422b845609fc27c80350de2152c24e80bf096a464412a873507e615b415986db05ae0a344fd861d13f10a362c6853d041e0a3216bc2d70a7a23ea39ac035093a464413f85070b1a27d44918a4915621f043e2853d041e0a342ca81cd08da36241228ee88de309fc190c50909f6266a115c27f0a0e129c54e892109f200d41f983210a9615b411582b31c25128e18f836084ff09fc01a84a30aaf099418f90550de20c12251c4a30aad1cae32e90548aaf16542d286cb0dd63f9c36a86951d862482251c27f006a18141d385950b4a1b3430484a30816418483f8173037e3a1c1db807d20922482251c03504fe18142ab427f84fe16542d286cd1552128c2d286d50d2a23ec4fd871588da2832251c035105a102c38a84a3003627ca394c26b06c109fe2ca872b0b4a1b34338872904fd1cae29e8c6283e704c40f946e58e8e1b948894605874e1812394c8fb0d4627da38cc40b0e2b464483b85411fe11c46237895a8e0f0e548894703859a092237ec10718e91be624e82928deb005463142d785ae249a36dc90f039a1c2c52643d78b160f5c2b790e08c2b0b1430a4249894a0922272c2410de909ce2508272863f128c27241ef86561b6a0c3cd7103dd0246048831e8137026c0c346f5877a32a2080c19502011bc603b865c88fb1e2c23e46e78a82302a260cee709811a3e163868f060503de163817f021a04a475e80f68dcb1504685447f85fa39e202ec05d10f10d5632882f284ff0d544f241199f1a0462139c2c904fd09c62d08b7b04e23b1413980ab08fd1b8e19486728da309ac33946a3820e43ac69a85a4849b3e0c351824c8d7b033c1524287850e31ba123cdd7180a091c721411f84ca047a1c7c819071d1ae65508a9d06862a9a355c1bf01591a5e1c284388cab1bc418141338266018a328d0d7060118be1d7855b20f118965458f010b6109b62cc826c8c4741ac51e4621893a188a27ac1650ecd082e10584f48c3b07343124619839a25ba30bc1cd0dcd17f63ee8d948bf70acc70745e596762d2c1a18b148ba3024c29845bf8b7e20d2113c02b0756089a2e6c48f099116fe2c188e28b6b0ffc59a45b38e222e9a2abca9f15420a3c555435f90b60d7c2974553839a2202290c85b09d600a429045519d0e047208ac4a3022a1392290c4a309cd13f63a6836b22ea3042190caa506422aaa27ac58d129113ae1ad913910b602ac04644e79d4e14ba271c47509c513961d2853488c3392423044e38d0e39da270c35f0af5137e25c851685530aa489743679b560d9c6d044d197f639541b38e4c8987152c3a186fd096913062a58618897f236425f41e98d8e07a401c443388662f9a25fc4751d5510be23a842e896f131c61344a9895213042618e68895337ec25f8e06893f26047a8897a893712d401c85168893398c8d78c04886737ec1b38dfe885f0d2473b43f987f245c45ef82411b990fe66fb85e51b7d0bae5ef8de306ce3772140cbed1c1a0d9c70b4231852a35ba0e0c02f005a00020dac281181239d41b38e66831b39a470384c31d01050e35185a481870b1c0c68458806b00d40da8143125a00dc0f68337157d00d60da8ad1036a050c4968085006e1d3c0f68abf039a1f543eb80851f061b3436a86d70c121a54324848b141a0c341df80c308d2177c2ea8035020a1aec56390490c4a05cc0e04143836a2b1c2cc80850b4a1b540a18675157d050e0da8ac70b3202142d286cd0286044c11889ff15520ac456842318b32021484681c50b6906d60da82eb010a3e0c36686710462292c7828a4c846301141188ab903da249a118c0451f061b5434a86cd0ce23c1411842eb836a02142c58f830d9a1b5c31b86a90c9214e41758a5102762aec2f78d390af203e436882d2836b0cdc0a1808518c614e41758ac51f061b5434a81b502f224a20dac089022606d40e29086806b3e0c366860903ce00d40d143d78b4a1b3c1eb436d87aa018a1aacf0513cd0d364a7895506862502156d04b0e69099e8908ecf0549050e1aa808502860bec156887304ce22dc0ed81cd06d9099e1338886855b050c443808504ce011445b42678892)) (q (ReplayFast.packedGroup 6 0x2f9c01d8df100da03cc1dc8e071b722fd437d40d5827202bc0ed8d78810302dc2ed8080815f02bc5f380d18272015c7a340af809607147008141199608fc07281390be5025e2408dfe812b03bc04e408389722fd202bc59b00ae37ec04c90351c01015e70180d11bfa025404b809900ae37fc2408d790c6a31cc03680cd17ce00ec0698df1010602bc13b828304f636e46f78309048a381a057c095012e026402b8dff090235e431a8c73019a2f9c1df8083015e176c35f40d180ae37fc2408d7901a637c404a8097013218d463980cd17ce0efc041831101a21afc2eb85d31ed2192c07e846b072d034602b8dff010602bc04b8277050609ec6dc8def20a614641cc40cb87220df2041ce010106026481a408380ae37fc05784331bf603140668041077a0d946398d791c0a01b4309876b1996056c77f405780ae157c70340579c021c146fd83cb01ae37c40688be70076032c639802d00da03546bc80af012a0e0461085df0b9617540e38083075a015c09c823f0dd2332a041c02d072212e4209814504ee020a0e3c06d17ce00ec2ef85d5005a37c45fa8db9038e0eb2209c8330ed6332a150c51500c50a3609b91910b2616142be86c28513060c2f041fd8b6e406401541378302104c83f40b5892e006413185b7210901f61468289026e2a643b88971039a07f405a8b4b1612277c20d820305b218f431b860d0c86347c64d830d00fa05cc15982a1227e195c86b82f51dbe3254665833307be09045cd441b851204dc54c877112e207340fe8b4b1612151433b869921da106c2428b6907f611a43e64545839a1924307830d0bf6347a146c1fd0e422c22144c337016b2dbc2c68b6f161207f405a85390aae2dca05ac13712e2073458481fd04ee219435485ab0c86183c56a830d227e155c163817316e60c0464d90490922095401980b520b2151435d416382c6076a0feca99148604dc4b881fd0ee20a340d1c2890346182c30689611e1e191c16c828506190a3609b81cd12e107f64ef8a43026e25c40fe8a430c862aa419b8b6e826f2a6437e86390eb2290c33782551f4604dc5b7828d056a277a337c75914861c745b4846d0b2218e40228b6f0a7a083c33786dd0b56150478b863f0a660b4c1ca8c9c8cdf164429e820f0b5619bc6c44759961218e4390cc4d15a91c763d08ad48dfb018c5b786fd148618ec54c46fd80c618e4584886b0d8b0994313c2a322222ec42b086268c732dcc0228b6f0c722d2c1988045013e10da31ccb73008a2dbc29c8b090c72294c5b4464584c209ac00b46399e722b52310c58f0c71185612e82a08ae70fb420e450787da3eea113c18b044d13b623586df22061a240e28f1889572c3c5358107128911e649781071581111623788690799108e0bd913e84e309c4211836906ca2f3a211cd9b06d62f2a1ebc44508e90f462218ce286cf1d6c4f843498e420d2438e8d3f13e10d264ed871d1481047e24b811e852719c431b86fc84fb29a41498b1904fa2c6c56d83490a82150c58e803909aa095450a8b1f00c6250c4d882071ede0ad436686d70c5218dc324828b05b2066c7c8434995b62abc1b3830b058e0a4c58c8b1f00c600545be8f8312861b34304846905262c6418181730692095c30a850f16190d9e557827d0eb20a4c58c8b1f00c6005446a8942852709f458d8b1f09f61d642d286cd0d3611e44d8427d85262c6413e85410a962c7458f8595010a00d42d286cd0d5e2bd412a908f15b50d1e00a874e85271444557849510120d1c50a832d0f6e2b6c14980f5227d0d1e55782770f310c8e2d0834684fb0d9c3a184b51dce0c8c288827d171e1b1a191c32306cf26c458e8a6906ce2c642488539041a2c7c042882486cf0d9c2d084950a22385427684ef04061c1410f856d05662c7c0428f9286cf00d458f432393622c7c58c8323142a302c56d43238a121d3c534431788563512161c213005507060e0805884e30d9c5ea423b808201cc1e18f6c845b08ec5fe41c7838e3fb20dec129010a15cc00a8743096a141c18b86d106622a72094c621006a168431081bd0816439401a8271037a439431080350c8a161436282c302520cc422041bd845a12340de82c30646064c10188151f050c8e31083230a7a12aa191ce2f183212bc4bf8036845b129c25e822d06560c8c03c90dd05460f5a191c293029109c61958292845b1884253858707a2263c0a48631045a0c8c198827086470c8c7e94271931e18c47dd801704e2087413943d18b0e129c25e83f307a21d84318842321ba064c1ebc78d07ad1d860a48bf3045a156c3ef4621896a1884135849d106a05242d082c70ec118860a4849d106a152c3a184b5074a1f043e18c010df2144c31047c3893a164c02947c18e860e9424e854b106a0fac02946218afe188235ec063043917c628884c2806341f42c280308bb31b3436586830dd61b921e4c5f10c9a10ac1e48b770bb101a67fc86bd00d11ef63e388a08f730984139471188da1c423dbc1a700551ece3fa8f1d21d91ea61d390408f433ce458447998b4214441a3ce15068e07823cbc131076d13f627e8ea88f2315043c7c49723211e262368b208f0b0cb422c477f8a2e0194545466589f2027c2d084b50cca1d0a3b9c973020e2d323b8cb4b020e25c23b7c107138d1d6e515810712190b762d084b51802) (ReplayFast.packedGroup 6 0x16dc1248201003a0edc25685c1013215b43b38541025e127c279903501a202146318de9050a396a068c9db11ee264429b89c6817f0de479480be819741dc3e640bf843a10e46ee8e631d260d2400a82f4817b3844024882d065a0fc405ccfa306c1017e153805e810f0d246ec407f8b7e08e408482268093012441680b9017a01fc04480bf181a093a03fc82d009202e406a829b017e159c05e83dd019602246068189010e0344416818b07e2077484b830105ea0dcc2c085ad064e0cac76f82a91da210e404f877f07ee01fa06ac0bd07c20fbc065856d053a12e436d837281a3030c18040cb809220b405c80bf0316022405e8c0d0312021c0ee826104ba0bfc14b851d005604c4196832706563d5c21c856d0196425c2d185e309b638aa065c56d213a145a05fc4650b0e1eb42db4049873e02f422d83a700f602fc2b082bb0c82159c3c5913f060a056417a86c7006a17ac003804900f902fe05f83a3017a116c03d80cb1e0619b2065c29d04c200aa05fc3a3004a0e2a05ec605003a117c2088372817306241db908b0c2a04c205bc25d0ae502c62ce846f07fa163c6e985f90dda1b7c6c480c10cfe0f045e18430815f0744389848a81430ffc2ec409d826e17fc38c40399f4600e204bc0370a4e221204ac8a3189a2292041c54b0e8612d404181f1042a022e14a83af0ad9020e17e88851c2a22b42848dd9054e02fc45240818b2e050c264407f82da221a02fc89d115a081c4474059806a2aaa02bc15519c501260f5818c805b05dc16c40079c0200b41ba8006805b001c18a815317d2381c00383dd0b5e380a003c0071af202bc6fd80071af2015c68a8059005a10ac7018e0102c2075c0ca8ff9000e35e4639809d009100b66fd80811bfa345401680fd06c602dc02c402d80be332c016807e80b334546fd80811bfa017c665802d00b2020c03f80fc81072f9c6fd8095086501665f38d151bf6001c6bc842b1c0606ec02c8e870865016602f8ccb005e02046fe8dfb078600b40418dff017a19ac02c4083800e02846bc407f8ca63bcc5da4007800e025c0458363010237f400383c500e6017c665802d07062f9c01780b901c23814382807f1bf60c441d6823b08d63da41a884bd010501fe00387051bf611bc0408dfd0622022c1c18be701c2381405c803b000e0f14039823b0bbe3da433083510736150c03f408b9c02022c0588c5517cd02c60408dfd000e017c665802d007600bc05c80592182171a045c00700be332c0168d1501162f9c01780b900b2171c1e480d68117022c1da8c72800f38047018bcd000e032c06880b10866448463940d19c06032c5e68dfb076a31cc0688ffd029e022a068cbe7012b0da404a40cb9c062f346fd802d00be332c0658be7005e02e402c85c7010237f41e1804100e6197a065c007016f015c03240b180be332c0cd8048800f0d8c0408dfd179a37ec18883c30082017c665802d00ae0e041c383851bfe2f9c70280c1005e016400385c70c0219341a584a91a2237bc28e81bf01be354204ec1610ded0206700805f199600b41d98c73016237ec1d78dff009202dc0cd81991af2354476c8be7086607042e3809d1a2a0f24040409d81da0272040c4e91c050126700804900ae0e1c032404980be332c019802d17ce012404040b186ea3b9a024cdff17ce0d8c219836b1c0a3ca426c84cf062a10e4220841f00921622057c0af02963802057c1b900ae077a045c05f1996066c019802d1a2a037404585ed0216105c700838d0871022e02f8ccb0bae1daa040c37f0162404a02fc05f015e0e04700405f9c0202bc02f83751bf5017e04081571af2051c68a815b17ce00ec6ff80c1015e0d8c1de82250856380c1c2808b1aa201bc7b680079c0a0cec5f3802d1ed2172c1bf805900be31cc00381d315161b0425482ab1f15022e5f380af06c600b460a8dfd0476172c1bf805f18e6074c54581a901150206040843c8107145c2b48082815f020471240958aca3812040c4251c0100b670080af1af204e401681da80ff156c703402d81aa065404a8c7301a22f9c01680b1007601b40408dff015e35e409c80cb0ab615a47038df101de01fc2e983c70cd2380a077c27705061af46dc40cb810237fc0688be71c0a032c070c36901af1c146fd40cb832a032c70380811bfe02bc6bc81390b5e0f1c70140cb812a31cc0688be7005a02c40408dff0ac637c480980ca81ab02041c08dfe812b02bc6bc80950356332c06a8be7027a3454700808101c237fa06ac0811bfe04e489d838d1c0102560578d790272015c0ec8ff317ce02bc6bc81390372345409e9021199502060578d790272076c04080af1af204e402b81ab199602545f3813d0de6345204acff3010302bc6bc80950376380c04085610b5e381a04ac081015e13346bc40819c02015c09c8f4717ce0f940578d79010234540dc80d506c60dac2198e05062a02541ae81350e7e3bc206ac0d5032a31cc02b81391e8e2f9c0168df101ae36e45fa8fed1f32329206bc0d5032a31cc02b81391e8e2f9c0168df1016e03bc06585c90baa059c06b807e81df12e410e8c7f2221020606a819518e6015c09c8f4717ce00b46f880b7027a332c0408e0503a60dac65285c90baa3fb40b3807f1b72035e6f782771f4502062128c7317ce00b41f280d71bf610cc1de808081af)))) (q (q (q (ReplayFast.packedGroup 6 0x3bf40308e3083af06e42cc87ca83831824037806d0381073e341806f00e6073c3f141d18ef21a0c31b862900de01cc036807104060a44169853b0af21fec2299047074e1faa0e7d03f0fd506ee03780730375071e19b87e28383416c39641bf8eee1e0c82d80450e4506ee3d2903f0f5d06e60dc874900de412c3038f17037606fc42a41bb80921ffa0dcc7ff037221b40dd8793189a1f6a0dcc7bb037221542c881c10d121b7c29c804510bd070603781bf9f2a21020ddc7bb03722154037807300da01c43ba9073056a081c31641b98ffe3ce43ed41b19b220c2c71f41af83622e240dd83208357314c26385eb18b106a60e787f4806339447598173072a00c20a0cf830d9619e4315831d028211cc0d2c33d0cc50236055808c833b067434088488337412c39341999f4e0a9205dc0bb1df208b20c6c1cd11ed06261118cba82ef073c2a9416d94de005a0b3c48f09fe082a0b0cf290af5056652881071251055e28b854b093505560e781cd10e1054e0e6890081e30cb436d40959182232c0a98095005a18ac464854120f20e540a0878f11850256462815301e21b5434a88c111961c24237802d1ea22834464854110ea055414688cb118211bc07886d50d2a230c04a84050fea394439983bb04da03042e7415591963d7444b41539196005445a40f19f06232a02ecc7501f2064c10187f880af00542d2402d80ba058429c88c5066e146402e8167010a056431b82fd03b603c47c186cb0dd6046c01682031c2a0ccc22180571cf236540bb8bc1090209d4739402d805a020a034c51b1a110176024816702c214e40ac81570ce2162c02e889d02a60cdc44c88f921d9017602481610a721464042816d0a320cdc024808500ba14441998443097d017628c80851f061b2c37580f102ce0cdc041804902b218dc034820305b205542a1874700b901a6199806908860bf40bbc11b0a3202148118057043e09320b7c46d1e69059e0b3851902c214e40428049008a05b646d846d1f062df4367851b1a120b1c01a416782c214e402288c482c320ac0acc5950a32021465641578a7620aa0a9c2e31135052e1d3824f20ed051e34d820d100d0516205846081e3020c0a2888f1126052400a874f1106051c0448889029603e439d81e70a72080c07888908297224c0a2888f029200547c186d70c92020c3a78883028e22243648203160e155c44841479112224c0a2888f0106052400a874f11060b1c0a3873b0a7241544484147912605144478149002a3e0c36a8695028e21bc04182fd0e02041419880eb00ce076c3ee81af17920fa41f383ac828f21bc4498145111e052400a80830d46222a0a2c3371126222c83386d50cea22320a1c5990b4a1b5434a90870c5611bc2a38f07090505062cc8a96827b20d42e8413589421c5a04dc0250135000e2aa800280f301e4368412f8712099a08ed1050e6d03f616d865081d7261c4dd811d066e03f47c186d50d2a03ac06f874f12f216543ae899f0d8a32bc4dc411d937603f44d781ed1a723e0c47580f90d9a19c403180df0e9e25e42168089136642244cf40fd802a2652079c1ed15b103be06f80ef05422adc49181ed066e2ab2077c0df132a2adc03182f50b2a00d44918ba50986073455a8bad0a06001c46a8d9904820f7c60440e1802a3e0a06fcab316562b7c06f880d1026204400a8f830d961b5436b86eb0d2a19240248b210e8e318c2a0822f108609fc0e6861d128d037e5598adf058e415456f8b2b0b2a00542d286cd0d961a0c375913f02e61bd4594804916421e24228851b0e8d035e15d861481ab0cb43db40d18192083444940c98b22108205fc0490875025636686831d66230a041c09501060cdc4564095914e22cc14788a8810702fc04a8082818f10a482440bf9166025e20a8036810722544598595012e02fc27c84fb010622ba05fc8b30b2a225429e85a6817b27c451583670c4102e6083862081271c943974091858e195203fc47914ad0126416807f06560124205801b0cba075428780bf0f16154203fc04903aa20b404883a700fe024c0c4826902620472048c0b90122031c014833907e602f425080bf0092075406840bd8172031c01483390122032405e40d1876e05bc25640c9867602fc1f982cd009207541db84ad019202642b68301025e07dc279859b20bd031e187882d0cda1cdc0c4804903aa154205cc091105a0cb432e80b906320fc205cc32d009202e2048c56501aa0edc02481d5095a031c7bb85590ace13e405e833b01a2024c048845f00520b341fd857f0b060d8434b81f703e213dc070833307b2035c06f807c81c30fe407085950b4a1b343388e5d083211bc4de40e180fa27441a189ba81bf0f6424986dd0fca1ab465b8b7081af16542d286cd0ce21aa420c82be81ab0e9c05fc0bf003902f606a8093003a20b406a8e110e6e0b3405e85650ace01240ea845f076e12b42bf8bab01321a5c06b83770349035e6ce830b1c99035605e80d1809202fc0c4856503aa36d425640bf905a034205ec04903aa02f47bb8383076e0e9c05f801c817b012405e80bf83aa20b42cd85c3017e03461d383a30636032e32e8302817f062437840bd809220b47088093017a2dec5a48736812720b41d3807f0bce06241358091012502f605e804903aa20b410e80cb0afe160c2c380bf07e6) (ReplayFast.packedGroup 6 0x16240a181190c2204fc318414386661e6400784950b420b1c2c483fb066603843668671002a184409f85bb0a2210e423a841916663aaa09fc2130f71024e1768a04801f011472b81191c2a084c24a83370666003c07086cd0c6e1684338801505a60b642bc82c1012616ec288843908ea3aac20c8f8e82330ccc3cc400f866e0ccc21c80150a2239e419982fd087212542d080e10daa1a5425d832301e201141098c5f02320b7c00782db02d22ce40e28a6d0b6e36ec2424121864a2732087c10f15d10446508828f140d03b60768a02821f0b5c52d40ed95c6037c1a38a588003000480640e98002050a073c001178502c600080b081cb0004894400b8002002a068c0010489033e0008120819b00042ee408f8002023a056c0010bbd02660aa8f5d10f5020e5118f5d167902064b381ed167d01ce49b81ed15cd01c64df81ed11dd01be0338e7900ca03346cc80cf2242323c0a7815b1a5e33948158e47191e09dc14191091f463762036c43d19c5015e3b7899080a30f4c355403f810600fc470805111be14e40684051808a0cdc01d403f812a015c02288df00a2099445087bd0a7a22ec163803f11ba020c2c88f2300d716ac36f863f0d1228cc181405180ae00fc1828301117605ec0284061808a189a02bc05711ae020c2ab88a1066e237c3de853d047a0cc433288ba80af22040418107007e237487688bb0cee0b1c31f82d920aa015c450403b85fa00ea02bc207112500fe02480948077046c0ed8177031100c619f87550d224192004cf830d961bac36686830ce20024012c4710a8e2df200dc03f00760942004c0011eda002453a86e5080e10242dc40098002106420184011e8500060dc80010d9a03840dc80010d9a0022000c0010372038400081b90013075c78d40018012000403086090eee06e47ae819b05621ed2004c00900021a0c30480570372066c14487ab00621eba004c79b000300040308009066e1fba004c061000200240dc84170c6e1a6c16985770f7e071c00a84af0fdd00261068756800306ec0308001066e0872000c061065601ac31b8061037206fc0dd86830c121a6c02b806f00e601b405685770af20094135863100120cdc0768015003601c400082d1095e31ac422852b08aa16bc638407180d6015c012826b066e18c4037807301320ecc65c82d11a9d00260358057004a09ac015800900de01cc07c811101ce039416c80711e9e3ddc69883b31a9a17dc5de8d5b027e0042038c06b00ae09ac01580e7021e01bc03683e318ae14ac29682fb18ba014c7c681a105c206aa012c57700d6020403883b306f6039c0158337004a03b2038c05700d601bc03980711aaa14d407385fe810302041d9807300e237141688cd4810301b40388c6705a20002012c1b9002a015c03580250e0612941398729043e06842a08080815b06e403086d30d4a1a0c02b806b066e02b42c1840f0c621ca413587030a82087c076801504e606842cb85cd01d103b60dc81490fa102b6030863705aa03e419b806b037e06ec3048057084e0704135802b015a0ecc0d8809903de054417e409980d6015c135802b07660ed419881b9224e05fc07685c31eee17040e88099002a1be41ad81cf0afa0d520e7c05700e614bc2cd8559000a36ca0d8c06f00e63574893817f0b8206c2056c06b00ae09ac015826900de01cc03681cf190e315c29583a1030a3244056859b0b5e32320e7c06b00ae09ac015863705aa03e421381bf039e07bc1f181510a5a09e417d41cf80d6015c135802b0c1205fc0e781d183720524825873c839f06e431b82d30d060054074874f0e9507062518056837f0cac32e41bb80ae01ac132831f0e5504ce08f820305a602d6160905480c3182402b8061016a1f8c3028133104e01141564133837e018205ac6cb0dd60184341860900ae06e4037807300da01c481f80b50266070442281bb039e416c13281490e72005404491110ace31f20e0c20300ae18143cd80570c0a18dc34d81b905a61fbc0a48577002a12ba099c07300de1a0c81f8133108a06fe02b81b9039e31340a4413380ae06e4039806d074e18143f7879b0382052404485f51f76005464f40b580c201cc0378683207e18240368045016a1ebc82d8738816b06e402b806b016901860308133040607640df807300de1a0c81f82030c5201b4038828b056a1d443b4804903a10766314806d00e21e0c14582b50ec50186314806d00c207643c1910d0ec50766030862900da01c40df8359221a1d420dfc77700e601bc341903f0f0e182402b806d20b61de40f1872282671824037806d037e18a4036807102661e946e58762826701cc0378683207e015c24b860902660764024904b0e7107660e0879a80c31a0c0378073104e40fc42280490fdd015e02b81b9010a0184358874080c301bc0dc80610069015e0dc803500ae01bc030c0e10d9a1fec341860900e641cc825884f1e721d1202bc1b9010a1ac40dc803503b20684037807300c215bc2ba857700ae1b3431b868301d23854101845305a61ebc024879a81d301bc03980e880c306e401a81d9034201cc03885290a8201840ee86cd01c1077603780730d0603a63f7804920e62112030c1b9006a168403584951c2a144407484ef07d62e3c3c287050b760184118856c83b301cc0388ce080c306e4042807300e2)) (q (ReplayFast.packedGroup 6 0x25a4173853d20d620fa038c07300e2020406880df12ca3d74626890481bf038436a8695039a313484380cd969e3d74516408181a2038436a8695126e07348438aee80e30cdc03980cd094e1464199802320ce3a3436a86d70d2a192404081cd03da2834245882307d2002c29f8f9100e1020683386d512a219d44ad4073819a0b9c01a80e10d9a01cc06f80070d520cdc04080eb0a762412075c03501c21b3417381ed05c60cdc51140df926e07b419b8ae680e700d407086cd05ce1aa404280df0a72259c0e68fcf00e5037e01a80e10daa1a544b281cd19b903361738a5f01be00d401b80e10d9a1aa40668539000e2a2206fc917039a297c52780e10dae19241868c4d13d20ad44c540d184562b2a063c301060a0b040b980c705a5033601b853b13d101ae0ac8aba806311b4018402380d6008c06880cd01be162c07580e10d9a018c35480ed0a7623fc4f181ed066e284a076c0df006e252c0f68337162503ae03580230069034606680df0046001c022833714b203cc03540cd804601ac2c5803501c21b2c36a86cf0dd61a5435a861b0a72205c068894b04fa11bc1e69087090613140e580cc81a300d401b80e10d9a19c431b869b010a034402e8b1281a3205c042812904fa03a4596402381d6037c035814901d601ac077802300d6165407086d50d2a1b2c375801501da1df447f8a0311aa07340248a1701a21d1a076c0ed00d6038436a8695039a421c13e40ed989a24c2011c06b01d603bc06f80f5004603b4090812f074e0a342af8fba825f038436686710c6e1a6c00a8a6b00ba2c3a090c06b01c21b5434a86cb0dd61b34338842d100611b43a387330912131406640ed80d603843668671142603b42168a1681db075407640f581fa03b4044880b023e43ec08e80f4823f0aec3a640f58112110407a851f0ad6066207ac4411f760e9c07a411d8226061a07ecda70ea503d617e842e81df3d7406f40eb80d603bc07086cd0c6e03d403180fd01d6081c16c806b01c21b3431b80eb18c215e4031849700d60cdc07980490bb212aa079c0f3126103f64898a590f3e038436b86490daa1a5436586eb009229ac0e68747061a03460688edc81eb03bc07a89e3189a296207ac06300d603d447f870f04f903d6031806b04fa03d4077806b01c21b3431b813281eb0f3c38540ef894e03ba035cab714e2164457182c701ea2c9440d806b129a073407e811d01be11b482a8b310a7244fc2d586dd1dd205cc324857101a20c3208ecae3156e04661639055000d03f650f806b129a0734538863b01be03ac1038f910c8618dc16c8107066e2c52035c0f5164a2adc538859115c60b1c07e8a1f00c611b406f853d041e01aa07ecae3103e03f4030c26500c103f607a8b25156e29c42c88ae3103e2cc400380df0a7211b436f868901fa0e5404480d708461e5a07ec0f5164a3ac413e401f8aae007a07ac04915c500ee2d981c3007503c61668306817700542f7406f82ca01ba05ac43f08fd021e10e80868123165c3d187650d4624aa039ccd70909016603781b48077339c5ce836b19d9007e02c8007800e012423a4007805a01cc25d801f007602440f085810b42001c18a8be91fbe05f42b6400785ea001c01a84bd09e215040be80b5133a074c12183df0706333a05ac00700de391c73381d31812139422289d0812301cc00f803b005a3ca40488035016a0cbc17a843905ee01f205acda7005a12ec32b865d058603d47b24091858e184401680730976007489f830104ba0a6407882c3030a1e5a01dc02d034e00ec11a82c70ca100ee016803b0d8e0c041b083150b5900ee01681a70c220b1c2d08b3905de1b0a00fc329003e369c32b836107aa197407a90d716721b1a00fc02d034e007c708811c803f02d40168073003e0bc419a803b0176168404840bb806a0bd4271403ba06a0e1c27887df0ac200d417a81d3007623da05ac02d1b4e064200fc02d034e007c6d386e2803f01cc01683290976369c32b836106e60f5432e825d052a03d40c2858907da168c2b69135003d01ce19980730b0a0c0412e8495093215f42c181fb016a00d41b98090816b00b40d3807d06ba07fc1b982f30d0e0bd45648f61156d01ce2c283031ca60462036c46f126900b625c802c80af0bf408d806c8087012405f801d073a1e2c23b403b831a271c4eb80570f6500b60398919008a0cb419b865d005a3214181402d80e62464196865d025e0cdc05a811f008a145402180bb05fa00ec22183d1116205ac01640bb808a01cc05a8919065a1974021812f0092145405d8d3b07ea05a2065c0fd040102ee0398919065a032a021c6d902be010c18140b5857a1fa2039c953076a1454890851109f209dc2ac8567053a435c19b83f51e520fe407589ad13420a0417584d10b2a467c05d864f096e02d200fc0730ab243dc2af82c701aa007c1ed9045076d01ce19b85410242038436586eb027e1d1c039413f802a2df42368a5e8243299c49f8aff15da080c083845705b101c64eb8071131503be0778a48816b2a0c05a8b57008a257c0908b3703da01f2090c0b5066e2d5a05ac13f00fa03843668637150604844e68325041a14e41698af3016a2d7209fc14900f90486541813f16ae28c403e853d024104fe03e8a83066e2cdc02281ed12bd04660bf836c801f003c24a85a1058e) (ReplayFast.packedGroup 6 0x1b3402e86af01f204345db8203054609542fa808907e6422c5e8841d072a164c3228d87012d017619880010292038436b86490d9a013402e8093012a03e45db82030bea027463486fe813b05fc08b4095866243fc044908d036605ec386817b02fe02248888199016d024e026833100ba00040a480e10d9a43fc04486d70c921a0c00a80950b2a32bc0498bb701f2040c84681b315d605cc0db8c692222066412f85730a0e04dc1ca90730051024e0a48015009a017419880010b2a32bc04a90ff040608341518097134216a4014832704c604dc015405d8662024c02bc149009a015c626805d0129025e10689aa81270cc40a4801505fa318c0ed811b094e14e41a988b11975000604e80970292013450d8001074e012405d80418e8600f606185b720fe11840a590250afa02ac0fd82f28003052404b804d0052038436a86950d9619e43758c4d000212742ec840514b9000601487471b7607d404987f50e660304000803d008210d43d340bb84c6042204ec04d012e02240a480e10d9a202c626809914b602ec19f83fb029600a204cc04d094e06f406840938052298c2398a5c8033006437280288123117c014404d812208ac0708f5d009a23f40e686d50d2a421c5034091809a02447ae8d7b0a72283a048c0910ce20264198804d1eba024a04ccf5d0a32052400a804d00461dec0888a05013a00a40a08a06809b129c0268149024a040404c80e10daa1a543fa4125825200a40a48611024a0b1c0708f5d009a04cc2368f350ea62262099c1290052052407086d50d2a06a2094cf39029104960a480e10d961bac36680151eba01342c58d59002e242c44f81c90b5e1d1c080404d824a04a4026822b01c21b5434a8f5d02a63c82094c04d0252146419880491eba008c11580e10daa1a5436586790d9a1a0c00a812f80523b045be812f141a240a097c405063a167c0d28eb08253013402480290456038436a86950d9a129c2c586a90e2a0b92026c129024a05247ae80e1058e0754014804d144104a60898d71042d0496092822b024f038436686710243012409041258292049479c8028824b0524163816f01c10486216802881eb3e1407040f3885a24ca066ca95019a25bc0798b47020e049a079c1211482049401480cd0b22186407986a901e90486066896f0b2204940148b5b0252048430b4129819a25bc093cb5b024a00a46558ad30c322c14795819c81eb190c07a4121824204960248b0482432c14014896f020e2d1c0e68861037e32ac5ad859d20aa10140938b710a360492079c493066218640118b5b08d610140928485072a1a4c3a1867d0b3e01f2066c861160a2b4c1638f3906060c0401481730fda2d6c10d8f950a821a2436f80cd092609ac4218672819b2c1456982c701e60332080c049005103d67c889da81e7313456940ef81c2006a048c6cd01c20522039cbc11275017608089330206244200dc03501da125c00d802d003e17c417a807306be1ae4733401b81da03cc031849700ba13e428880910b4a1b4c30f86d50d2a03d43668671005210b455e858b0d9e1ad409089f7001217642bc8d2701dd00260148285040e0814104801b122a1fd40e58008824300a4216899681eb03b402e8511092e0d7c31784b903d213e4079802300920e9c8c883b70d2e157489083f905d613444bb828518c5017607680390a82165402e8f1b00521b2c3758746807300e45d240f3866e03b2077ca4b233e2932050c6d50d2a02842368a0d11d903b60a4809b81362a945628eb90daa1a543e9803508de28343a9892881bf2b1401a8f510dce2a9204dc13b154a419c36686d50ce21a0c34a8abb009200a43fa81c504b5020e0248af080e7008c03985010a4501ce01182b900f901c61258e7880bb125c5d282c5065a0e9c3c78019055e07c42db802b20fe41dc04d818b0a3a07cc2734029805201c402e8045159500a6014814900bb0174039853b01bd01ce03880730106011457c407380e601c402e851901d70b1c066c043018f022406b82c70c22422c3cb9111033205ec333408380ba146420a802880e7017428c8071002e282202ec07100e6017401480e10daa011404180c71eba19d45a740c780e2011451b84a700520a3c066407380ba01c403986110ea6031a06fc6f50051031e00b807080e7017450480291eba031c0398af8818f0ac4038407380e218441588b650ea601c202ec0c700e601c402e80c7005206f40408afd01a30224198811f101604742208089023e202c08e833121f6008c28f85930332145c033856309c1020687d80610656020202ec071018e00a407086cd0ce218dc34d801501a243ec06f8061006e017459f40df8052038436686710c6e1a6c00a807114be017457340d180e2211c5b2806115f101ce0398b64818f0114038402995fe215c038804516ce16340148061147a14f42258a8e805301c442b801700520206044865d0ce6010c84581988053005c04480d70052009c20e83ef026205ec37f81b30d160cac3984073989a2be2038c07112d22a3c0e680731682041c6fa8b5480e70cdc173807112d201cc5b38b6b0a7220fc1598aff0c460b9c4b48539151e1aa434885ab0c7e183c24881cd10a209dc063825520b231e456785af227e121c0b984d320920414189407380e22d9c57f8073147a3134567407380e2))) (q (q (ReplayFast.packedGroup 6 0x1d1c2a0872880370ccc00c8f830d961bac0079047074e00a401d87470a82137c01c4019801600ec0098001002a140c00d83331521002e01d80130002002c10e8019004a081c02e80a300b50176000811b11a20b64663863f05f21b5c070405b8272004c01282070032002c0008f8303ce1b3436a806b0c6e1a54630857900b601747a8846f04da13147ba80c101cd01764ae81071669016e000800b01ea421c041840c809f0a1c12940258032002c01d8013000228fc4838a250a061a8a00cc00b0002006450583310076027c0078049066203bc36a86950d9619e4366868300461464097401980160874198803b0a2e027c000800f0026081c00c8049081a11d46f6401986560cc401184eb160237841a18af08017002c0098207001e001407086cd0c6e0b4c2bc80250d961bac341803b0666125c19b84390bb2006401490d70f520e9c3c7862f208e12b42ae83b7018a0fe2012c00f0016001424b80490052004c10380e10d9a18dc16985790bb2003a005c259066e00ec7c186d50d2a003c28c80130002009451389010f02054c2cb8a0d11aa318c24582b7001614fa012c03b1f061b5c32486d50d2a003c28c800103da242438f8c63004a02bc2de80ac807700ec000804f0135015e014840d089e21242da404f801e1d0c02782cb059219b2027c04f0076003c2d0849d0b120fec070805700b6144c02481ac80b7012416e404f801e00ec027805b001e12742d0858907f6038436686710076000423784191669016e007803b01c212742d0858907f6015c25e85190e86117483e86d50d2a121424180c10d9619e437580010b2a464c262854915e21a34072843080af1b34341800100ad013e24e85a10b120fec07086cd0d060004027805780521d0c1ca840d0899014e1318157026900ee0078e15096a3e8c01ac5110e86385425a854b0115003e01d803501c21b5402b800f066e296c33a8a5c801f00ec19b803b00a6015c01a80e10d961bac02d893d001e01b4039405b80ae00d407086d50d2a07b40e6908715c9015e02b81270069015e01d800700a60ba401a80e10daa1a54024833700521c54480853b12ad014e022803b80760004029896d010a3e0c36a869502f22d62029c05300ae02147c180598daa1a54000817915e1015e0428f830d961bac3678595006a0b1c02480290e8e342428d85a680a700d40428f830d961bac367803b00023a3449c82c7009200a40348746807700ec02980eb0069014e01d80530406000407680e10daa1a54366863714c20b6407c908d038a421c578405381da038436b8649007600042fa8193056603e45308d051a7223140898ae8807700d400b80e1000209bc581853b1415004e009803b00a6015c302800680af004c029803b000e00a42368cef09a9014e01d8101191211b402980130076419c39980b30d9a1b541e085410d061a543fa80c100ae0e5403d844d08a210240ba8603011e1d7c10b871a80af0cdc83c801711d9014e00982591f061b5434a803b009b012438a80288027419c01d80010d9a19c400981211381004e36a8695007603b4000876d009200a423687f5035228340e2888f11e203dc3a9816d002500ee00089a7066e01144c288e903da2682002c33300350006026858b0292038436686d50ce21a54002803b058e000402480430052031c21686a90a721c544ab4001807601340a4801501c21b34000880f0406014c14e825d04c2051c34d8c19058e001402480290cce05cc72889ce80a7013401d8149058e014c14b830080a700ec1958005017e422a020c32b0ce500ee5c1814901c21b340028001002a025c40740058292000400280e10d9a0054101880e800b017402684a7000a00ec02b81e5032500ee00282fd00ba008c04c832b00ce00ec01e80410ad21104038404180461104224403d86ba3b9c3a1403b8882076c12385fc800b01340498041053a01340a4801501c21b34369865b00020174049809900821a9c02984a700ea008c131835700ca1d0c1db85171e5244842128059007a203c01d816308ea054401482d109fa016c0028447068101961d982a480a701d4029825f026204ac1d78075094e014c131835707ca04e401182770e86145c86b839306560ed4407837100560e3c06d8c8300223142029c3b5053d01062b5804d029202644c78041096a1d0c24e8263074a014a020c04d0292017415e8c4d0046000407086cd0d06005425385171e5201640328041101e0584014847502ba058c27e803b04e21c4402d82d1032e0d042239072812705240268093013a313404a409d8546064c2b58263021a107204ac2b30292038436b86490d9a19c4026804100520c340e680f280830e9c05d85bf0081024e0a4804d0bea01d43538095013a024c05d803c8127000402686a7029203843668671002a00a421680a1012637646f489a121ae13d2050c14901c21b343388029085a000410689a0813b1d0c2a5856d07620a9204ac05d0002052407086cd0d0618dc25385170e8612741ca83a70052328410680a0812700a407086cb0dd61b3434186370e8e0b4c2a085790e0e14ca02ec149002a0384366800107e601344c7832708b2051c34d8c1900ba0cc404986cd052623d482a88e88127268482a89c480bb00040a480e10d9a1a6c00a804d00ba064c101880680bb0134000814901c2) (ReplayFast.packedGroup 6 0x134000853d0b1a00643708742803301f4000804d02ce00ac00c404f808603f400b404d8086008402682c700be005c0228001009e0cac198867300f2023c2528157096a021c10e80ca809f00a402682c7001211b418181730d090136021804e8057011431d80008053010c0328013008a00a4000816700f900a602180650012005c022874300020f641ca846d0a7a01bc10785ab13de3b2a004c0511b4e010c00b800900da00a403b83e109ad00260218017009a03c432e802b08fa0022026c04d00d201da014c0510051010e2ab816d1b4e02b404480d70152010c00e82cf182a107431986fe8153369c04480d7008a1e5c1db80a902f60fcc0d986ff0d160792056c557008101ae00380250036073403086a90c8601aa011c36f004502ae1b28022812b1414011408f8a16008a040c343004500a6231802880ef1194014407588ce00a2038c3a7005101b61d4802880d30eac0144051830600a2026c4110051002e03b8050800f002c2a080731816001a005c00b0fda0184666804d1b11002e039800b000d01860308069004a01340e68a0d0d2a191c035cf91003101a60348071189a01ca034c0370a760094003807280c3006c0348061006d01a629c80450001018600d879d00d2000429e802500c201ca034c0450035018e220851e809b11bc0414007806e001c00087ed0a72018c00d86a90d220132031c071018e007460a913f00e1017679584d28093041c6fa4047839a01ea020c3370fda00dc0008539007e012435b86b30d3e43ec23a801d00820cac1da8c13086e197410184f9008e17041804047892214e42b68525053901068458046807f0cdc87d8089007e012423a801d21160664020403f866e43ec00087ed00b2022401b8539010a356434886ef079a023c01f802908160cac0d7834f030219b40fe403f89da06a4089803e806f0174055803680bb0174024802900c601d40e6806b00d21014795812280c7017401b808100c500de036807500c6073401b8591066e024c6e9806880c7018c014804900b901b600b805c80c701b4529806d00c6024c018806d00ea073404a8df500d1025604a803680c7018c055c00700b9018e0318037008a01d404a80a3839a068a000c0010199028600084dc810f0004043409d8002084203fc00100fd00fe000803e8137000405e407d800201f204cc0010691025e00085e4812b00043b940938002124a047c0011d45022e0008b3a810b000457b408380022a1a03dc001121901d6000897280e7000453340718002295a037c00114f901b60008b4c80d7000456b406980022d82033c001158101960008a2a80c70004522405f80021e5202ec0011615016e0008a1080b30004555405780022bb202ac0011001013e0008a008097000449f403b800226b201cc0011469009e00089d0804b00044f840218002260200dc001123d00660008990802b00044b140138002271a007c00112b10036000882e80133d140144005881600a2000c01900120004007803b0026047c0028593046600142c982190bea02742b382fd0c4900160448bd10ac208a2000c005000203b2002c00500030024022800100360054006810f15e21714070401b801e00241588015001a00ec198852100360084872873502890086000803b0b2a145c011840d08ea3aac74a8c7700de45d200dc03b0a2e008c10e801305fa019c6ec8c0900aa017a006c00d00330114004400d80360064006803b0026008410e82f5004e435c01240278036008400c800f05ea087401d80130602161c2c08585031e14c42ac85b0804b2fd41c485b08043003c6d3801900363d0401082691982344c7d1891b00260bd42b38a8a8043006400d8f411982003c48d800900260c04182821d0b0a060c2988535027a11ec2ae85630442034c06c401b8012003c132801b057a0c042c2813d02f60c1200dc2652221006600482c71d2e0004007803b0012003407086cd0d060064847826b21ae1844163830302e605ec02b81711c31006600780090c22009c30e400d801e00640768c4d003203b4163803b0a2e004c011850d043a006c2be8651001a0bcc3479033029a212a00dc009001e006407680e10d9a1a0c1638001003614bc1ca8e97060600a42068d528037002400c80ed058e004c011850d0002150474b840d16f9006603180088017313400f400980160ccc0058009005a004c011850d001e002c19b803b1f061b5434a86cd0ce20b1400480d501b6125c1af80390b2a10e405a8e931cf204e41a682f504f2073446a8a0d1a8a122c15b83bf062e033a005c00b00320384000805912710066007800b189a0022005c00101be0026000800b00122944004800b000200ec54887b100322a0400d836301d1006e000800900162a0407086cb0cf21b4c352803b1522165c10e8019001e008c28b8343003612342c2857d025a132c749821f2066110200dc02308e600a41d380490e32008427340098032003c005803b0026125c7c186cd0da61b54338861f0d2a0cdc00d8c63004a00e45398a7900121e447a84039885a106401483fb08c1006e007801b0666125c0118ba50c5e00ec1af80191f061b4c30f801318c600941fa82eb00964484027402580160ccc0118337003200ec7c186cb0cf227b44f284c113cd006e0078497174600647c186cb0dd60b1400d80490052)) (q (ReplayFast.packedGroup 5 0x24001808500b6028404e885d096245f48cc4003800e002400f8003001e021403e83310101007e003800900b1000e0038009003e00040158001003e032401080070112003c198800900aa0cec0008539006e047c0018053023a018a010c001003e18ec003800900b5007e003801b801201ca003c0070002006c0108027003e1a440128099101d009e000853d013212ca010c0070d421a5434e80010b1a029400fc03902f201ea00ec0010b1a01aa00dc007001e0cc40558001001e0cc4047858d0042009c29e86ec800f003c1988001001a001c047803a800f003c198800d010a020403e8007006e1d0c014801b013a0e546994007801a001c000854f0075006e0018019800a01c4127801780e200140484013814e3c7a007c00f002600640394013998a007c00d81cd002d003e00f800f003200c402b400f8066331400f809b003a004c007401d846e02e400e4033803e00cc0068031846e00c2019c00d00ad00c6058808480271aa432181cd1f22004a015c20d0075007e00f80010a7a00ac032803300b500ae01a801f000214e401b800d00ae00ac018808900e20edc2af8843067100d601a801f000214f402d801f000214f401a8065006700e4000853d003200ca01ac01f000214e401b800d006a00ae025800d010a015c0e6802a806b015c1f98fbb0eaa01c200fc045003e018404280570096041c704401f8032007c01b853b001a019401c803380f6011c015c04900c1007e1998439008a007c196803d006600b401587990be100ae030807d012e0204015403380e241040388e5e805b11b41eb8e90805700e400a81070145007e0168333006a007c794843900fa00ec04a8e9301020212014c1cd00950036056801f0002155c01b85390086001c0068587060605cc01980010a7216342d5860f00562a4c045400d803e155c01480ad0086000401b8539000e0034019c00f046e00760588014801b000401b85390b1a1b7c34a85ab0c1e001c2488a0d039a2e04234800d003a095c0b98074801b07342d5860f000e09dc0068067058e44fc02e830102e6041412a819f0626420a015c0010a7216346ea4029815a00ac163830104aa010c00f80010aae00dc29c802902e6038c2c686df0d2a16ac3078277009a003c0068041209207340198b871db9013600f80010aae00dc29c802902e6163436e8f1710390106269800e805700a40b9801f0002155c01b85390b1a010c00380ad00fe16ac236863f18da2392014c5570082010c00f80010aae00dc29c913f000e0c0c160858d0b5618fc03f82d4803f046400f4019808a002200bcdd301050026004846d009e00a41ff8043002e) (q (ReplayFast.packedGroup 3 0x24c038801700ee166c009800b095900660078009015a0044000858d0032374c31d8038803300040078007001202b4008863b008d0046003801c801301cc003800f0662000c000858d013a012c042802902f2167488186910d261a6429c86370cb219f4324803701f610d48cc830d00e21d0c16a82d3013e03fc0088022800f006c00f80070012003c01080190a9a0232010c00f0662001c004801f022a00f400183d708da39940168195001e105c2208139022633ac0b28151182234dc01780dd0216377c2f4401f800e003c198800301120d1408f880b003204741eb846d08823a42003c00f006e00fc00085390922) (ReplayFast.packedGroup 2 0x8337001d0006004800700020054006807a80030024002846d00060004005817922920c72006c011000a11b400180010b1a14f435a8f0f155219ec107919905a5002e2c680390a7a07e2004c007001a0214025800508da000c202859d19d205e2002c019001e00240568005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31015 : (runProg 6 (evenMask 217) (s31015,get4 s31015 0) p31015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h90 h98 h102 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4416 u29 29) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R (R Z5220 u27 27) u124 124),Z859,Z859⟩,⟨(R u57 Z2091 57),(R Z6842 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3445,(R (R Z7593 u28 28) u44 44),Z3445,Z3445⟩⟩,⟨⟨(R Z269 u38 38),(R Z4749 u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1086,(R (R Z5384 u90 90) u107 107),Z1086,Z1086⟩,⟨(R u48 Z2463 48),Z6989,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3733,(R Z7768 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z453,Z4927,Z453,Z453⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5572 u29 29),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2674,Z7182,Z2674,Z2674⟩,(R Z3979 u84 84)⟩,⟨⟨Z632,(R (R Z5071 u84 84) u124 124),Z632,Z632⟩,⟨(R u98 Z1855 98),Z6720,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2957 121),Z7420,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4213⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4554 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z921,(R Z5268 u107 107),Z921,Z921⟩,⟨Z2166,Z6876,Z2166,Z2166⟩,⟨Z3519,(R Z7629 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z327 71),(R Z4782 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5422 u27 27) u29 29) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2548 121),Z7028,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3782,Z7840,Z3782,Z3782⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4952 u27 27) u29 29),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1701 65),Z5681,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,Z7241,Z2738,Z2738⟩,Z4054⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5105 u29 29) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u102 Z1900 102),Z6743,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z3059 121),Z7472,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4615 u107 107) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R Z5301 u124 124),Z976,Z976⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6896,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3613,(R Z7692 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4817 u29 29) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5471 u27 27) u124 124),Z1235,Z1235⟩,⟨Z2620,(R Z7078 u44 44),Z2620,Z2620⟩,Z3830⟩,⟨⟨Z557,Z4992,Z557,Z557⟩,⟨Z1771,(R Z5766 u124 124),Z1771,Z1771⟩,⟨Z2825,Z7285,Z2825,Z2825⟩,Z4103⟩,⟨⟨(R u71 Z749 71),(R Z5151 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1987 7),Z6776,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3326,Z7498,Z3326,Z3326⟩,(R Z4321 u27 27)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4688 u124 124),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z1054,(R (R Z5334 u29 29) u90 90),Z1054,Z1054⟩,⟨(R (R Z2344 u110 110) u125 125),Z6935,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3663,(R Z7749 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z398 1),(R Z4899 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R Z5528 u29 29),Z1376,Z1376⟩,⟨Z2652,(R Z7132 u28 28),Z2652,Z2652⟩,Z3875⟩,⟨⟨Z590,(R Z5025 u107 107),Z590,Z590⟩,⟨(R Z1817 u107 107),(R (R Z5812 u107 107) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7380,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R Z5193 u27 27) u90 90),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u71 Z2023 71),Z6803,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,Z7550,Z3385,Z3385⟩,(R Z4376 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4480 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z876,(R Z5227 u29 29),Z876,Z876⟩,⟨(R u57 Z2102 57),(R Z6846 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3452,Z7612,Z3452,Z3452⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4754 u29 29) u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1095,(R Z5391 u90 90),Z1095,Z1095⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z6996 u28 28),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3739,Z7821,Z3739,Z3739⟩⟩,⟨⟨Z460,Z4932,Z460,Z460⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5579 u29 29) u124 124),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2681,Z7197,Z2681,Z2681⟩,(R Z3996 u29 29)⟩,⟨⟨Z641,(R (R (R Z5079 u84 84) u90 90) u107 107),Z641,Z641⟩,⟨(R u98 Z1860 98),Z6726,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7437,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4229⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z943 u23 23) u27 27),Z5273,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨Z2204,Z6881,Z2204,Z2204⟩,⟨Z3528,(R Z7649 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4790 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R Z5427 u27 27) u29 29),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2573,(R Z7033 u44 44),Z2573,Z2573⟩,⟨Z3795,Z7846,Z3795,Z3795⟩⟩,⟨⟨Z522,(R Z4960 u27 27),Z522,Z522⟩,⟨(R u98 Z1741 98),Z5694,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R Z2745 u61 61),(R Z7252 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4062 u27 27)⟩,⟨⟨Z683,(R (R Z5110 u29 29) u84 84),Z683,Z683⟩,⟨Z1911,Z6747,Z1911,Z1911⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7480,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4630,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z983,(R (R Z5315 u27 27) u90 90),Z983,Z983⟩,⟨Z2310,Z6900,Z2310,Z2310⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z363 71),(R Z4822 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5479 u27 27) u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2635,Z7090,Z2635,Z2635⟩,Z3854⟩,⟨⟨Z578,Z4997,Z578,Z578⟩,⟨Z1787,Z5779,Z1787,Z1787⟩,⟨(R (R Z2848 u23 23) u56 56),Z7292,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u48 Z771 48),(R (R Z5157 u84 84) u107 107),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u7 Z1995 7),(R Z6783 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,Z7515,Z3352,Z3352⟩,(R (R Z4334 u27 27) u107 107)⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4703 u124 124),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1064,(R (R Z5354 u90 90) u107 107),Z1064,Z1064⟩,⟨Z2401,Z6948,Z2401,Z2401⟩,⟨Z3690,(R Z7753 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4907 u29 29) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u95 95),(R Z5545 u29 29),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2658,(R Z7154 u44 44),Z2658,Z2658⟩,Z3879⟩,⟨⟨Z594,(R Z5034 u124 124),Z594,Z594⟩,⟨Z1828,(R Z5830 u124 124),Z1828,Z1828⟩,⟨(R u120 Z2923 120),Z7398,(R u120 Z2923 120),(R u120 Z2923 120)⟩,(R Z4159 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5200 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u48 Z2048 48),Z6811,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3412,(R Z7562 u44 44),Z3412,Z3412⟩,(R Z4390 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R (R Z5233 u29 29) u124 124),Z887,Z887⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3491,Z7616,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z318 71),(R Z4764 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1101 u30 30),(R Z5403 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2512 57),(R Z7000 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3759,(R Z7827 u44 44),Z3759,Z3759⟩⟩,⟨⟨Z473,(R (R Z4938 u29 29) u90 90),Z473,Z473⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2693 120),Z7208,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z4018⟩,⟨⟨Z649,(R (R (R Z5086 u84 84) u90 90) u124 124),Z649,Z649⟩,⟨Z1864,Z6731,Z1864,Z1864⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7447 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4240⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4582 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),(R Z5280 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2212 u44 44),Z6886,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3546,Z7676,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R Z5446 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2585 u34 34),Z7046,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3805⟩,⟨⟨(R Z541 u107 107),(R Z4967 u29 29),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z5703 u124 124),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7272,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4074⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5129 u84 84) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u102 Z1954 102),Z6757,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7485 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨Z158,(R Z4641 u124 124),Z158,Z158⟩,⟨(R Z995 u28 28),(R (R Z5321 u27 27) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6915,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,Z7716,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z367 71),Z4862,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,(R Z5495 u27 27),Z1296,Z1296⟩,⟨Z2643,Z7104,Z2643,Z2643⟩,Z3861⟩,⟨⟨Z582,Z5013,Z582,Z582⟩,⟨Z1791,(R Z5791 u107 107),Z1791,Z1791⟩,⟨(R u120 Z2857 120),(R Z7322 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u71 Z2010 71),(R Z6789 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3359,Z7520,Z3359,Z3359⟩,(R Z4347 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4734,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R (R Z5361 u90 90) u124 124),Z1073,Z1073⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6958,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3708,(R Z7757 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z428 65),(R Z4915 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u95 95),(R (R Z5553 u29 29) u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2662,Z7161,Z2662,Z2662⟩,Z3885⟩,⟨⟨Z598,(R Z5049 u124 124),Z598,Z598⟩,⟨(R (R Z1844 u34 34) u44 44),(R Z5858 u124 124),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u57 Z2940 57),(R Z7407 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5206 u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2062 120),Z6816,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩,(R Z4400 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z5252,(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z6871,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3503,Z7624,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z322 71),Z4774,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z5410 u90 90) u124 124),Z1108,Z1108⟩,⟨(R u121 Z2541 121),Z7019,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,Z7834,Z3764,Z3764⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4946 u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5674 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2719,Z7222,Z2719,Z2719⟩,(R Z4042 u124 124)⟩,⟨⟨Z657,(R (R Z5096 u27 27) u84 84),Z657,Z657⟩,⟨(R Z1894 u38 38),Z6737,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3021 57),(R Z7451 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4258 u29 29) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4605 u107 107),Z88,Z88⟩,⟨Z969,Z5287,Z969,Z969⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6890,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3566,Z7685,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z339 7),(R Z4809 u27 27),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5464 u27 27) u107 107),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u98 Z2602 98),Z7062,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3821⟩,⟨⟨Z546,(R Z4973 u29 29),Z546,Z546⟩,⟨(R u98 (R Z1762 u66 66) 98),(R Z5757 u107 107),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u62 Z2777 62),Z7276,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4091⟩,⟨⟨(R u71 Z736 71),(R Z5134 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1977,Z6762,Z1977,Z1977⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨Z163,Z4674,Z163,Z163⟩,⟨(R Z1046 u23 23),(R (R Z5328 u29 29) u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,⟨Z3654,(R Z7727 u44 44),Z3654,Z3654⟩⟩,⟨⟨Z386,(R Z4868 u107 107),Z386,Z386⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5522 u29 29),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2647,Z7121,Z2647,Z2647⟩,Z3866⟩,⟨⟨Z586,(R Z5019 u124 124),Z586,Z586⟩,⟨(R Z1813 u107 107),(R Z5803 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7346,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩,(R (R Z4136 u29 29) u84 84)⟩,⟨⟨(R Z806 u112 112),(R Z5178 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,(R Z7529 u28 28),Z3378,Z3378⟩,(R (R Z4362 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4743,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5377 u90 90),Z1077,Z1077⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6966,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3716,(R (R Z7764 u28 28) u44 44),Z3716,Z3716⟩⟩,⟨⟨Z440,(R Z4921 u90 90),Z440,Z440⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R Z5560 u29 29),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2666,(R Z7167 u44 44),Z2666,Z2666⟩,(R Z3919 u29 29)⟩,⟨⟨Z626,(R Z5061 u84 84),Z626,Z626⟩,⟨Z1849,Z6713,Z1849,Z1849⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4199 u29 29)⟩,⟨⟨(R u65 Z851 65),(R (R Z5213 u27 27) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z2075 120),Z6834,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3428,Z7586,Z3428,Z3428⟩,(R Z4406 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4473,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5223 u29 29),Z864,Z864⟩,⟨(R u57 Z2093 57),(R Z6843 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3446,(R Z7594 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z270 u38 38),(R Z4751 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1088,(R (R Z5385 u90 90) u107 107),Z1088,Z1088⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6990,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3735,Z7818,Z3735,Z3735⟩⟩,⟨⟨Z456,(R Z4928 u107 107),Z456,Z456⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5573 u29 29),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2675,Z7185,Z2675,Z2675⟩,(R Z3986 u90 90)⟩,⟨⟨Z635,(R (R (R Z5073 u27 27) u84 84) u90 90),Z635,Z635⟩,⟨(R u98 Z1857 98),(R Z6721 u28 28),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2961 121),Z7421,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z5269,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u98 Z2171 98),(R Z6878 u44 44),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3521,Z7630,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4784 u27 27) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5423 u27 27) u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2550 121),Z7029,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3784,(R Z7843 u44 44),Z3784,Z3784⟩⟩,⟨⟨(R Z517 u27 27),(R Z4954 u27 27),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1703 65),Z5683,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2740 u61 61),Z7243,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4055⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5106 u29 29) u84 84) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u102 Z1902 102),(R Z6744 u44 44),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7474,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4626,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,(R Z5305 u124 124),Z977,Z977⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6897 u44 44),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3615,(R (R Z7693 u28 28) u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z344 7),(R Z4818 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1244 57),(R (R Z5473 u27 27) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2623,Z7079,Z2623,Z2623⟩,Z3833⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4993 u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R u63 Z2836 63),(R Z7287 u44 44),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4106⟩,⟨⟨(R Z754 u95 95),(R Z5152 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u7 Z1990 7),Z6779,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,Z7499,Z3328,Z3328⟩,(R Z4322 u27 27)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4695,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1056,(R (R Z5335 u29 29) u90 90),Z1056,Z1056⟩,⟨(R (R Z2345 u110 110) u125 125),Z6939,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3668,(R (R Z7750 u28 28) u44 44),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z402 1),(R Z4904 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R (R Z5530 u29 29) u124 124),Z1377,Z1377⟩,⟨Z2655,(R (R Z7133 u28 28) u44 44),Z2655,Z2655⟩,Z3876⟩,⟨⟨Z591,(R (R Z5027 u107 107) u124 124),Z591,Z591⟩,⟨Z1818,Z5823,Z1818,Z1818⟩,⟨(R u120 Z2914 120),Z7381,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4151 u84 84)⟩,⟨⟨Z811,(R Z5196 u90 90),Z811,Z811⟩,⟨Z2024,Z6804,Z2024,Z2024⟩,⟨Z3386,(R Z7557 u44 44),Z3386,Z3386⟩,(R Z4383 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4482,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z5229 u29 29),Z877,Z877⟩,⟨(R u121 Z2115 121),(R Z6847 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,Z7613,Z3454,Z3454⟩⟩,⟨⟨(R Z294 u66 66),(R Z4758 u84 84),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1097 u30 30),(R Z5392 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R Z6997 u28 28) u44 44),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3741,Z7822,Z3741,Z3741⟩⟩,⟨⟨Z462,Z4933,Z462,Z462⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R Z5582 u29 29) u124 124),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2682,(R Z7198 u44 44),Z2682,Z2682⟩,Z4002⟩,⟨⟨Z644,(R (R Z5080 u84 84) u90 90),Z644,Z644⟩,⟨Z1861,(R Z6727 u44 44),Z1861,Z1861⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7439,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4235⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4571,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z954,(R Z5275 u124 124),Z954,Z954⟩,⟨Z2207,Z6882,Z2207,Z2207⟩,⟨Z3530,(R Z7650 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z332 71),(R Z4791 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5429 u27 27) u29 29) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2581 u34 34),Z7034,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3799,(R Z7849 u44 44),Z3799,Z3799⟩⟩,⟨⟨Z525,(R Z4961 u27 27),Z525,Z525⟩,⟨(R u102 (R u98 Z1743 98) 102),(R Z5696 u124 124),(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨Z2761,(R (R Z7253 u28 28) u44 44),Z2761,Z2761⟩,(R Z4066 u29 29)⟩,⟨⟨Z689,(R (R Z5111 u29 29) u84 84),Z689,Z689⟩,⟨Z1914,Z6749,Z1914,Z1914⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7481,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨Z141,Z4631,Z141,Z141⟩,⟨Z986,(R (R Z5317 u27 27) u90 90),Z986,Z986⟩,⟨Z2313,Z6910,Z2313,Z2313⟩,⟨Z3620,Z7713,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4824 u29 29) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5482 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2637,(R Z7097 u28 28),Z2637,Z2637⟩,Z3858⟩,⟨⟨Z579,Z4998,Z579,Z579⟩,⟨Z1788,(R Z5781 u124 124),Z1788,Z1788⟩,⟨(R u120 Z2852 120),Z7300,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R u48 Z773 48),(R (R Z5159 u84 84) u107 107),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u7 Z1996 7),Z6786,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,Z7517,Z3353,Z3353⟩,(R (R Z4335 u27 27) u107 107)⟩⟩,⟨⟨⟨Z194,(R Z4704 u124 124),Z194,Z194⟩,⟨Z1067,(R Z5355 u90 90),Z1067,Z1067⟩,⟨(R u48 Z2402 48),Z6953,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3691,(R Z7754 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z422 65),(R Z4909 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u95 95),(R Z5547 u29 29),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2659,Z7155,Z2659,Z2659⟩,Z3880⟩,⟨⟨Z595,Z5042,Z595,Z595⟩,⟨Z1837,(R Z5833 u124 124),Z1837,Z1837⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7400,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z5202 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6813,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3413,(R Z7563 u44 44),Z3413,Z3413⟩,(R Z4391 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4492,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5248,Z897,Z897⟩,⟨(R u121 Z2128 121),Z6867,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4766 u84 84) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1102 u30 30),(R Z5404 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2518 57),Z7016,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3760,(R Z7828 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z479,(R Z4940 u90 90),Z479,Z479⟩,⟨(R u1 Z1678 1),Z5668,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u120 Z2698 120),(R Z7211 u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z4030⟩,⟨⟨Z651,(R (R (R Z5088 u27 27) u29 29) u84 84),Z651,Z651⟩,⟨Z1869,Z6732,Z1869,Z1869⟩,⟨Z3018,(R Z7448 u28 28),Z3018,Z3018⟩,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4590 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z5281 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2213 u44 44),Z6887,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3550,(R Z7682 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4797 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5448 u27 27),Z1182,Z1182⟩,⟨(R Z2586 u34 34),Z7048,(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3806⟩,⟨⟨(R Z543 u107 107),(R Z4969 u29 29),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z5753 u107 107),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7273,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4082⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5130 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6759,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨Z3317,Z7486,Z3317,Z3317⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4642 u124 124),Z160,Z160⟩,⟨(R Z996 u28 28),(R (R Z5322 u27 27) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6919,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,Z7718,Z3647,Z3647⟩⟩,⟨⟨(R u71 Z368 71),Z4863,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5497 u27 27) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2644,Z7105,Z2644,Z2644⟩,Z3862⟩,⟨⟨Z583,Z5015,Z583,Z583⟩,⟨Z1794,(R Z5792 u107 107),Z1794,Z1794⟩,⟨(R u120 Z2858 120),Z7325,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z785,(R Z5166 u84 84),Z785,Z785⟩,⟨(R u71 Z2012 71),Z6790,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3372,(R Z7524 u28 28),Z3372,Z3372⟩,(R Z4348 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4736 u27 27),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,(R (R Z5373 u90 90) u107 107),Z1074,Z1074⟩,⟨(R u63 Z2413 63),(R Z6961 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3710,(R (R Z7759 u28 28) u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z430 65),(R Z4916 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1393 u95 95),(R (R Z5554 u29 29) u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2663,(R Z7163 u44 44),Z2663,Z2663⟩,Z3899⟩,⟨⟨Z599,(R Z5052 u124 124),Z599,Z599⟩,⟨(R u98 Z1845 98),(R Z5864 u124 124),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2941 57),Z7408,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5208 u27 27) u29 29),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z6819 u28 28),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨Z3424,Z7581,Z3424,Z3424⟩,(R Z4402 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4505 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z915 u66 66) u90 90),Z5253,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6872,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3505,Z7625,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z324 71),Z4776,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R (R Z5413 u90 90) u124 124),Z1114,Z1114⟩,⟨(R u121 Z2542 121),Z7020,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3776,Z7835,Z3776,Z3776⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z4947 u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5675 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2722,(R Z7223 u44 44),Z2722,Z2722⟩,(R Z4049 u84 84)⟩,⟨⟨Z663,(R (R Z5097 u27 27) u84 84),Z663,Z663⟩,⟨Z1897,(R Z6738 u28 28),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7469,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4259 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4606 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z971,Z5288,Z971,Z971⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z6891 u28 28),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3568,Z7686,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4811 u27 27) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R Z5467 u27 27),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7072 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3823⟩,⟨⟨Z547,(R Z4974 u29 29),Z547,Z547⟩,⟨Z1765,(R (R Z5759 u107 107) u124 124),Z1765,Z1765⟩,⟨(R u62 Z2781 62),Z7278,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4098⟩,⟨⟨(R u71 Z740 71),(R (R Z5136 u84 84) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1981 7),(R Z6769 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩,(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨Z164,Z4675,Z164,Z164⟩,⟨(R (R Z1049 u23 23) u29 29),(R (R Z5330 u29 29) u90 90),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z2336,Z6926,Z2336,Z2336⟩,⟨Z3656,(R Z7728 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z387,Z4877,Z387,Z387⟩,⟨Z1369,(R (R Z5523 u29 29) u107 107),Z1369,Z1369⟩,⟨Z2648,Z7123,Z2648,Z2648⟩,Z3868⟩,⟨⟨Z587,(R Z5021 u107 107),Z587,Z587⟩,⟨Z1814,(R (R Z5805 u107 107) u124 124),Z1814,Z1814⟩,⟨(R u120 Z2910 120),Z7347,(R u120 Z2910 120),(R u120 Z2910 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5181 u84 84) u124 124),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u71 Z2019 71),(R Z6796 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,Z7547,Z3380,Z3380⟩,(R (R Z4363 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4745,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5378 u90 90),Z1079,Z1079⟩,⟨(R (R Z2451 u112 112) u127 127),Z6969,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3718,(R (R Z7765 u28 28) u44 44),Z3718,Z3718⟩⟩,⟨⟨Z446,(R Z4922 u27 27),Z446,Z446⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5561 u29 29),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2668,(R Z7168 u44 44),Z2668,Z2668⟩,(R Z3939 u107 107)⟩,⟨⟨Z628,(R (R Z5064 u84 84) u107 107),Z628,Z628⟩,⟨Z1850,Z6714,Z1850,Z1850⟩,⟨(R (R u57 Z2948 57) u61 61),Z7416,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R Z4200 u29 29)⟩,⟨⟨(R u65 Z853 65),(R Z5214 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2083,(R Z6835 u44 44),Z2083,Z2083⟩,⟨Z3430,(R Z7590 u28 28),Z3430,Z3430⟩,(R Z4407 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4474,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z865,(R Z5225 u29 29),Z865,Z865⟩,⟨(R u57 Z2095 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3447,(R Z7595 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4752 u84 84) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1089,(R (R Z5386 u90 90) u107 107),Z1089,Z1089⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z6994 u28 28),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3737,(R Z7819 u44 44),Z3737,Z3737⟩⟩,⟨⟨Z457,Z4929,Z457,Z457⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z5575 u29 29) u124 124),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2676,(R Z7192 u28 28),Z2676,Z2676⟩,(R Z3990 u27 27)⟩,⟨⟨Z637,(R (R (R Z5074 u29 29) u84 84) u90 90),Z637,Z637⟩,⟨(R u98 Z1858 98),Z6724,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u121 Z2962 121),Z7427,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4222⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u23 23),Z5271,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u98 Z2177 98),(R Z6879 u44 44),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3522,(R Z7647 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4785 u29 29) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5425 u27 27) u29 29),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2551 121),(R Z7031 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3789,(R Z7844 u44 44),Z3789,Z3789⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4956 u27 27),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u65 Z1704 65),(R Z5685 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2741 u61 61),(R Z7244 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩,(R Z4058 u90 90)⟩,⟨⟨Z679,(R (R Z5107 u29 29) u84 84),Z679,Z679⟩,⟨(R u102 Z1903 102),Z6745,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7477,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4627,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z980,(R Z5308 u124 124),Z980,Z980⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,⟨Z3616,(R Z7694 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z361 71),(R Z4820 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1245 57),(R (R Z5475 u27 27) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2629,Z7080,Z2629,Z2629⟩,Z3835⟩,⟨⟨Z575,Z4994,Z575,Z575⟩,⟨Z1779,Z5775,Z1779,Z1779⟩,⟨(R u63 Z2839 63),(R Z7288 u44 44),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4107⟩,⟨⟨Z758,(R Z5153 u84 84),Z758,Z758⟩,⟨(R u7 Z1992 7),Z6780,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,Z7506,Z3337,Z3337⟩,(R Z4323 u27 27)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4701 u124 124),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1058,(R (R Z5336 u29 29) u90 90),Z1058,Z1058⟩,⟨(R (R Z2346 u110 110) u125 125),Z6941,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3670,(R Z7751 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4905 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R (R Z5542 u29 29) u107 107),Z1381,Z1381⟩,⟨Z2656,(R Z7135 u28 28),Z2656,Z2656⟩,Z3877⟩,⟨⟨Z592,Z5030,Z592,Z592⟩,⟨Z1824,Z5824,Z1824,Z1824⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z7392 u44 44),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5198 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,⟨Z3388,Z7559,Z3388,Z3388⟩,(R Z4384 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4489,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z879,(R Z5230 u29 29),Z879,Z879⟩,⟨(R u121 Z2117 121),Z6864,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,(R Z7614 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4759 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1098 u30 30),(R Z5393 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2507,(R Z6998 u28 28),Z2507,Z2507⟩,⟨Z3756,(R Z7823 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z467,(R Z4935 u124 124),Z467,Z467⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z5663 u107 107),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2686,Z7199,Z2686,Z2686⟩,Z4010⟩,⟨⟨Z646,(R (R Z5083 u84 84) u90 90),Z646,Z646⟩,⟨Z1862,Z6728,Z1862,Z1862⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7442,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,(R Z5277 u107 107),Z958,Z958⟩,⟨Z2209,Z6884,Z2209,Z2209⟩,⟨Z3531,(R Z7651 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z333 71),(R Z4793 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5444 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2582,Z7040,Z2582,Z2582⟩,⟨Z3801,(R Z7850 u44 44),Z3801,Z3801⟩⟩,⟨⟨Z531,(R Z4962 u27 27),Z531,Z531⟩,⟨(R u102 (R u98 Z1744 98) 102),Z5698,(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨Z2764,(R Z7254 u28 28),Z2764,Z2764⟩,(R Z4067 u29 29)⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5113 u29 29) u84 84) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1923,Z6751,Z1923,Z1923⟩,⟨(R u63 Z3228 63),(R Z7483 u44 44),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R Z4282 u90 90)⟩⟩,⟨⟨⟨Z155,Z4634,Z155,Z155⟩,⟨Z989,(R (R (R Z5318 u27 27) u90 90) u107 107),Z989,Z989⟩,⟨(R (R Z2316 u46 46) u61 61),Z6912,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,(R Z7714 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z365 71),Z4843,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5484 u27 27),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2640,Z7100,Z2640,Z2640⟩,Z3859⟩,⟨⟨Z580,(R Z5000 u124 124),Z580,Z580⟩,⟨Z1789,(R Z5784 u124 124),Z1789,Z1789⟩,⟨(R u120 Z2854 120),Z7301,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u48 (R u32 Z774 32) 48),(R (R Z5160 u84 84) u107 107),(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u7 Z1997 7),Z6787,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R Z7518 u44 44),Z3355,Z3355⟩,(R Z4338 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R Z5357 u90 90),Z1070,Z1070⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6954,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3696,(R (R Z7755 u28 28) u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z424 65),(R Z4911 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u95 95),(R (R Z5549 u29 29) u124 124),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2660,Z7156,Z2660,Z2660⟩,Z3881⟩,⟨⟨Z596,Z5043,Z596,Z596⟩,⟨(R (R Z1839 u34 34) u44 44),Z5853,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u120 (R Z2927 u118 118) 120),Z7404,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩,(R Z4168 u84 84)⟩,⟨⟨(R u1 Z827 1),(R Z5203 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z2057 102),(R Z6814 u44 44),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3415,Z7564,Z3415,Z3415⟩,(R Z4397 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4494,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z5249 u107 107),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R Z2131 u107 107),Z6869,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3500,Z7621,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z320 71),(R Z4768 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,(R (R Z5406 u90 90) u124 124),Z1103,Z1103⟩,⟨(R u121 Z2535 121),Z7017,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z7830,Z3762,Z3762⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4942 u90 90),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5670 u124 124),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u120 Z2704 120),(R Z7217 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z4031⟩,⟨⟨Z652,(R (R Z5090 u27 27) u84 84),Z652,Z652⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7449 u28 28) u44 44),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z967 u84 84),(R (R Z5283 u107 107) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2214 u44 44),Z6888,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3551,(R Z7683 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4799 u27 27) u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 Z1193 32),(R Z5449 u27 27),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u98 Z2589 98),(R Z7049 u44 44),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3810⟩,⟨⟨(R Z544 u107 107),(R (R Z4970 u29 29) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u98 Z1752 98),(R Z5755 u107 107),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7274 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4083⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5132 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6760 u44 44),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨Z3318,Z7487,Z3318,Z3318⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4643 u124 124),Z161,Z161⟩,⟨Z1023,(R (R Z5323 u27 27) u90 90),Z1023,Z1023⟩,⟨(R Z2321 u61 61),Z6920,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3649,(R Z7723 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z369 71),Z4864,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5501 u27 27) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2645,Z7112,Z2645,Z2645⟩,Z3863⟩,⟨⟨Z584,Z5016,Z584,Z584⟩,⟨Z1797,(R (R Z5794 u107 107) u124 124),Z1797,Z1797⟩,⟨Z2863,Z7337,Z2863,Z2863⟩,(R (R Z4131 u27 27) u84 84)⟩,⟨⟨Z795,(R Z5168 u84 84),Z795,Z795⟩,⟨(R u71 Z2013 71),Z6791,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,(R Z7526 u28 28),Z3373,Z3373⟩,(R Z4353 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4737 u29 29),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R Z5374 u90 90),Z1075,Z1075⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6964,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3713,(R Z7761 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z431 65),(R Z4917 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R Z5555 u29 29) u107 107),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2664,Z7165,Z2664,Z2664⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R (R Z5058 u27 27) u84 84),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R u98 Z1846 98),Z6029,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2945 57),Z7409,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4183 u84 84) u124 124)⟩,⟨⟨(R u65 Z847 65),(R Z5210 u27 27),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z2069 102),(R Z6829 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3425,Z7583,Z3425,Z3425⟩,(R Z4403 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4506 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),Z5254,(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z6874 u44 44),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3506,(R Z7627 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z325 71),Z4778,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5419 u27 27) u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2544 121),Z7021,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3778,(R Z7837 u44 44),Z3778,Z3778⟩⟩,⟨⟨Z493,(R Z4948 u90 90),Z493,Z493⟩,⟨(R u65 Z1698 65),(R Z5676 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,Z7224,Z2731,Z2731⟩,(R Z4050 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5100 u27 27) u84 84) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u102 Z1898 102),Z6741,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7470 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4260 u29 29) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4607 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,(R Z5290 u124 124),Z973,Z973⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),Z6894,(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3569,(R Z7690 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z341 7),(R Z4814 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1224 120),(R Z5468 u27 27),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2613,Z7075,Z2613,Z2613⟩,Z3824⟩,⟨⟨Z548,(R Z4975 u29 29),Z548,Z548⟩,⟨Z1767,Z5762,Z1767,Z1767⟩,⟨(R u62 Z2790 62),Z7281,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4099⟩,⟨⟨(R u71 Z742 71),(R (R Z5148 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1984 7),Z6773,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,Z7496,Z3323,Z3323⟩,(R (R Z4314 u27 27) u29 29)⟩⟩,⟨⟨⟨Z165,(R Z4686 u124 124),Z165,Z165⟩,⟨Z1051,(R (R (R Z5331 u29 29) u90 90) u107 107),Z1051,Z1051⟩,⟨Z2339,Z6931,Z2339,Z2339⟩,⟨Z3658,(R Z7729 u44 44),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z389 1),(R Z4881 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5524 u29 29),Z1370,Z1370⟩,⟨Z2649,Z7126,Z2649,Z2649⟩,Z3873⟩,⟨⟨Z588,(R Z5023 u107 107),Z588,Z588⟩,⟨(R Z1815 u107 107),(R Z5807 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2911 120),(R Z7356 u28 28),(R u120 Z2911 120),(R u120 Z2911 120)⟩,(R Z4144 u84 84)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5183 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z2021 71),Z6801,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z7548 u44 44),Z3382,Z3382⟩,(R (R Z4364 u27 27) u124 124)⟩⟩,⟨⟨⟨Z247,Z4746,Z247,Z247⟩,⟨Z1082,(R (R Z5380 u90 90) u124 124),Z1082,Z1082⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6980,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3719,(R Z7766 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z450,(R Z4923 u29 29),Z450,Z450⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5562 u29 29),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2669,Z7170,Z2669,Z2669⟩,(R Z3967 u124 124)⟩,⟨⟨Z629,(R Z5068 u84 84),Z629,Z629⟩,⟨Z1852,Z6716,Z1852,Z1852⟩,⟨(R u121 Z2955 121),Z7418,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4205⟩,⟨⟨(R u65 Z854 65),(R Z5216 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2086 57),Z6837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3437,(R Z7591 u28 28),Z3437,Z3437⟩,(R (R Z4414 u29 29) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4478 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R (R Z5226 u29 29) u107 107),Z875,Z875⟩,⟨(R u57 Z2100 57),(R Z6845 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3451,(R Z7596 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4753 u27 27) u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1092,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1092,Z1092⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6995 u28 28),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3738,Z7820,Z3738,Z3738⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5577 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2680,Z7195,Z2680,Z2680⟩,(R Z3994 u29 29)⟩,⟨⟨Z638,(R (R Z5076 u84 84) u90 90),Z638,Z638⟩,⟨(R u98 Z1859 98),Z6725,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2963 121),(R Z7434 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4567,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z942 u23 23) u27 27),Z5272,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6880 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3524,(R (R Z7648 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z330 71),(R Z4789 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5426 u27 27) u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2560,(R Z7032 u44 44),Z2560,Z2560⟩,⟨Z3793,(R Z7845 u44 44),Z3793,Z3793⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R (R Z4957 u27 27) u107 107),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u102 (R u98 Z1739 98) 102),Z5693,(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨(R Z2744 u61 61),(R Z7250 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,(R Z4059 u90 90)⟩,⟨⟨Z680,(R (R Z5109 u29 29) u84 84),Z680,Z680⟩,⟨(R u102 Z1905 102),Z6746,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7479 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4277 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4628,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R (R Z5313 u27 27) u29 29) u90 90),Z982,Z982⟩,⟨Z2306,Z6899,Z2306,Z2306⟩,⟨Z3618,(R Z7695 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z362 71),(R Z4821 u29 29),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R (R Z5477 u27 27) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2632,(R Z7085 u28 28),Z2632,Z2632⟩,Z3837⟩,⟨⟨Z576,Z4996,Z576,Z576⟩,⟨Z1782,(R Z5777 u124 124),Z1782,Z1782⟩,⟨(R u63 Z2842 63),(R Z7289 u44 44),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4114 u124 124)⟩,⟨⟨(R u32 Z770 32),(R (R Z5155 u84 84) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u7 Z1993 7),Z6782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩,(R Z4330 u27 27)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4702 u124 124),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1060,(R (R (R Z5338 u29 29) u90 90) u124 124),Z1060,Z1060⟩,⟨(R Z2347 u125 125),Z6947,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3689,(R Z7752 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4906 u27 27) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,(R Z5543 u29 29),Z1387,Z1387⟩,⟨Z2657,Z7153,Z2657,Z2657⟩,Z3878⟩,⟨⟨Z593,Z5032,Z593,Z593⟩,⟨Z1825,(R Z5826 u124 124),Z1825,Z1825⟩,⟨(R u128 (R u120 Z2922 120) 128),(R Z7394 u44 44),(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩,(R Z4158 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5199 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 Z2035 48),(R Z6808 u28 28),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3390,(R Z7561 u44 44),Z3390,Z3390⟩,(R (R Z4386 u29 29) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4490,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,(R Z5231 u29 29),Z882,Z882⟩,⟨(R u121 Z2119 121),(R Z6865 u44 44),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,Z7615,Z3458,Z3458⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z4762 u84 84),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R Z1100 u30 30),(R (R Z5395 u90 90) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2509 57),(R Z6999 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3758,Z7824,Z3758,Z3758⟩⟩,⟨⟨Z470,(R (R Z4937 u27 27) u90 90),Z470,Z470⟩,⟨Z1659,Z5664,Z1659,Z1659⟩,⟨(R Z2689 u56 56),Z7200,(R Z2689 u56 56),(R Z2689 u56 56)⟩,(R Z4014 u107 107)⟩,⟨⟨Z647,(R (R Z5084 u84 84) u90 90),Z647,Z647⟩,⟨Z1863,Z6729,Z1863,Z1863⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4237⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4581 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z961,(R Z5279 u107 107),Z961,Z961⟩,⟨(R Z2210 u44 44),Z6885,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3545,Z7668,Z3545,Z3545⟩⟩,⟨⟨Z334,(R Z4794 u90 90),Z334,Z334⟩,⟨(R u71 Z1171 71),(R (R Z5445 u27 27) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2584 u34 34),(R Z7043 u28 28),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3803,(R Z7851 u44 44),Z3803,Z3803⟩⟩,⟨⟨Z540,(R (R Z4964 u27 27) u124 124),Z540,Z540⟩,⟨(R u98 Z1746 98),(R Z5700 u124 124),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7255 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4068 u29 29)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5128 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6754 u28 28),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7484 u44 44),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z156,Z4635,Z156,Z156⟩,⟨(R Z992 u28 28),(R (R Z5319 u27 27) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6913 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,Z7715,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z366 71),Z4860,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z5486 u27 27) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2642,Z7102,Z2642,Z2642⟩,Z3860⟩,⟨⟨Z581,(R Z5012 u107 107),Z581,Z581⟩,⟨Z1790,(R Z5790 u107 107),Z1790,Z1790⟩,⟨(R u120 Z2855 120),Z7314,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R (R Z5161 u84 84) u107 107),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u71 Z2007 71),Z6788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,Z7519,Z3357,Z3357⟩,(R Z4345 u27 27)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4733 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R Z5359 u90 90),Z1072,Z1072⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6955 u44 44),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3707,(R Z7756 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z427 65),(R Z4913 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5551 u29 29) u107 107),Z1391,Z1391⟩,⟨Z2661,Z7158,Z2661,Z2661⟩,Z3882⟩,⟨⟨Z597,(R Z5045 u124 124),Z597,Z597⟩,⟨(R (R Z1842 u34 34) u44 44),(R Z5855 u124 124),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u57 Z2939 57),Z7406,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5204 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6815,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨Z3417,(R Z7568 u28 28),Z3417,Z3417⟩,(R Z4399 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4497,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z913 u66 66) u84 84),Z5250,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z2136,(R Z6870 u44 44),Z2136,Z2136⟩,⟨Z3501,(R Z7623 u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z321 71),(R Z4770 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5408 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2538 121),(R Z7018 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,Z7831,Z3763,Z3763⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4944 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5672 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2716 u84 84) u124 124),Z7220,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,Z4034⟩,⟨⟨Z653,(R (R Z5092 u27 27) u84 84),Z653,Z653⟩,⟨(R Z1893 u38 38),Z6735,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7450 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4254 u27 27) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4603 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z968 u84 84),Z5286,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2283,Z6889,Z2283,Z2283⟩,⟨Z3564,(R Z7684 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z338 7),(R Z4807 u27 27),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1199 32),(R (R Z5452 u27 27) u124 124),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u98 Z2596 98),Z7051,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3811⟩,⟨⟨(R Z545 u107 107),(R Z4971 u29 29),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z5756 u107 107),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R Z2771 u125 125),Z7275,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z5133 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6761,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3319,Z7490,Z3319,Z3319⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨Z162,(R Z4644 u124 124),Z162,Z162⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R (R Z5325 u27 27) u90 90) u124 124),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨Z2332,(R Z6922 u28 28),Z2332,Z2332⟩,⟨Z3651,Z7725,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z370 71),(R Z4866 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1312 u28 28),(R (R Z5504 u27 27) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2646,(R Z7118 u28 28),Z2646,Z2646⟩,Z3864⟩,⟨⟨Z585,Z5017,Z585,Z585⟩,⟨Z1803,(R Z5802 u107 107),Z1803,Z1803⟩,⟨(R Z2877 u127 127),Z7340,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4135 u29 29) u84 84)⟩,⟨⟨(R Z805 u96 96),(R (R Z5170 u84 84) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3375,(R (R Z7527 u28 28) u44 44),Z3375,Z3375⟩,(R Z4355 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4739,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5376 u90 90),Z1076,Z1076⟩,⟨(R (R Z2449 u107 107) u112 112),Z6965,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3715,(R (R Z7763 u28 28) u44 44),Z3715,Z3715⟩⟩,⟨⟨Z436,(R (R Z4919 u84 84) u124 124),Z436,Z436⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z5557 u29 29) u107 107) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2665,Z7166,Z2665,Z2665⟩,(R Z3915 u27 27)⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z5059 u29 29) u84 84),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R u98 Z1847 98),(R Z6689 u44 44),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u57 Z2946 57),Z7412,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5212 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6832,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3427,(R Z7584 u44 44),Z3427,Z3427⟩,(R Z4405 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4508 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5256 u124 124),Z917,Z917⟩,⟨(R u98 Z2164 98),Z6875,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3512,(R Z7628 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z326 71),Z4780,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1125 u118 118),(R (R Z5421 u27 27) u29 29),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2547 121),Z7025,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3780,(R Z7838 u44 44),Z3780,Z3780⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4950 u90 90) u124 124),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u65 Z1700 65),(R (R Z5678 u107 107) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z7225,Z2735,Z2735⟩,Z4053⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5103 u29 29) u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u102 Z1899 102),Z6742,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3032 57),Z7471,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4265 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4614 u107 107) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z5298,Z974,Z974⟩,⟨(R (R Z2292 u107 107) u124 124),Z6895,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3570,(R Z7691 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z342 7),(R Z4816 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5469 u27 27),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2619,Z7077,Z2619,Z2619⟩,Z3825⟩,⟨⟨Z551,(R (R Z4977 u29 29) u124 124),Z551,Z551⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z7283 u44 44),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z4102⟩,⟨⟨(R u71 Z746 71),(R Z5149 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1986 7),(R Z6775 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3325,(R Z7497 u44 44),Z3325,Z3325⟩,(R (R Z4315 u27 27) u29 29)⟩⟩,⟨⟨⟨Z166,(R Z4687 u124 124),Z166,Z166⟩,⟨Z1053,(R (R Z5332 u29 29) u90 90),Z1053,Z1053⟩,⟨(R (R Z2342 u110 110) u125 125),Z6933,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3661,Z7730,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z392 1),(R Z4892 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R Z5526 u29 29),Z1375,Z1375⟩,⟨Z2651,(R Z7130 u28 28),Z2651,Z2651⟩,Z3874⟩,⟨⟨Z589,(R Z5024 u107 107),Z589,Z589⟩,⟨(R Z1816 u107 107),(R (R Z5809 u107 107) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7377,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,(R Z4149 u84 84)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5185 u84 84) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z2022 71),(R Z6802 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,Z7549,Z3384,Z3384⟩,(R Z4374 u29 29)⟩⟩,⟨⟨⟨Z268,Z4747,Z268,Z268⟩,⟨Z1083,(R (R Z5382 u90 90) u107 107),Z1083,Z1083⟩,⟨(R (R Z2453 u107 107) u127 127),Z6985,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3722,(R Z7767 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z452,Z4925,Z452,Z452⟩,⟨Z1490,(R (R Z5564 u29 29) u124 124),Z1490,Z1490⟩,⟨Z2670,Z7172,Z2670,Z2670⟩,Z3974⟩,⟨⟨Z631,(R Z5069 u84 84),Z631,Z631⟩,⟨Z1854,Z6718,Z1854,Z1854⟩,⟨(R u121 Z2956 121),(R Z7419 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4206⟩,⟨⟨(R u65 Z856 65),(R Z5218 u27 27),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2089 57),(R Z6841 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3443,(R Z7592 u28 28),Z3443,Z3443⟩,(R (R Z4415 u29 29) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31015 ok31015)
