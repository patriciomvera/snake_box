import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s27624 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117015861950873696) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 1026920777309962294) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 138002265882656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293449) (lf 7969876249829001691198) (lf 3293449) (lf 3293449))) (node (node (lf 684626317392527492) (lf 9150566928849641881624) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1117019159478976570) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426767385) (lf 138003608223814) (lf 66526426767385) (lf 66526426767385)) (lf 3195211)) (node (node (lf 12013723795) (lf 981870489130188828) (lf 12013723795) (lf 12013723795)) (node (lf 16711688375) (lf 125352782102600) (lf 16711688375) (lf 16711688375)) (node (lf 1099004218327990436) (lf 7969741112153366380552) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 83572212318232)) (node (node (lf 32437539397651) (lf 1080958477025542188) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289283) (lf 137998104789004) (lf 117111747289283) (lf 117111747289283)) (node (lf 1666396739890462770) (lf 7010456383720266088468) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035927979182309430))) (node (node (node (lf 1597573) (lf 136348771008632) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 1080963973643829302) (lf 15369347237) (lf 15369347237)) (node (lf 1728595) (lf 1130496976098770982) (lf 1728595) (lf 1728595)) (lf 3211543)) (node (node (lf 81000834017446539126980612) (lf 8486276978811053899804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 8265060184905422045248) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 7010393326728413020168) (lf 122610245066907) (lf 122610245066907)) (lf 3440987)) (node (node (lf 117110136283283) (lf 8486313016404165951532) (lf 117110136283283) (lf 117110136283283)) (node (lf 532539) (lf 1035947768177016922) (lf 532539) (lf 532539)) (node (lf 7584145509) (lf 8191210127429340741640) (lf 7584145509) (lf 7584145509)) (lf 774704907143184412)) (node (node (lf 18143888236557) (lf 1080962874132086836) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736542807803314182) (lf 1130488178797658132) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224480056518695862450) (lf 882786895523250196) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 7114014727))) (node (node (node (lf 4630585349) (lf 8264952076524132401176) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 1026926274868150330) (lf 12282355879) (lf 12282355879)) (node (lf 1531272257522401300) (lf 1130511270018580522) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3162407)) (node (node (lf 647199) (lf 819740902544556060) (lf 647199) (lf 647199)) (node (lf 91882494649641645491191824) (lf 1035933474525855808) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1826911) (lf 6272568599774962565128) (lf 1826911) (lf 1826911)) (lf 3457387)) (node (node (lf 30238247673875) (lf 94566456180780) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823216705591) (lf 1130480481410842632) (lf 69823216705591) (lf 69823216705591)) (node (lf 16175177933) (lf 6051198665889813790732) (lf 16175177933) (lf 16175177933)) (lf 94567328596012)) (node (node (lf 4228128799) (lf 1008905279020531764) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 137998775877654) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 972859988790263830) (lf 2039929) (lf 2039929)) (lf 105561572507655))) (node (node (node (lf 13221798021) (lf 8043645190834743672856) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1117004865827602490) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 135254830153938) (lf 1103489673596534846) (lf 135254830153938) (lf 135254830153938)) (lf 3391797)) (node (node (lf 3288473613) (lf 8412580074508629049372) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 1080980466318344264) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305049) (lf 882780298318970888) (lf 15101305049) (lf 15101305049)) (lf 3416479)) (node (node (lf 48930482233367) (lf 8486421102795223040044) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047604256) (lf 1130507969201946632) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69826438291535) (lf 7969687071156861091852) (lf 69826438291535) (lf 69826438291535)) (lf 98965106786356)) (node (node (lf 53328528777241) (lf 9150593965840568942644) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495237412451287052) (lf 1130507970409906202) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3187075) (lf 118753161953312) (lf 3187075) (lf 3187075)) (lf 954875280248963148)))) (node (node (node (node (lf 548871) (lf 1117018061242564708) (lf 548871) (lf 548871)) (node (lf 15235113123) (lf 100064014319670) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 1130494776941264932) (lf 6375989319) (lf 6375989319)) (node (lf 3244301) (lf 999906875724578884) (lf 3244301) (lf 3244301))) (node (node (lf 352267) (lf 8855464059666025971736) (lf 352267) (lf 352267)) (node (lf 129753983303844) (lf 8456585274) (lf 129753983303844) (lf 129753983303844)) (node (lf 16711950553) (lf 1130525565817438282) (lf 16711950553) (lf 16711950553)) (lf 3375437)) (node (node (lf 7748434236364146507923) (lf 9150611967044938924060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953493657) (lf 131949851967560) (lf 12953493657) (lf 12953493657)) (node (lf 7449927751) (lf 765686708141637640) (lf 7449927751) (lf 7449927751)) (lf 918817895927611416)) (node (node (lf 85231410240267290920763402) (lf 7822239241346715402292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111747289221) (lf 1103475376589717516) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007251) (lf 747678904554356756) (lf 2007251) (lf 2007251)) (lf 105557411708939))) (node (node (node (lf 1597575) (lf 7084252369413516525592) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 8486457137089800208438) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 95118293049477) (lf 810733698726395932) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 8412670166292385923136) (lf 12819226795) (lf 12819226795)) (node (lf 9224362949183415074970) (lf 7969624018563054534664) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3318163)) (node (node (lf 117110136316053) (lf 810742499382820908) (lf 117110136316053) (lf 117110136316053)) (node (lf 532533) (lf 1080983765792981082) (lf 532533) (lf 532533)) (node (lf 7584145481) (lf 7969876220142187741192) (lf 7584145481) (lf 7584145481)) (lf 864776899690758172)) (node (node (lf 10477894764999764770828) (lf 7822284277342989189172) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4899528773) (lf 1130494775867523092) (lf 4899528773) (lf 4899528773)) (node (lf 2007221) (lf 999880487445512212) (lf 2007221) (lf 2007221)) (lf 136347495383051))) (node (node (node (lf 2483200005) (lf 9150395792063801491480) (lf 2483200005) (lf 2483200005)) (node (lf 1368229) (lf 1116998268757737530) (lf 1368229) (lf 1368229)) (node (lf 119311307415701) (lf 1130525563669954602) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 1187975) (lf 981870486714007580) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1080969471202246720) (lf 3959873587) (lf 3959873587)) (node (lf 105785658228184424664121374) (lf 7453160220494521352200) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3342703)) (node (node (lf 10256632915856673923078) (lf 864785693569187884) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372719) (lf 1130485978969063432) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301)) (lf 981879286095626284)) (node (node (lf 6375596059) (lf 1080962874132201524) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 137998776008726) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056411) (lf 84667093221402) (lf 2056411) (lf 2056411)) (lf 112159514787912))) (node (node (node (lf 319495) (lf 981868287690866712) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 1035947767908483130) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 135254830153878) (lf 1130522266477199422) (lf 135254830153878) (lf 135254830153878)) (lf 3244351)) (node (node (lf 9731940489) (lf 864776898818342940) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 1026940568519524424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504023779) (lf 999873890375434248) (lf 15504023779) (lf 15504023779)) (lf 3473791)) (node (node (lf 10330573015638421438472) (lf 8486484153190006341676) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5033730115) (lf 137997836664840) (lf 5033730115) (lf 5033730115)) (node (lf 16108085478) (lf 909804095509102604) (lf 16108085478) (lf 16108085478)) (lf 981883684142137396)) (node (node (lf 53328528744465) (lf 9150611980239078457396) (lf 53328528744465) (lf 53328528744465)) (node (lf 15906480331) (lf 1130514567479771162) (lf 15906480331) (lf 15906480331)) (node (lf 3252619) (lf 8781415882289246978086) (lf 3252619) (lf 3252619)) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 1080990363735162982) (lf 286739) (lf 286739)) (node (lf 10773348923200854310916) (lf 8486367065097252634678) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101173905) (lf 137999715532836) (lf 15101173905) (lf 15101173905)) (lf 3244303)) (node (node (lf 1400971) (lf 1080947480969691160) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 954868679756546112) (lf 1433647) (lf 1433647)) (node (lf 123709622493337) (lf 5460866824533992112136) (lf 123709622493337) (lf 123709622493337)) (lf 3490125)) (node (node (lf 46732801155093) (lf 1116978477548781596) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581209) (lf 8855473095452583051340) (lf 1581209) (lf 1581209)) (node (lf 131407143526567) (lf 882780298319101960) (lf 131407143526567) (lf 131407143526567)) (lf 1008889888743620632)) (node (node (lf 120407060603027) (lf 864790088797077556) (lf 120407060603027) (lf 120407060603027)) (node (lf 954875284410613892) (lf 1130507969470382092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023635) (lf 81368558338068) (lf 2023635) (lf 2023635)) (lf 112159514787898))) (node (node (node (lf 1335443) (lf 774702703623634968) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 8855473083357955145782) (lf 1368103) (lf 1368103)) (node (lf 1728659) (lf 1130522264866586662) (lf 1728659) (lf 1728659)) (lf 3244315)) (node (node (lf 7526974222789667537028) (lf 8412526031313100505116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 981890280339488832) (lf 16040583343) (lf 16040583343)) (node (lf 14832853197) (lf 7231790284410349322248) (lf 14832853197) (lf 14832853197)) (lf 3440993)) (node (node (lf 117110136283269) (lf 864785690750566444) (lf 117110136283269) (lf 117110136283269)) (node (lf 434205) (lf 8855473108646722584676) (lf 434205) (lf 434205)) (node (lf 8121000009) (lf 999873890375745544) (lf 8121000009) (lf 8121000009)) (lf 1026906486276390940)) (node (node (lf 86321998758028) (lf 8486367063997741006900) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528713) (lf 1130507970007253012) (lf 4899528713) (lf 4899528713)) (node (lf 8121147447) (lf 882787994900365334) (lf 8121147447) (lf 8121147447)) (lf 105562176553024))) (node (node (node (lf 10000343173) (lf 83567716024344) (lf 10000343173) (lf 10000343173)) (node (lf 11141415048) (lf 119852807815226) (lf 11141415048) (lf 11141415048)) (node (lf 9002984002601856041108) (lf 134703328297008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244331)) (node (node (lf 1433739) (lf 1080949679992553500) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1080969472141819968) (lf 12282388643) (lf 12282388643)) (node (lf 14967070879) (lf 6125012661583527231496) (lf 14967070879) (lf 14967070879)) (lf 3375481)) (node (node (lf 12282159251) (lf 918828887084433452) (lf 12282159251) (lf 12282159251)) (node (lf 105565935485086) (lf 1103472077786349576) (lf 105565935485086) (lf 105565935485086)) (node (lf 69826572574827) (lf 7969660049559096819724) (lf 69826572574827) (lf 69826572574827)) (lf 1035922481624170540)) (node (node (lf 10671579287) (lf 8412634130898297126964) (lf 10671579287) (lf 10671579287)) (node (lf 119860459298954) (lf 1130514567211335702) (lf 119860459298954) (lf 119860459298954)) (node (lf 2007261) (lf 882790194058133530) (lf 2007261) (lf 2007261)) (lf 123154362794056))) (node (node (node (lf 1368199) (lf 1080947480969412632) (lf 1368199) (lf 1368199)) (node (lf 95668988559498) (lf 1117015860944044090) (lf 95668988559498) (lf 95668988559498)) (node (lf 66526963769429) (lf 138001863196740) (lf 66526963769429) (lf 66526963769429)) (lf 3547567)) (node (node (lf 1543675923) (lf 1080949679992668188) (lf 1543675923) (lf 1543675923)) (node (lf 12819292311) (lf 1026943867054456904) (lf 12819292311) (lf 12819292311)) (node (lf 15504007331) (lf 738665110377365512) (lf 15504007331) (lf 15504007331)) (lf 116557292929035)) (node (node (lf 10268893321) (lf 8486529189186280128556) (lf 10268893321) (lf 10268893321)) (node (lf 15235326147) (lf 1130522262853320712) (lf 15235326147) (lf 15235326147)) (node (lf 16040902830) (lf 747674508655378444) (lf 16040902830) (lf 16040902830)) (lf 98965375500340)) (node (node (lf 87046201075363972919820304) (lf 9150620987438333214772) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 130305886871693) (lf 137999715434528) (lf 130305886871693) (lf 130305886871693)) (node (lf 3350935) (lf 8781505956480817807402) (lf 3350935) (lf 3350935)) (lf 1035944469373550603)))) (node (node (node (node (lf 1106053) (lf 126452293746699) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 954863182198407222) (lf 99517413499043) (lf 99517413499043)) (node (lf 15034056848) (lf 137999715713060) (lf 15034056848) (lf 15034056848)) (lf 3178773)) (node (node (lf 42333143965709) (lf 774704901707366428) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449485359) (lf 1035933474257174592) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 6051162634893771505672) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473749)) (node (node (lf 86321931657363) (lf 7084360466799689891884) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228341803) (lf 1026937271729553492) (lf 4228341803) (lf 4228341803)) (node (lf 130857387704486) (lf 7231979435594699227144) (lf 130857387704486) (lf 130857387704486)) (lf 1080947482513244184)) (node (node (lf 981870491076804746) (lf 1008905279020417076) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1026937276964839556) (lf 1130522263121756172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056371) (lf 6272631656766815633428) (lf 2056371) (lf 2056371)) (lf 123154631229498))) (node (node (node (lf 1089541) (lf 810731499703140376) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 918839882200645690) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933972254741) (lf 134701583302698) (lf 48933972254741) (lf 48933972254741)) (lf 3211553)) (node (node (lf 385041) (lf 810733703289798684) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 9150593972437638709312) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 8191020976244990836744) (lf 15101304989) (lf 15101304989)) (lf 3391845)) (node (node (lf 7822230218758660702340) (lf 1035922479140782124) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35738356244527) (lf 1080990361923174502) (lf 35738356244527) (lf 35738356244527)) (node (lf 1630363545429098538) (lf 8191327221019652587528) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1080949681804935196)) (node (node (lf 120956816359564) (lf 864790092957876276) (lf 120956816359564) (lf 120956816359564)) (node (lf 5973286921) (lf 1130514567077117972) (lf 5973286921) (lf 5973286921)) (node (lf 2040055) (lf 747680006213517334) (lf 2040055) (lf 2040055)) (lf 1035933476740448320))) (node (node (node (lf 11074117765) (lf 83571339903000) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 7114129466) (lf 58827831877675) (lf 58827831877675)) (node (lf 16577716441) (lf 138002265882672) (lf 16577716441) (lf 16577716441)) (lf 3244337)) (node (node (lf 783713206245867654) (lf 7527136358968959959068) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1387137825643986964) (lf 981901273039798344) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1585320401457315872) (lf 693629114103578632) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506553)) (node (node (lf 18143619768341) (lf 1035922479140896812) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592305) (lf 1130496974085505032) (lf 4362592305) (lf 4362592305)) (node (lf 69826572574799) (lf 6272586616372495335436) (lf 69826572574799) (lf 69826572574799)) (lf 94567329153068)) (node (node (lf 14966579351) (lf 9150539922645040398388) (lf 14966579351) (lf 14966579351)) (node (lf 42336231399437) (lf 1130493676758532122) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640414) (lf 972881979022753824) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 125353654517832))) (node (node (node (lf 79791760533807327459983364) (lf 8265096191712208519192) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 1117018059967332410) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426865689) (lf 1130534361507938372) (lf 66526426865689) (lf 66526426865689)) (lf 3260743)) (node (node (lf 10403094675) (lf 9150539909450900865052) (lf 10403094675) (lf 10403094675)) (node (lf 12953510069) (lf 1117015860944044104) (lf 12953510069) (lf 12953510069)) (node (lf 1603336999258325028) (lf 7010510420318724866056) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 774702707851493400)) (node (node (lf 14563877013) (lf 1035922480751755308) (lf 14563877013) (lf 14563877013)) (node (lf 46734412161093) (lf 1103463281961631756) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175186156) (lf 7969903243938975268876) (lf 16175186156) (lf 16175186156)) (lf 1116991672963498036)) (node (node (lf 2885984291) (lf 1116991672091082804) (lf 2885984291) (lf 2885984291)) (node (lf 14832738445) (lf 138001460477984) (lf 14832738445) (lf 14832738445)) (node (lf 3178761) (lf 7969903260431649685546) (lf 3178761) (lf 3178761)) (lf 1117012563684425818))))) (node (node (node (node (node (lf 155653) (lf 1035953267681312868) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 100062672142390) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 138003205521440) (lf 5302214727) (lf 5302214727)) (node (lf 3326217) (lf 972881979022819390) (lf 3326217) (lf 3326217))) (node (node (lf 1138699) (lf 981868290106933272) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 126452293746746) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101272277) (lf 134706147213382) (lf 15101272277) (lf 15101272277)) (lf 3260747)) (node (node (lf 14161207443) (lf 9150593952646429409308) (lf 14161207443) (lf 14161207443)) (node (lf 1499289) (lf 1080990361923141704) (lf 1499289) (lf 1499289)) (node (lf 9003074083391570215076) (lf 765686706665242632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864774700399067160)) (node (node (lf 50031738724379) (lf 819754092120686644) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1103472078054785036) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023669) (lf 693635711173345300) (lf 2023669) (lf 2023669)) (lf 1116992772475125814))) (node (node (node (lf 1138823) (lf 6641530511643681980440) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 1116992771199664182) (lf 12148056197) (lf 12148056197)) (node (lf 6107603027) (lf 137999849750566) (lf 6107603027) (lf 6107603027)) (lf 3227927)) (node (node (lf 81000834017453136398098442) (lf 8855211860285916020764) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 8412634137495366893632) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 7231754255613330292744) (lf 122610245001371) (lf 122610245001371)) (lf 3473755)) (node (node (lf 99516339658901) (lf 810742498040643628) (lf 99516339658901) (lf 99516339658901)) (node (lf 483381) (lf 8855473103149164445786) (lf 483381) (lf 483381)) (node (lf 8121016421) (lf 8781505937789120135176) (lf 8121016421) (lf 8121016421)) (lf 810733704162213916)) (node (node (lf 2214830107) (lf 1116991671687921716) (lf 2214830107) (lf 2214830107)) (node (lf 12027736546106405347334) (lf 137998641659924) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040053) (lf 7969876226739257507860) (lf 2040053) (lf 2040053)) (lf 7114014731))) (node (node (node (lf 1409392645) (lf 8412526029114077249560) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1035933474257109050) (lf 15503581351) (lf 15503581351)) (node (lf 117112149942421) (lf 138000118366250) (lf 117112149942421) (lf 117112149942421)) (lf 3211559)) (node (node (lf 647215) (lf 864776894657544220) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 8855473088855513284672) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 69825498701915) (lf 7010438362724686807048) (lf 69825498701915) (lf 69825498701915)) (lf 3506539)) (node (node (lf 30238650343447) (lf 864785691287486508) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 1103463281693196296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16175177901) (lf 6124985642184786214924) (lf 16175177901) (lf 16175177901)) (lf 864785695783780396)) (node (node (lf 6375612447) (lf 1026919677798449204) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 1130493676490096662) (lf 58829979607107) (lf 58829979607107)) (node (lf 206716307161176) (lf 999881586957139990) (lf 206716307161176) (lf 206716307161176)) (lf 105561572507659))) (node (node (node (lf 1105927) (lf 8412580072309605793816) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 112158642372666) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122060287918230) (lf 1130511271360757822) (lf 122060287918230) (lf 122060287918230)) (lf 3522869)) (node (node (lf 2214731785) (lf 864776897476165660) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1117009263874179144) (lf 1499191) (lf 1499191)) (node (lf 123709958095064) (lf 74771488571400) (lf 123709958095064) (lf 123709958095064)) (lf 3359103)) (node (node (lf 18143619751945) (lf 8855355984270085161004) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581246) (lf 1103489669972656136) (lf 1581246) (lf 1581246)) (node (lf 110620845065368920025317422) (lf 765688905285763084) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98965375221812)) (node (node (lf 35736342732817) (lf 8486529193584326639668) (lf 35736342732817) (lf 35736342732817)) (node (lf 182524098150412) (lf 1130511268944838682) (lf 182524098150412) (lf 182524098150412)) (node (lf 3195139) (lf 855774093315014692) (lf 3195139) (lf 3195139)) (lf 1026932874287022156)))) (node (node (node (node (lf 155659) (lf 126450951569419) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 864791188845625398) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1103475378200330276) (lf 7449731143) (lf 7449731143)) (node (lf 3260685) (lf 7969903274725300846660) (lf 3260685) (lf 3260685))) (node (node (lf 614411) (lf 9150611964845915668504) (lf 614411) (lf 614411)) (node (lf 129753983303820) (lf 1117024657037197370) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101272217) (lf 1130534361910591562) (lf 15101272217) (lf 15101272217)) (lf 3391821)) (node (node (lf 1220629) (lf 1035913683316555804) (lf 1220629) (lf 1220629)) (node (lf 16711688373) (lf 9150539935839179931724) (lf 16711688373) (lf 16711688373)) (node (lf 7449927719) (lf 7453250292487068925960) (lf 7449927719) (lf 7449927719)) (lf 954846692946640920)) (node (node (lf 85232590831888008332066826) (lf 8412535051706494795828) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 1130496974353940492) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007219) (lf 765693303332274196) (lf 2007219) (lf 2007219)) (lf 105562444922938))) (node (node (node (lf 1204363) (lf 8412417942723020161048) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 981884782781349942) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295916691) (lf 134701315047462) (lf 14295916691) (lf 14295916691)) (lf 3522841)) (node (node (lf 112711552835717) (lf 7084360458003596869660) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 8190984947447971807240) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342687)) (node (node (lf 99516339626117) (lf 7084369473998944649260) (lf 99516339626117) (lf 99516339626117)) (node (lf 532525) (lf 9150612004428334268512) (lf 532525) (lf 532525)) (node (lf 8121016393) (lf 8191237149027105013768) (lf 8121016393) (lf 8121016393)) (lf 85771235688476)) (node (node (lf 86322065875085) (lf 8043645206227906461748) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1130496974890811412) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 693636808134836246) (lf 2023543) (lf 2023543)) (lf 136348770959418))) (node (node (node (lf 4630683653) (lf 810731504266543128) (lf 4630683653) (lf 4630683653)) (node (lf 11208532105) (lf 105561572507706) (lf 11208532105) (lf 11208532105)) (node (lf 121510330671253) (lf 1130534359763107882) (lf 121510330671253) (lf 121510330671253)) (lf 3326247)) (node (node (lf 1302673) (lf 1008892084880883740) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 1116998268758081600) (lf 12282405043) (lf 12282405043)) (node (lf 12913288357382577569822) (lf 7969669054559328321544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 8855301941074556616748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 1130488177992351752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1080994217999302828) (lf 7231790286609372577804) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008900883859898412)) (node (node (lf 4228112407) (lf 1116991671688036404) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 1130507970141470742) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056429) (lf 909811792090497050) (lf 2056429) (lf 2056429)) (lf 116557561364552))) (node (node (node (lf 581639) (lf 1008889885857742872) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 119853881704506) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 135254830104726) (lf 1130525565012131902) (lf 135254830104726) (lf 135254830104726)) (lf 3277119)) (node (node (lf 1187981) (lf 981870486714122268) (lf 1187981) (lf 1187981)) (node (lf 11437512780695877238806) (lf 1035947767908483144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 6272631650169745866760) (lf 15369789635) (lf 15369789635)) (lf 3506559)) (node (node (lf 84122774184073) (lf 981879283881033772) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 1103492968507588616) (lf 5033746499) (lf 5033746499)) (node (lf 131957436235950) (lf 972854491231813644) (lf 131957436235950) (lf 131957436235950)) (lf 1008905281906409524)) (node (node (lf 53330676293657) (lf 1026919679543509044) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758980237) (lf 1130522264061280282) (lf 13758980237) (lf 13758980237)) (node (lf 3285391) (lf 882796791127900198) (lf 3285391) (lf 3285391)) (lf 1008922873824018516)))) (node (node (node (node (lf 548883) (lf 1117019160485757030) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 864791191127326774) (lf 11611185315) (lf 11611185315)) (node (lf 16174915729) (lf 1103486373316771876) (lf 16174915729) (lf 16174915729)) (lf 3260687)) (node (node (lf 1663115) (lf 1116976278525526040) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 981890277923422272) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867454554264) (lf 5534653800828964536328) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3375445)) (node (node (lf 46732801187861) (lf 9150666010240467468316) (lf 46732801187861) (lf 46732801187861)) (node (lf 2040001) (lf 9150593983432754987092) (lf 2040001) (lf 2040001)) (node (lf 135805726941351) (lf 74771488702472) (lf 135805726941351) (lf 135805726941351)) (lf 1026904286984699928)) (node (node (lf 711654513434574986) (lf 98960878813236) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026932878448541828) (lf 134699570216972) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023603) (lf 909808493555613716) (lf 2023603) (lf 2023603)) (lf 116557561364538))) (node (node (node (lf 1597587) (lf 7822194189957278826520) (lf 1597587) (lf 1597587)) (node (lf 30239724199971) (lf 100064014712886) (lf 30239724199971) (lf 30239724199971)) (node (lf 14698569875) (lf 1130525563401519142) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 7527046280383705464964) (lf 8486313007608072929308) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664260774) (lf 8412724209487914467392) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853149) (lf 666607516339306504) (lf 14832853149) (lf 14832853149)) (lf 3490145)) (node (node (lf 6641530511650192507012) (lf 94562832302124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 368669) (lf 9150621013826612281444) (lf 368669) (lf 368669)) (node (lf 8121098313) (lf 1071931485487415304) (lf 8121098313) (lf 8121098313)) (lf 1035913685262712860)) (node (node (lf 120956816408724) (lf 864790091615698996) (lf 120956816408724) (lf 120956816408724)) (node (lf 5973286981) (lf 1103489670777962516) (lf 5973286981) (lf 5973286981)) (node (lf 8523800679) (lf 82468069965846) (lf 8523800679) (lf 8523800679)) (lf 105562444988480))) (node (node (node (lf 11074084997) (lf 1026904284635545624) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 123151745351738) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 138001863180336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309867)) (node (node (lf 1302663) (lf 1116978477548388380) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1116998269160849472) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373598) (lf 6272586614173472079880) (lf 123160269373598) (lf 123160269373598)) (lf 3408249)) (node (node (lf 12282224791) (lf 954857684640268332) (lf 12282224791) (lf 12282224791)) (node (lf 864796144030826654) (lf 1130493675550572552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 62129856929871) (lf 8191020978444014092300) (lf 62129856929871) (lf 62129856929871)) (lf 94567328989228)) (node (node (lf 12819095707) (lf 9150503893848021368884) (lf 12819095707) (lf 12819095707)) (node (lf 981896882577490058) (lf 1130525562327777302) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941725) (lf 7969876230037792391194) (lf 1941725) (lf 1941725)) (lf 123154631229512))) (node (node (node (lf 1122313) (lf 1116976278525247512) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 1035953265466703930) (lf 1417261) (lf 1417261)) (node (lf 53332287332377) (lf 1103500669115629636) (lf 53332287332377) (lf 53332287332377)) (lf 3162439)) (node (node (lf 1812111379) (lf 1116978477548503068) (lf 1812111379) (lf 1812111379)) (node (lf 12282290327) (lf 1035951066443415624) (lf 12282290327) (lf 12282290327)) (node (lf 1035953273856082082) (lf 7453223270889304653832) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136348770959367)) (node (node (lf 14563877015) (lf 9150611975841031946284) (lf 14563877015) (lf 14563877015)) (node (lf 15235375299) (lf 1103503963624030216) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 855760899175481356) (lf 1974385) (lf 1974385)) (lf 1080962875944468532)) (node (node (lf 87046201075363972919787536) (lf 1035926878798266420) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14832738501) (lf 137999849668640) (lf 14832738501) (lf 14832738501)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795)) (lf 1117009264881107028)))) (node (node (node (node (lf 1138821) (lf 126453166358630) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 981884780365283382) (lf 125905692565667) (lf 125905692565667)) (node (lf 16107798672) (lf 1130514568150859812) (lf 16107798672) (lf 16107798672)) (lf 3195157)) (node (node (lf 42333143932933) (lf 7084324429206577840156) (lf 42333143932933) (lf 42333143932933)) (node (lf 3154468903) (lf 1080969471201968192) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 6124949611188743929864) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490133)) (node (node (lf 117108257235091) (lf 810742495758942252) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341787) (lf 8855473099850629562452) (lf 4228341787) (lf 4228341787)) (node (lf 135255434215590) (lf 855758700689211400) (lf 135255434215590) (lf 135255434215590)) (lf 1116976279532273688)) (node (node (lf 981871590588432522) (lf 1026919677798334516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630151028807) (lf 1130525561656688652) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 738671705970737172) (lf 1859795) (lf 1859795)) (lf 125353654517818))) (node (node (node (lf 872488965) (lf 7084360455804573614104) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 954868679756480570) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531272257522516036) (lf 138000118186026) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244321)) (node (node (lf 647185) (lf 819740897981153308) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 8855464081656258527296) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832804045) (lf 5682272789415183171592) (lf 14832804045) (lf 14832804045)) (lf 3506533)) (node (node (lf 7822230220957683957892) (lf 94565114003500) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956091) (lf 9150666050922397696102) (lf 69823350956091) (lf 69823350956091)) (node (lf 1630363545428901930) (lf 5534689831825006821388) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1116978478555529244)) (node (node (lf 1302559) (lf 918833285130944564) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 1130522263658627092) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 8191210135125922136086) (lf 2023655) (lf 2023655)) (lf 105560230330379))) (node (node (node (lf 13221601413) (lf 864774696171208728) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488291) (lf 131948912115770) (lf 32438747488291) (lf 32438747488291)) (node (lf 14967054487) (lf 138003205521456) (lf 14967054487) (lf 14967054487)) (lf 3260721)) (node (node (lf 1187857) (lf 7822284264148849655836) (lf 1187857) (lf 1187857)) (node (lf 12148170901) (lf 1008922871206674504) (lf 12148170901) (lf 12148170901)) (node (lf 193520556769312) (lf 747672307484590088) (lf 193520556769312) (lf 193520556769312)) (lf 3539321)) (node (node (lf 13745439023113) (lf 1080958476085690412) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592289) (lf 134699301601288) (lf 4362592289) (lf 4362592289)) (node (lf 69826438324327) (lf 7010456379322219577356) (lf 69826438324327) (lf 69826438324327)) (lf 98959939239947)) (node (node (lf 14966841503) (lf 954862085505450036) (lf 14966841503) (lf 14966841503)) (node (lf 182524098199620) (lf 1130494776270176282) (lf 182524098199620) (lf 182524098199620)) (node (lf 1720444884563640382) (lf 107756837699616) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 126450682888203))) (node (node (node (lf 9740205138888510980100) (lf 8412670144302153367576) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3020251173) (lf 125352782102586) (lf 3020251173) (lf 3020251173)) (node (lf 66526963769417) (lf 138002265882694) (lf 66526963769417) (lf 66526963769417)) (lf 3293511)) (node (node (lf 12013707411) (lf 954848891365916700) (lf 12013707411) (lf 12013707411)) (node (lf 1499317) (lf 1035953265466703944) (lf 1499317) (lf 1499317)) (node (lf 125909316706469) (lf 7231871349203642138632) (lf 125909316706469) (lf 125909316706469)) (lf 774702708119928856)) (node (node (lf 14563877001) (lf 1080958476085968940) (lf 14563877001) (lf 14563877001)) (node (lf 55530505183301) (lf 1130484879725854732) (lf 55530505183301) (lf 55530505183301)) (node (lf 974931) (lf 5682272796012252938260) (lf 974931) (lf 974931)) (lf 100064886734902)) (node (node (lf 2886000675) (lf 864791188308705334) (lf 2886000675) (lf 2886000675)) (node (lf 15906480269) (lf 134703328296992) (lf 15906480269) (lf 15906480269)) (node (lf 3211529) (lf 972885277557686320) (lf 3211529) (lf 3211529)) (lf 1026943869403299936))))) (node (node (node (node (node (lf 286725) (lf 1035953265466703883) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1080963973643714614) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 138003608223776) (lf 6375989323) (lf 6375989323)) (node (lf 3178765) (lf 7969903271426765963326) (lf 3178765) (lf 3178765))) (node (node (lf 106507) (lf 8412724187497681911832) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 131948912394298) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711885013) (lf 138004682096710) (lf 16711885013) (lf 16711885013)) (lf 3293515)) (node (node (lf 12013756563) (lf 8486529180390187106332) (lf 12013756563) (lf 12013756563)) (node (lf 2039991) (lf 1117019159478976584) (lf 2039991) (lf 2039991)) (node (lf 1099008066820014244) (lf 7010528434717234380808) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 83571943997464)) (node (node (lf 50031738740763) (lf 7084369478396991160372) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 1130493675819008012) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056437) (lf 7453178241490100633620) (lf 2056437) (lf 2056437)) (lf 100064887291958))) (node (node (node (lf 1204359) (lf 6715317487938654404632) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 100064014434358) (lf 15369412773) (lf 15369412773)) (node (lf 1745107) (lf 1130507971215212582) (lf 1745107) (lf 1745107)) (lf 3277079)) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 918839885556187200) (lf 7449600047) (lf 7449600047)) (node (lf 9224371956933029675210) (lf 630578719320277000) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490139)) (node (node (lf 117108525703317) (lf 8855247897879028072492) (lf 117108525703317) (lf 117108525703317)) (node (lf 483373) (lf 1035947769519194202) (lf 483373) (lf 483373)) (node (lf 6913040457) (lf 882780298453483528) (lf 6913040457) (lf 6913040457)) (lf 85771235573788)) (node (node (lf 15944730714125) (lf 98964502691892) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 1103472078591655956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007269) (lf 909808493555925012) (lf 2007269) (lf 2007269)) (lf 9329000506))) (node (node (node (lf 2483134469) (lf 8486313005409049673752) (lf 2483134469) (lf 2483134469)) (node (lf 15503646887) (lf 105560230330426) (lf 15503646887) (lf 15503646887)) (node (lf 121510599237829) (lf 1130514568553513002) (lf 121510599237829) (lf 121510599237829)) (lf 3227943)) (node (node (lf 81605370723245044590002182) (lf 85766739279900) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333661712) (lf 9150620994035402981440) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 69825364451407) (lf 7231799291609604079624) (lf 69825364451407) (lf 69825364451407)) (lf 3285391)) (node (node (lf 84022336846697872777953286) (lf 7527136367765052981292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251527134608856825886) (lf 1130484879457419272) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676941) (lf 6272559594774731063308) (lf 15906676941) (lf 15906676941)) (lf 94567328710700)) (node (node (lf 2080595991) (lf 1035926877187407924) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1130494776001740822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130777) (lf 765696601867157530) (lf 16712130777) (lf 16712130777)) (lf 105562445430848))) (node (node (node (lf 73735) (lf 9150449835259330035736) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1008922871206674490) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1108007568621060246) (lf 138001460543550) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3359031)) (node (node (lf 3288473609) (lf 8855301932278463594524) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 116556688949320) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181475939) (lf 909801896485847048) (lf 7181475939) (lf 7181475939)) (lf 3383707)) (node (node (lf 48929945329673) (lf 9150503889449974857772) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 1130511267736879112) (lf 1597507) (lf 1597507)) (node (lf 110621361578709332299202606) (lf 855760899175350284) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 918833289358835764)) (node (node (lf 53330676293661) (lf 1026919678201331764) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758980293) (lf 134700509741082) (lf 13758980293) (lf 13758980293)) (node (lf 3219847) (lf 999889283538534436) (lf 3219847) (lf 3219847)) (lf 1026932874555457612)))) (node (node (node (node (lf 286731) (lf 126453166194790) (lf 286731) (lf 286731)) (node (lf 55528894341157) (lf 8043645207327418089526) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449862223) (lf 1130496975964553252) (lf 7449862223) (lf 7449862223)) (node (lf 3162383) (lf 999917870841004102) (lf 3162383) (lf 3162383))) (node (node (lf 1155211) (lf 1026904286380720152) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 131949851967546) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711884953) (lf 1130534362850115672) (lf 16711884953) (lf 16711884953)) (lf 3440973)) (node (node (lf 29139004497941) (lf 8855473069064303984668) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482905) (lf 8855464088253328293964) (lf 1482905) (lf 1482905)) (node (lf 6912794663) (lf 8191120055436793167880) (lf 6912794663) (lf 6912794663)) (lf 954846693215076376)) (node (node (lf 85232590957989897477251082) (lf 8486322028001467220020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182341) (lf 134699570036748) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056439) (lf 855765297221861396) (lf 2056439) (lf 2056439)) (lf 9060286522))) (node (node (node (lf 1335435) (lf 9150287705672744402968) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 8855464076158700388406) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794259) (lf 137999849930790) (lf 1794259) (lf 1794259)) (lf 3162395)) (node (node (lf 112711552966797) (lf 810733699665920028) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 8412697187890150195264) (lf 12819226791) (lf 12819226791)) (node (lf 15101305051) (lf 5682263782215928414216) (lf 15101305051) (lf 15101305051)) (lf 3375457)) (node (node (lf 117108525670533) (lf 819749695013699628) (lf 117108525670533) (lf 117108525670533)) (node (lf 532509) (lf 9150666047623862812768) (lf 532509) (lf 532509)) (node (lf 8121098341) (lf 909801896486158344) (lf 8121098341) (lf 8121098341)) (lf 954848892238331932)) (node (node (lf 121506572230797) (lf 8265006135112823734324) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973286983) (lf 134700106907668) (lf 5973286983) (lf 5973286983)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079)) (lf 9060728890))) (node (node (node (lf 4630814725) (lf 7822239225953552613400) (lf 4630814725) (lf 4630814725)) (node (lf 1368201) (lf 112155286896698) (lf 1368201) (lf 1368201)) (node (lf 9003002018649834406084) (lf 134702925594672) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162411)) (node (node (lf 1433745) (lf 1026906483658801180) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 105561572851776) (lf 12148170915) (lf 12148170915)) (node (lf 15101321435) (lf 8191029983444245594120) (lf 15101321435) (lf 15101321435)) (lf 3391859)) (node (node (lf 10671562903) (lf 9150449846254446313516) (lf 10671562903) (lf 10671562903)) (node (lf 105565935550638) (lf 134699301470216) (lf 105565935550638) (lf 105565935550638)) (node (lf 1957999) (lf 666609715362562060) (lf 1957999) (lf 1957999)) (lf 1026915282369413164)) (node (node (lf 6375596055) (lf 98964502806580) (lf 6375596055) (lf 6375596055)) (node (lf 981896882577490058) (lf 134700241305622) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056413) (lf 972862187813208090) (lf 2056413) (lf 2056413)) (lf 119852807815179))) (node (node (node (lf 1122439) (lf 1026904284635660312) (lf 1122439) (lf 1122439)) (node (lf 95669055742090) (lf 1117012562409111610) (lf 95669055742090) (lf 95669055742090)) (node (lf 1777753) (lf 1130534361105285182) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 1187977) (lf 1026906483658915868) (lf 1187977) (lf 1187977)) (node (lf 12282388631) (lf 119853881704520) (lf 12282388631) (lf 12282388631)) (node (lf 15369789603) (lf 738665108900970504) (lf 15369789603) (lf 15369789603)) (lf 83571943604235)) (node (node (lf 10268893333) (lf 8486511174787770613804) (lf 10268893333) (lf 10268893333)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 7010501415318493364236) (lf 131957436235950) (lf 131957436235950)) (lf 1026919680415924276)) (node (node (lf 87045020344130017658339344) (lf 1035926877456089140) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886871749) (lf 1130525562596212762) (lf 130305886871749) (lf 130305886871749)) (node (lf 3293443) (lf 7969876236634862157862) (lf 3293443) (lf 3293443)) (lf 1026937272333533268)))) (node (node (node (node (lf 548899) (lf 1117019159478976523) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 9150449851752004452406) (lf 12148056227) (lf 12148056227)) (node (lf 16175079569) (lf 1130507971080994852) (lf 16175079569) (lf 16175079569)) (lf 3293455)) (node (node (lf 1155085) (lf 9150666008041444212760) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 1008911876090298432) (lf 3288719399) (lf 3288719399)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (lf 3391829)) (node (node (lf 83417800140907063963435012) (lf 6715425585324827770924) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 2039961) (lf 8855464092651374805076) (lf 2039961) (lf 2039961)) (node (lf 135255904018658) (lf 909801896485978120) (lf 135255904018658) (lf 135255904018658)) (lf 1035911486239457304)) (node (node (lf 8043492070650799079562) (lf 954862082686664756) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1026937276495052932) (lf 137998105100300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056419) (lf 972858889278324756) (lf 2056419) (lf 2056419)) (lf 119855827861562))) (node (node (node (lf 1597603) (lf 9150359763266782461976) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1116992771602710582) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1744981) (lf 1103512761730449446) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 139275) (lf 810733701947621404) (lf 139275) (lf 139275)) (node (lf 35737416622125) (lf 8486511185782886891584) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101305045) (lf 7453151213295266594824) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 981879282807029804) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 9150666049822886068324) (lf 1564735) (lf 1564735)) (node (lf 61030076604459) (lf 7969903241739952013320) (lf 61030076604459) (lf 61030076604459)) (lf 1035913683047514123)) (node (node (lf 120956816408716) (lf 8855301945472603127860) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166948361) (lf 134700107087892) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800631) (lf 972859988789952534) (lf 8523800631) (lf 8523800631)) (lf 981890277923356679))) (node (node (node (lf 13221568645) (lf 83569997725720) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 125351037042746) (lf 32438747504683) (lf 32438747504683)) (node (lf 9003002018649834291348) (lf 16442245168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178801)) (node (node (lf 1433735) (lf 85770363158556) (lf 1433735) (lf 1433735)) (node (lf 819754100241744018) (lf 981896874993221704) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1843297) (lf 693629112627183624) (lf 1843297) (lf 1843297)) (lf 3424633)) (node (node (lf 6715326495144419672198) (lf 981879282807144492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015575691422) (lf 1103473177297993736) (lf 105015575691422) (lf 105015575691422)) (node (lf 62129856929839) (lf 8781316788803793485836) (lf 62129856929839) (lf 62129856929839)) (lf 1080958477897957420)) (node (node (lf 14966579355) (lf 8265096207105371308084) (lf 14966579355) (lf 14966579355)) (node (lf 119860392116362) (lf 1130534358420930582) (lf 119860392116362) (lf 119860392116362)) (node (lf 137455329968348) (lf 91264163037216) (lf 137455329968348) (lf 137455329968348)) (lf 125353386082376))) (node (node (node (lf 40133852209157) (lf 83571340017688) (lf 40133852209157) (lf 40133852209157)) (node (lf 26941055131685) (lf 125351439925306) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426865737) (lf 1130522266879852612) (lf 66526426865737) (lf 66526426865737)) (lf 3211591)) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 123152416637000) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 6272640657369000624136) (lf 1876069) (lf 1876069)) (lf 702645113813434392)) (node (node (lf 10268876937) (lf 1035922479409578028) (lf 10268876937) (lf 10268876937)) (node (lf 1017928978064244931) (lf 1130525561388253192) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7584210993) (lf 882782497476739084) (lf 7584210993) (lf 7584210993)) (lf 1116991672695062580)) (node (node (lf 1335331) (lf 1116991671688314932) (lf 1335331) (lf 1335331)) (node (lf 15906480325) (lf 138000118136864) (lf 15906480325) (lf 15906480325)) (node (lf 3547567) (lf 7969876238833885413418) (lf 3547567) (lf 3547567)) (lf 1117009265149542484)))) (node (node (node (node (lf 1204357) (lf 136348770959466) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1008906378532159542) (lf 12148121765) (lf 12148121765)) (node (lf 131956429389968) (lf 1130525563267301412) (lf 131956429389968) (lf 131956429389968)) (lf 3227925)) (node (node (lf 80999653353768227677749252) (lf 774704902646890524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 1116998268757803072) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224209946) (lf 6272523563778688778248) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359067)) (node (node (lf 99516339626131) (lf 7527082324569524437036) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959775259) (lf 9150666041026793046100) (lf 3959775259) (lf 3959775259)) (node (lf 135255904018598) (lf 7453340364479616499720) (lf 135255904018598) (lf 135255904018598)) (lf 83571944439832)) (node (node (lf 1286173) (lf 1035926877187293236) (lf 1286173) (lf 1286173)) (node (lf 12027628456416746422278) (lf 1130534357749841932) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859763) (lf 765693303735009300) (lf 1859763) (lf 1859763)) (lf 126450682773515))) (node (node (node (lf 1409359877) (lf 810731500642664472) (lf 1409359877) (lf 1409359877)) (node (lf 12282290339) (lf 981890277923356730) (lf 12282290339) (lf 12282290339)) (node (lf 1531272257522515988) (lf 1103486373719425066) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277089)) (node (node (lf 253963) (lf 7084369465202851627036) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 9150611986836148224064) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832803997) (lf 675614713043927048) (lf 14832803997) (lf 14832803997)) (lf 3359083)) (node (node (lf 7822230220957885309060) (lf 1080958476085575724) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823350956087) (lf 1080990362862747750) (lf 69823350956087) (lf 69823350956087)) (node (lf 1630361895557480490) (lf 5682263784414951669772) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 810742499986800684)) (node (node (lf 2214846491) (lf 954862082686779444) (lf 2214846491) (lf 2214846491)) (node (lf 58829979623499) (lf 1130534358286712852) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781943) (lf 882787995034877974) (lf 16577781943) (lf 16577781943)) (lf 105562445267008))) (node (node (node (lf 11074183301) (lf 7527136356769936703512) (lf 11074183301) (lf 11074183301)) (node (lf 58827831894059) (lf 136347495497786) (lf 58827831894059) (lf 58827831894059)) (node (lf 14967005335) (lf 138003608223792) (lf 14967005335) (lf 14967005335)) (lf 3309873)) (node (node (lf 1140957193) (lf 8043645193033766928412) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1026937269984591944) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321437) (lf 74770012176392) (lf 15101321437) (lf 15101321437)) (lf 3187075)) (node (node (lf 48929945346069) (lf 1116987273641525292) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 137997836484616) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076833871) (lf 693631313126834188) (lf 61030076833871) (lf 61030076833871)) (lf 98965375107124)) (node (node (lf 53328528793629) (lf 9150566944242804670516) (lf 53328528793629) (lf 53328528793629)) (node (lf 1495237412451287052) (lf 1130496975293464602) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1720444884563509310) (lf 972885277557686304) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 131950724382792))) (node (node (node (lf 9740205143287027277830) (lf 9150539907251877609496) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 126450951569466) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287234073) (lf 134704670638150) (lf 53332287234073) (lf 53332287234073)) (lf 3342663)) (node (node (lf 14161191059) (lf 8486484144393913319452) (lf 14161191059) (lf 14161191059)) (node (lf 1581239) (lf 1080989262411497544) (lf 1581239) (lf 1581239)) (node (lf 1099008066820260036) (lf 747672309632122888) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 810731504870522904)) (node (node (lf 972861642219094152) (lf 94566456573996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 55531042054213) (lf 1130485979237498892) (lf 55531042054213) (lf 55531042054213)) (node (lf 811091) (lf 693635708623208468) (lf 811091) (lf 811091)) (lf 864791193341919286)) (node (node (lf 11208532131) (lf 100060390441014) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 138001863180320) (lf 121509793800333) (lf 121509793800333)) (node (lf 3227913) (lf 118753161953328) (lf 3227913) (lf 3227913)) (lf 1035951068658057312))))) (node (node (node (node (node (lf 548869) (lf 1080989264223535204) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 1116992771199549494) (lf 12013887651) (lf 12013887651)) (node (lf 7449731147) (lf 138004682096672) (lf 7449731147) (lf 7449731147)) (node (lf 3195149) (lf 972885277557702724) (lf 3195149) (lf 3195149))) (node (node (lf 221195) (lf 9150593950447406153752) (lf 221195) (lf 221195)) (node (lf 95119165653132) (lf 136347495776314) (lf 95119165653132) (lf 95119165653132)) (node (lf 14564368537) (lf 1130522267282505802) (lf 14564368537) (lf 14564368537)) (lf 3342667)) (node (node (lf 14161240211) (lf 8855464061865049227292) (lf 14161240211) (lf 14161240211)) (node (lf 1581237) (lf 1117024657037197384) (lf 1581237) (lf 1581237)) (node (lf 1892455) (lf 7231889363602151653384) (lf 1892455) (lf 1892455)) (lf 83572212432920)) (node (node (lf 50031738707987) (lf 7527091336166825705524) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377247941) (lf 1130494775330652172) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007267) (lf 7969687075554907602964) (lf 2007267) (lf 2007267)) (lf 105557411708935))) (node (node (node (lf 1335431) (lf 702645108646051864) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 918834387998048310) (lf 15369281669) (lf 15369281669)) (node (lf 14698586323) (lf 1103489671985922086) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 112710479126669) (lf 6715425576528734748700) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 8265096213702441074752) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 7453115184498247565320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277151)) (node (node (lf 117108257235077) (lf 9150395803058917769260) (lf 117108257235077) (lf 117108257235077)) (node (lf 483357) (lf 1080983764853407834) (lf 483357) (lf 483357)) (node (lf 8121098343) (lf 7453367386077380771848) (lf 8121098343) (lf 8121098343)) (lf 864776894657298439)) (node (node (lf 18143888187405) (lf 864790089333997620) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964805) (lf 1130493676355878932) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007253) (lf 972858889278636052) (lf 2007253) (lf 2007253)) (lf 131950724382778))) (node (node (node (lf 4630618117) (lf 8855247886883911794712) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1080969471201902650) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 1130522265135022122) (lf 121510599237781) (lf 121510599237781)) (lf 3260711)) (node (node (lf 1187979) (lf 954848888547131420) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 1035933475868033088) (lf 3691421747) (lf 3691421747)) (node (lf 12913153249393756454942) (lf 675614715594063880) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309935)) (node (node (lf 10256524826167014998022) (lf 8412580083304722071596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251522628260181950494) (lf 1103464381204840456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676909) (lf 666609713886167052) (lf 15906676909) (lf 15906676909)) (lf 954857688331354156)) (node (node (lf 4228112411) (lf 98963160629300) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 1130496975025029142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905708437720) (lf 855768595756744730) (lf 136905708437720) (lf 136905708437720)) (lf 112159246352456))) (node (node (node (lf 188423) (lf 954846689523990552) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 1117009263874179130) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254427451542) (lf 1130514569895690302) (lf 135254427451542) (lf 135254427451542)) (lf 3522871)) (node (node (lf 3288604689) (lf 9150449837458353291292) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 1008926169741606984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7181492323) (lf 972852292208558088) (lf 7181492323) (lf 7181492323)) (lf 3408255)) (node (node (lf 48930482233353) (lf 9150539918246993887276) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 134699301781512) (lf 4765294659) (lf 4765294659)) (node (lf 132507192058031) (lf 76970511826956) (lf 132507192058031) (lf 132507192058031)) (lf 954862086377865268)) (node (node (lf 35736342700049) (lf 8855464075059188760628) (lf 35736342700049) (lf 35736342700049)) (node (lf 14832738507) (lf 137999044624410) (lf 14832738507) (lf 14832738507)) (node (lf 3227907) (lf 7969903257133114802212) (lf 3227907) (lf 3227907)) (lf 1035940071326973963)))) (node (node (node (node (lf 548875) (lf 1080990361923141643) (lf 548875) (lf 548875)) (node (lf 10773132750418740527108) (lf 8412580088802280210486) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 16175079629) (lf 134701180649508) (lf 16175079629) (lf 16175079629)) (lf 3211535)) (node (node (lf 1269899) (lf 8855473066865280729112) (lf 1269899) (lf 1269899)) (node (lf 129753983254668) (lf 136347898544186) (lf 129753983254668) (lf 129753983254668)) (node (lf 136904298930389) (lf 1130534363252768862) (lf 136904298930389) (lf 136904298930389)) (lf 3457357)) (node (node (lf 46731190542357) (lf 9150620974244193681436) (lf 46731190542357) (lf 46731190542357)) (node (lf 2039989) (lf 9150611993433217990732) (lf 2039989) (lf 2039989)) (node (lf 61029808136231) (lf 855758700152225800) (lf 61029808136231) (lf 61029808136231)) (lf 1008889888475185176)) (node (node (lf 85232590957989897410068490) (lf 819754096684089396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276964839618) (lf 137998104920076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023651) (lf 882786895388737556) (lf 2023651) (lf 2023651)) (lf 9328721978))) (node (node (node (lf 1597579) (lf 702645113209454616) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1026920779055136822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1130514568285077542) (lf 1728707) (lf 1728707)) (lf 3195163)) (node (node (lf 6346382602072256233604) (lf 8264952078723155656732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8855419045659984740416) (lf 16040452263) (lf 16040452263)) (node (lf 14832853205) (lf 6124985639985762959368) (lf 14832853205) (lf 14832853205)) (lf 3408225)) (node (node (lf 117110136348821) (lf 819749697295401004) (lf 117110136348821) (lf 117110136348821)) (node (lf 434221) (lf 1035953265735155812) (lf 434221) (lf 434221)) (node (lf 7584129097) (lf 972852292208869384) (lf 7584129097) (lf 7584129097)) (lf 1026906486007955484)) (node (node (lf 121506572181645) (lf 8412580087702768582708) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 137998641790996) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147495) (lf 8191048005539336503318) (lf 8121147495) (lf 8121147495)) (lf 9329164346))) (node (node (node (lf 9463472261) (lf 864774695634288664) (lf 9463472261) (lf 9463472261)) (node (lf 1351817) (lf 116553870278714) (lf 1351817) (lf 1351817)) (node (lf 9003002018649834406036) (lf 138001460478000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195179)) (node (node (lf 1302667) (lf 85769020981276) (lf 1302667) (lf 1302667)) (node (lf 12148170899) (lf 9150666030031676768320) (lf 12148170899) (lf 12148170899)) (node (lf 15101321375) (lf 693629111553441800) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 12282175639) (lf 864785694911365164) (lf 12282175639) (lf 12282175639)) (node (lf 105565935550622) (lf 137997836353544) (lf 105565935550622) (lf 105565935550622)) (node (lf 62129856929895) (lf 7453151215494289850380) (lf 62129856929895) (lf 62129856929895)) (lf 1035922479140667403)) (node (node (lf 6375858207) (lf 7822338320538517733428) (lf 6375858207) (lf 6375858207)) (node (lf 112163810721930) (lf 137998776188950) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007277) (lf 8191210137324945391642) (lf 2007277) (lf 2007277)) (lf 119856096297032))) (node (node (node (lf 1237127) (lf 1035911484024619032) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 119855223881786) (lf 94569476931722) (lf 94569476931722)) (node (lf 53332287332425) (lf 134703328313412) (lf 53332287332425) (lf 53332287332425)) (lf 3506497)) (node (node (lf 1204243) (lf 1035913683047874588) (lf 1204243) (lf 1204243)) (node (lf 12819292327) (lf 1080983764853276744) (lf 12819292327) (lf 12819292327)) (node (lf 15504007363) (lf 7010501413119470108680) (lf 15504007363) (lf 15504007363)) (lf 112159246352395)) (node (node (lf 119307280507029) (lf 9150593961442522431532) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161584323) (lf 1103500665089097736) (lf 14161584323) (lf 14161584323)) (node (lf 16108085422) (lf 7969732107153134878732) (lf 16108085422) (lf 16108085422)) (lf 1035926877187244043)) (node (node (lf 87046200935750735069642768) (lf 8855473082258443518004) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 3318163) (lf 972868784883286054) (lf 3318163) (lf 3318163)) (lf 1035944471588290644)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019160754192486) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 864791192469504054) (lf 15369281699) (lf 15369281699)) (node (lf 16107962572) (lf 134701180829732) (lf 16107962572) (lf 16107962572)) (lf 3326223)) (node (node (lf 24740957921293) (lf 6641602571436743295004) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 1026926274868215872) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 630578716770140168) (lf 52232909840411) (lf 52232909840411)) (lf 3424597)) (node (node (lf 83418980732527781374738436) (lf 810742494819418156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116998272919437464) (lf 9150611997831264501844) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1108016365720846502) (lf 972852292208689160) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035911484024225803)) (node (node (lf 981871590655615114) (lf 981883680853540916) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8412670172895966150788) (lf 1130514566540247052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056403) (lf 999880487445200916) (lf 2056403) (lf 2056403)) (lf 119856096297018))) (node (node (node (lf 7158066364012550996100) (lf 6715425574329711493144) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 105557948629050) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933972369429) (lf 1130534359494672422) (lf 48933972369429) (lf 48933972369429)) (lf 3178785)) (node (node (lf 253969) (lf 9150395794262824747036) (lf 253969) (lf 253969)) (node (lf 35737416605713) (lf 1008911876761583680) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101305037) (lf 7969660047360073564168) (lf 15101305037) (lf 15101305037)) (lf 3539297)) (node (node (lf 7822230220957885309074) (lf 1026915279751823404) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738356244535) (lf 1080989263351119972) (lf 35738356244535) (lf 35738356244535)) (node (lf 1630363545429098570) (lf 8191264170624869285896) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1035913685531148316)) (node (node (lf 990878240020267148) (lf 9150449850652492824628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4899512329) (lf 137998641971220) (lf 4899512329) (lf 4899512329)) (node (lf 16712130791) (lf 999881586956828694) (lf 16712130791) (lf 16712130791)) (lf 1035933474257109003))) (node (node (node (lf 10000375941) (lf 1116976278525132824) (lf 10000375941) (lf 10000375941)) (node (lf 58827026571307) (lf 126450682888250) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564352151) (lf 16844898352) (lf 14564352151) (lf 14564352151)) (lf 3211569)) (node (node (lf 1433759) (lf 864776895194464284) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 1117004865827602504) (lf 1482805) (lf 1482805)) (node (lf 193520556818520) (lf 7010456377123196321800) (lf 193520556818520) (lf 193520556818520)) (lf 3449251)) (node (node (lf 1253401) (lf 1026915279751938092) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1130494775062216712) (lf 1581121) (lf 1581121)) (node (lf 69826572574823) (lf 675616914617319436) (lf 69826572574823) (lf 69826572574823)) (lf 1116987274916986924)) (node (node (lf 12819095703) (lf 8412670159695316156468) (lf 12819095703) (lf 12819095703)) (node (lf 1679437) (lf 137999044313114) (lf 1679437) (lf 1679437)) (node (lf 69826438225983) (lf 4698013728) (lf 69826438225983) (lf 69826438225983)) (lf 125351037042699))) (node (node (node (lf 9739988966106397196292) (lf 9150503878454858579992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288703019) (lf 1080989262411497530) (lf 3288703019) (lf 3288703019)) (node (lf 48933972287513) (lf 1130525565414785092) (lf 48933972287513) (lf 48933972287513)) (lf 3227975)) (node (node (lf 10134659219) (lf 8412670146501176623132) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1080987063388209224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6778560549) (lf 747672308155727880) (lf 6778560549) (lf 6778560549)) (lf 702645114081869848)) (node (node (lf 119307280490633) (lf 8855473077860397006892) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 1130534357481406472) (lf 1613893) (lf 1613893)) (node (lf 16175194349) (lf 7969876222341210996748) (lf 16175194349) (lf 16175194349)) (lf 1116991671687872523)) (node (node (lf 2617548835) (lf 9150666023434607001652) (lf 2617548835) (lf 2617548835)) (node (lf 13758931085) (lf 16844718112) (lf 13758931085) (lf 13758931085)) (node (lf 3383707) (lf 1071950177185087530) (lf 3383707) (lf 3383707)) (lf 1035947767908483083)))) (node (node (node (node (lf 1335429) (lf 1117024658312331376) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 1035927976699035702) (lf 11611185285) (lf 11611185285)) (node (lf 16107962512) (lf 1130534359360454692) (lf 16107962512) (lf 16107962512)) (lf 3162391)) (node (node (lf 81000833945388945089052676) (lf 7527046286976412385308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 105561572573248) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 630578717843881992) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391835)) (node (node (lf 117108525670547) (lf 8412526040109193527340) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1026940570264436826) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108016365720846502) (lf 7969849198544423469064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 774704906874748956)) (node (node (lf 18143888236565) (lf 98963160514612) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1130485979774369812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1728691) (lf 7969849205141493235732) (lf 1728691) (lf 1728691)) (lf 126453166161978))) (node (node (node (lf 2483101701) (lf 7822230218754297856024) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 1008911876090232890) (lf 15503515811) (lf 15503515811)) (node (lf 1531270608053633044) (lf 1130507971483648042) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195173)) (node (node (lf 385055) (lf 7822239228152575868956) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 1026926276613275712) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832738461) (lf 6124994647185017716744) (lf 14832738461) (lf 14832738461)) (lf 3391851)) (node (node (lf 1237015) (lf 1116987273641410604) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 1103458883646619656) (lf 34638576148527) (lf 34638576148527)) (node (lf 16175177957) (lf 666609712812425228) (lf 16175177957) (lf 16175177957)) (lf 810742500255236140)) (node (node (lf 2214846487) (lf 981883680853655604) (lf 2214846487) (lf 2214846487)) (node (lf 58829174300739) (lf 1130488178931875862) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023607) (lf 8191237156723686408214) (lf 2023607) (lf 2023607)) (lf 1116998270033264704))) (node (node (node (lf 13221666949) (lf 7822284261949826400280) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 8456306746) (lf 58827831861283) (lf 58827831861283)) (node (lf 16577716375) (lf 138004682096688) (lf 16577716375) (lf 16577716375)) (lf 3375413)) (node (node (lf 2214731789) (lf 8265006121918684200988) (lf 2214731789) (lf 2214731789)) (node (lf 12148056213) (lf 1035944469373550664) (lf 12148056213) (lf 12148056213)) (node (lf 15101321433) (lf 855758700152094728) (lf 15101321433) (lf 15101321433)) (lf 3219847)) (node (node (lf 18143619768329) (lf 8412634126500250615852) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362477601) (lf 1103486371437723656) (lf 4362477601) (lf 4362477601)) (node (lf 69826438324303) (lf 7453178237092054122508) (lf 69826438324303) (lf 69826438324303)) (lf 864790088797028363)) (node (node (lf 35736342732825) (lf 8486511179185817124916) (lf 35736342732825) (lf 35736342732825)) (node (lf 182524098199564) (lf 137999044444186) (lf 182524098199564) (lf 182524098199564)) (node (lf 3162371) (lf 999906875724562464) (lf 3162371) (lf 3162371)) (lf 136348770959432))) (node (node (node (lf 10268778629) (lf 954846692342661144) (lf 10268778629) (lf 10268778629)) (node (lf 26941055082509) (lf 1080990361923141690) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769369) (lf 138003205521478) (lf 66526963769369) (lf 66526963769369)) (lf 3162443)) (node (node (lf 10403111059) (lf 9150566931048665137180) (lf 10403111059) (lf 10403111059)) (node (lf 12953510041) (lf 1117018059967332424) (lf 12953510041) (lf 12953510041)) (node (lf 1099008066820260004) (lf 7453232278088559411208) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 810731505138958360)) (node (node (lf 1269787) (lf 9150666019036560490540) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1130488178260787212) (lf 55531042086981) (lf 55531042086981)) (node (lf 679987) (lf 6272586620770541846548) (lf 679987) (lf 679987)) (lf 1026920779927552054)) (node (node (lf 11476967587) (lf 981884780365168694) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 16844898336) (lf 130305886822541) (lf 130305886822541)) (node (lf 3260681) (lf 882809985267433534) (lf 3260681) (lf 3260681)) (lf 1035951066443415563))))))
set_option maxRecDepth 524288 in
private def p27624 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f745e38c4917ea0a640438067081a039c062860d0bc2195414c82ef069a0d5c2ba82c283031b14319400980623a8401a801f0b960ab40468e9f051202fc2e4823d047e0d34730835506ae02cc05781bb03b6075c1eb819d07aa09342bc800903022f245e18bbf17a22f4c13a8535092e25aa0c0c067030214d412a897d12f6155c4ba42558a6a101c2e4825504ea2f6460e84970aea2c9a12acbf717be2d7462e815f01c60952004c009178d060614f808918b2306c6008c8904ea039c2068e7080132fd461d8bdd189231140738299010e03d42068497001102fe2e58e571d6602340c080bf055a0a2474fc20504e102fe0c08c1f186e07dc0348e5704e6172c74f80b7017e06ec62f828905520d541a882e306ae3ae2755ce2f05793a7e62f8181183e30dc0fb8eb3011a395c13985cb05120aa413880311d422fbc0438e9f1d2e039c6034e9f85523acc0468271004e3aac73180d903b6323a74bc29500d20314738861106ae17a41a6864505c608d20c0ceb31cae09cc1408c4b18be022414981810376076c0eb8c8f17aa301c731806701ce031430885e90c8a3a5c61b8e711cee0d5c171834c9d2f06040dd8eb31cae0a04625808918be0a4c0ed8c8f1cc6075c5ea8067180e039c062860d0bc2195413982bd06ae39d6177834c8303060415685df85de0d520c0cc071d66395c62f824f16ee03941408c4b186e07ec0348e97033a3a545f780591d5602340588293011209cc73a834d06ae0af432a85e107ee0fac2ef864d18f2322c130804106d2060400b4e9d838a051274bcc071d3e3acc72b828118963ad41568c3703f6035462f8293011239d41a683571d3939d67598e5718be0a0462581fb05260b8c74b8e749d730af471782349d6f1b743204eb586aa0bf41a84eb39d5e395a758c6df0c5d3abe2e5828b051e3ab604882a91d493aae72b85cb018e0334075828b1d530a3c752c1ff04e13a6e36e86728bd718bc12bc6df0c1d00260c5862f0c6617942f5860f0d06031400483c484ab03d403380890b923a6c062825504ae2a240c48a6b0c5a130c2f0863703dd3a6e07a80671d493a660628e6b0c6d3a562e48e79811e065a733ce67034202345ce4e579cd2312c72b8023004a01b406480d301aa39545bb8bef180e399c74d8c5e9caf317c7348c4b1cae09d460f8279173a016404682931d3217246038e79049e2ddc74d819d015e032c730819705c60bc41778bef17aa30dc07a81fb1d293a6e03280e71cf20a4c0448e9b03b6075c0e98c8f17aa2fbc731815f01ea3a9e0628ea58c223a8e2f48623028d3a6e149808906aa0d4417882ef06ae2f5461b815f03f63a6a750c1d31ca93a6672b8e691896022406680d101ae0a441568c3718be07ec13a8279183e2e7402c80af033a3a641a68357180e3a7474fc24f16ed3a7674d815702c6057c5de8bd501ee055274dc0e71cf201a40f686370c7617842f4860d0c8217f4062823700fa0e6c6424e999cd2312c72b8c5f04ea307c1568c3703f60a4417182f117aa093c5bb8c071d2f01a411a86410bc217e40728e791d2a057c00180769d2b01a40af81451d0f08d473fc6250d8a191a73ec14500ee39ee30f86dd0bf1186e36f861a9caf39a472b8c4a9cd3024473e4e579cfe0d5c72b8e871cf6022474980cd01a20a441568c3718be01a47344e9385e20d52746c3eb07a139fe73f8e579d0e39ec5ea8e9306a20aa46258e8d01de03d472b4e9397aa019c7438e7b06ae3a4c06680d105220aa462f8c4b011239a2749ce871d1d3a4604983d49d1f0bf41aa4e699cd2301a746c067069a0d441718291055a052c61b8e8b8c4e07ec11a8e898bde1922743c5970b1a076c0eb846a9d0b1b9c35fc6e10d7d3a0e3248e81818a17bc30a4e7f85e20d32739c5c91ce539f6154826c9cf7301c73cc1bb0b9206f40df8bef17aa023c7394e7783f608d273ac2f117a939ce07f819a9ce30af4737c0c51cdb1954735c6dd0c1939a62e480e7057a195432d85e10bd6183431e80c51cc6323c26984d503e20674733819717dd399e0ce819f03422ef45ce8e6580ae02ba731c409190939860658e5f819a0d5272ec4490271396e07480809cb3130c26b4e5797de39562e4834f811e066a1a6c34f01ae0d32729c2b10ae1199e2b885788beb17d43334e51887a393e34d85c30be717cc36c4e4d9c8217de2fb86e28dab1b542e14e4b8b5a1772330c6e10cc117de2fb86d10b85251e4a38321126d392637185f70d5a135a2e3c5a30b8d391e2d685c29c8b080401b4e438d2e10f2720c5b50bb9199637286649c7f135c71ec6950dc21aba71dc5a7084a121c25e8125089d1b5e25885d48d2f1b5c34b469d8dca1a7271cc031006613ca71bc5950b0e386a134c2a904d138d6153826a8dab135c358c6d50dae1ac2719c01d00660e4216ec2dd01f604ca718c2bf1c5f1904716c6dd0ca938ae33c82038d8a1892100c20104061682714c5b90b8d11a62a485d4879b024c1e6446388d216442314e2789ba1752712cb6d092e2dd2711c5a9044a141270fc09306da387a710c06d01da020270fc3e5079938762d8847f0b85386e25f85d49c33081413446b98dc21ae270bc5db1c2b1b44709c6e50dc523962d885c291a32394190832d11a123964728327148d3846214842b006d15562a985550189383e10282a7048d) (q (ReplayFast.packedGroup 6 0xa241278b590aea039473781bf17e93a5e757808d04e63c4444880bf080e022c05a80090b9617242ca858d055209c401881f51d423c4c74b80e717ae15e428b85750a162c8c77b8b39077a02b45884f13837e07145eb4f11912202fc203808b03ba02d40048f11178e0244154826d04e209cc01881f517823a840738bbf037a3a5a788c5351e153c3e3278f0d9d8e0afa785c5cb0b2a16342bc85170aea142c59c4b8584ea2e12784c03d00ed22460048bf3017e002405a81dd1e12308429a8bc500ce101c04582990b96039c0df80c50c1a178432a85790aea39bc161827506ae30241a6824f06062d5c0af88909e132f14033840701160a6404882a904da09c413980311d422f6c0e28bf31e0f039c782c5751cdd3c0e617850f18f53b2676480a09e031b7c3034e6f9cde0afa77fc0e11d1a2e1a778ce8d1d5d3bbe7468b949dcf2f6c2878be683bb02fc0ee80091dce14246164ee981ce2fca773c0bf0a16077218ec31d14d53b662878c429da703ac02c80ae9d83039c5fa4a7d9dea3be24bcc08900d207ec319897584c6190c4b4c6df0c9d23f6760864484ef01a431941dd816a23f413b81dc8bcb3b6459c41dd83ba23f404480091dae075c4bd80bf016a0a644b48bdb03f618cc32185e50c9e098c29a8e8d17d125b62a88b2492d323f40ee80091dae16342ca851f03ae25ec05f80b5053203ac746896d12ea15d477b8ef512d125d629a831d14f925b62e5857892d330bc5b6863301ca38c2450c0e71801077647e808900123b5c2c685950a3e075c4bd80bf016a0a642e685c91d5e06d44bc8ee704f203844b4893912ea228412f81831da62f6c5eb896d03ba3a5a773c089170e2dfc5c0863301ce06f47414ed38b923b4c4b4893912ea242c4508535081e060c1e88be892f31724206840b1d662e54640809307a209e4269840f121725e44ba48fd80123b5c2c685950a3e075c4bd80bf016a0a642e48ee71dd230846218b59081603947778b8b00763bc41d58c411c3e31145c58bdd1cae17342e481b517ea068477e890b077a23f277ec1bd0342031404f8efb8c1a1b743024eef9df63b9c7748b591886023477783ab188203ac1fb805b01653bee7738ee916b2310c0eb897b0b9a172c7578289044202347778059075e0eac6238c4101d60fdc1cc80b1089206ca773c1d71dce00242c685950a3e075c4bd80bf016a172c5ee80ed1dea15d42bc8ef69df3023402780ae9def17245918a7f0306243277ac06f0b9a3bcc040816b03653bce2e6804f00a206da778c03b0bde01ec11b85f9002a1784339839e92f325e42a889769d67101c2058c7a8be319f406285f10c2d17be32086490bc217bc2fc867b1d653bbe0048ee91dae02fc05a82991842310c5ac840b01ca3a34622836b073e19cc33d85e10bde17e4324807b000a08da776c5e91dd718440624ee983ae3b9e1548e929dcb031430686110bc217a42fc86771d673acc03d4ee38d9e19da76dc6490d5219ea76bc06900d630b2739c237165f07d4138463383f608da05ac009017e18cc73980db016a075c76b8b2f1db53b864c080691d1a316476fcc571dbb143c76a4e8d811a172474640b59ce602d476dcb5d01c62fda05ac009017e18cc05a8ed71ce6036c597c04f184630ec04685cb0b2a16342c2824f0a2e304427f82890a162cbc0594ed984b229fa597c3f707d6314c62c84f70a6a2cba05acbc91ce6036c05a8633017e26040048c230546035c0e98bdf17ee03d40718b5d049e142c027808d00d2172c60881f7046e190c32485e50bde178c33d8ed9006a0d9413880170512013405983f718a53b662e483d518b2315c76ac36b074939ce319808d017e26040048c23054601a473980d70376074c5ef8087018a18442f486450a1608dc0fa81fb04e230ea739c633011a002461180bf1daa3b5c61d81fb054601a476c8981054601a432285e90c2239cc0624ed785523ad276ac08701122f7c61d8e55055200c41384633817e26040048c23054601a47578b8f1cd2021461d86331daa3b6c76b80c506aa0344739cbf7037a06fc5ef8e7317913b6e0fd82a300d218442f486451db308dc2878c569dab3b545c746338012308c7578e69187607ec5c780bf13020a8c03482e3046a19142f486110c663b5e04281bb1dad18ce6118eaf1cd230ec0fd82a300d20b8c11a86450bd218445c78085130218cc76bc0c51dab037c5fb49818816315a319c63312f62f7c0de8bf692f7023c7394633979206fc5fb4009855a00240dd8eb4847b25dc4c0897a801302fc11e80090c653b4e3ac87530ab61d424c0c55b130118ce14f8089055a0924177824d069a0d541ab81db03ae3b4c76b8ed517022df45c2863316813b5e5fb8c1116ba18cc5e44ed5811209e40708e6a9da71034768c40b190108f60048eaf1cd20ab405f82ef047a0d52767c0ef01ea3a845ee4ecd80ee000c0a24ebd9d7a0312765c09d057a3b263038ec78dbe195a762c09301b1002612480089d7f3afc0624ec38d9e188a561cad11592156c5614ec18d9e184275fc6130406051275ec61505823aee2f7865c9d7307140e48bd29d67001c1cf4e6b853239c4033806b179d395e043808917b925ae36e861e8c67019c01f80e302be095603b80c51cd617e2004c2ad001201c42ca858d05de1454123423d83a6075c0ed81bb1876) (ReplayFast.packedGroup 6 0x9c474f8035184a0f5414a8c670116101473785730ade1e962ba8c6c8ccf039c04482930cce31b42b785731cde1e8e2048c648ccf10343dd419792f609045e58bf9037e019c62787530b9a17240cd81970062009401980f903721e8c33387a492930f5463347bb8526022478347a581d60362333cc4f187e0a4c04480e70ea617241ea8c670cce0abc612897903f6141c13185690c9e15cc7864667989e30fc149808901ce199c63647a392f62f2c0df80e700ce17247998271015a0a4415583d118da319c0458667880e3c122c2c271187d09064bd85850cce1d4c2cc858d0b960bdc1208e9f04920bf414487a28b0b1d4c2cc858d0b960d5c3d1856b05ee09043d2456190aa2f842b087bb0ad70d5c2c2856b151119363268e2d05791eee42a8be10ac2199e1b18a128ac315845ef885517c20a5c15a82e304822f6c03482fd0cce0aac5f78bd703820d7407387bb1ce2102c5f347a3927625f419d89488ccf01a45ee8e5703f625d473b456190aa0ad433383630ac1199e5f087531d3e199c3d1893b12fa0cec17e89488f47172c3d1466797c2172c3d186669427161452246678cce24ea3a9c5cb012202341458752925f036c06c456197ae21545ed806917be2f8414b82b503820d740738a450f762b3415e8e7106821964367864504723c5c2b08bee90ab0ad479f8bdf10aa02d47958f1690ab0b14757808d1e56172c3d2ce9f0f470924144466792fa0d0449745858b0a0cdc1a08acc8b0b28cc19d8a128ad70cf450142b5864a2a242c285990b2a16342e588550ad625ec15a8c4f06c6291419e8a0305ee0bec124899f182213fc1068a74856b0ad45228307065e267a15ac97b151216642c685cb05722a1415a833d14060bdc12282410ccd0ad615b82b504e63ccc4bd87a30f422f2c61f8f3d04ea09e46128c15172207ec1278f2d04ce2d845d886511e5e056c36785fd00ed15ae5ef832510aa2f843d28a8904e617242b580cd01ae3cc45ec827504fe2f745bf826f0556007c5f780b30bae2fb4269840f150a0ae41b18a449e630c9442a8be117be15ac3d282730492093c5a580e51e722f6c5f08bdf052e1e8c3d08a8917ba0acc0fd82670ca2193c36786df0c8a195c73b8633067a141c74bc2c30ae615a22b5c297064a1e8c3d287a1151209cc1368bdd04ea3cc45ec8b4b049203945ed81fb04ce194432786cf0dbe191432b8e770c660cf4283850b05862fbc2b9856a90ab09cc7348f2b1e7e2f7474b8f211e6221545eb8bbf02be2d2a79fcf2b03a63ad279ec249182a09d46274f3b9dde319a799c08f1e653ce60ff826e9e6f3cac79ac1d306a93cce137826d0062035c72a4f31849e2f7c13a8bd892f707444bd4f2d811e17247964f2f811e172401d803d17222ec4796c0f903560662795c2b10169392e1fb80b28dc71b943718e4a9e4f2f7429a8be89c4b38945a54f2581ea077277fc293052a3082162ce69016a0ac47908eb50376074c0ed85710ade395c2b98f25049a0914448834d06ae0b1432c86cf0bfa3c9c5e38b4917822f4c14980651dfe39ba793c89100ce3c9c5fa8c0517fe0a4c2048e6e9e4f019c79482931cde3bfc6408f2716e93ca60338b5918863c9e0af83b100f93bfe204840516d23bfc63d4f258b2a163428d4f23881230b2790c1d71d253c7e07c8ea09ccb032c0678e6497433c7c5d08b7b033e2dfa5d0c1a703422e8278fcba317ae06945c04f1d81ce2e025d3cba702b22f0a78dc35505fe0d4278bc5950b1a3c5628d85709e2701bc0eb82f102a93c2e7898bbf037a2f025c2c0c504ae193a485c90b170a2e2a784c4df08cd3bfe7778bcf0076057c03b4ef78b920f4477783d71de300ec04f4ed983f6143c11d4e6b80d239dc76c8238981b1b3c3224b3d82b60512485c27f04f23032450c63b0bd31b3c2fe45e580d23c222f0c535185d08f60af81ec83bb019c77b40b5801202fc2e480b5053207742f4823d185e2f1477f809300ce30b420588a1184202242f0834d05c60f540198ea117b6071407a8ef68bc308f400485e9185e02fc05a81dd114230840448c2d081616342ca851f1dfe2f1478585cb06ae2fcc0df8e6b0af209642ba850914fd08f678585e903ba02fc05a80090b9616542c68e97047a093c2bc85170bc22f445b685750a163c6c44745e1849e142c2f08ef11215178628588a11e320a642ba8b3d101e17942af8b59178e3c545fa423d8bd202d400480bf0b9616542c685790a2e08f460d88a10aea142c1448c0d0bca242a11ec5950b0a172c27f82510bc222841448575012608f413a827f18862e2c28780e9009e2cc405984f707de3102450c0930b923c5a2f0c1f700d20a647818f1d046e15d432085e10caa228415f4f1d84e609d47348c449e37057c6004f1981ca03847468b409e2f0aa4788c271006a0f52785c0b5001202fc2e585950b1a15e428b8f0b0aea30b42848b389d83102c616489181ce03945a745e9817e17a429a8891016a00247854ac195822b0c2ab8acc9d2f0c44181834c8bd33c444488069017e101c04580b505323a5c7348ec117ea06fc06286110bd2191478a8b59049e303428581f7046d3c5603481bf018a18442f486450c1a17842fc815f00ee001428582369def031430885e90c46052a760ce691d813a5e788889100d202fc203808b016a0a642e582731d2e))) (q (q (ReplayFast.packedGroup 6 0x3a342ae8e83177e2e540d08ef69d07021c6148b870082068404f4bbf80ca283628786328abb01945f98bff17fa15562878f4e863b06ec2e485550aba0c74633455d8bae0c7c1ad83448aab17245fc8c01063e14d424b8a6a83470d0c0d18f69037601945df8bc517a6021c2aa8f470aba2f541518a0d0a1e2f3a2aec1a31ed22efc1a18bd301ae2f147a38555010e06ec03285710a0e1574597829517912cbe7418236941b08dc32486a90c2a283218ec4970a6a0c72506c0c50abb038c5e04343834607640ed8bcb17823d340d181d9178a15540ed8bcb054216642c682f700ca0d0c11b8bc90aaa3da45df80871782038c5e581bb00ca0d8c5098ecd17aa15747ba455581ae033c0fa81fb04e22f1a1a1c065034607640ed8bcb1ed22efc5e28bc101c60d0c04382a10b32163417b81bb01ae192432086a90dba185432a8f4506c60b0c50985730aaa15bc5ea4343854206ec06b80cf165e190432286dd0d9e19543348343063e2f1c1368273057a2f22366c40b17fd068e0d18a0d1ed61b327bdc27304d938be06b85710ade141c2b98e2f04711b3636681a317f13dd6151806501ca031430686110dba1b3c32a8645058608dc2b9854f0a0e2b02766c29501ae15c42b785070ae608dc717ce2f05851b360d186cd141a3dd406b80cf00ca2fdc0728f6d180e15c42b785070ae60b0c32c86cf0c8a08dc3198ecc9eef09c45fa4f6d8a9a02d2366c1a31ed21b345eb4e6583b62fe2366c1a31eda0d5c7328bf88b031b8436685809ccb28340d1834d05c639947bac29517ed3db650681a31ed73da45eb82e50542399607a81bb00ca052c31286c50c8e3d22506c1a317e527fe2e489ff066e0cf453748598b92283455883411479068e0d181db027e3d9219cc0651ee9068e0dd81a306723dcc62781bb03460ce40af80e3054239f219cc1a31ed20ce40af80e3037601945ed8c2501ea38b47b589750c462e1c0ce819f0d9e2ea43348e651eda308414e833f863e0d0a0d1cf69067221645ed8c2503460cfa7b6c27300ca0a046118c09052e00fc15e80771de317a432c433f9ed22f6c19c815f01c606ec06b80cf00ca07b4778863d067e0c7c3628c210cb609b413982bd18453dae7b48bdb010e0ce40af80e30376035c0678065034207b4778863d063e1b14610860b04da09cc01d809c9de303d40438f6a90b33da40af80e3037601941728be101ea2164751c19d1d4607b242cc2e51de10ce61ab833905c60d3442c82e51eda3bc67788f6917c203d40af80e3037601947bb80791ef317e436e861f028d3dde06580cf007200ec0208b911eee318a2c2c0d7019e07d40fd85849de33bc463183ab18c93bc67b48be101ea021c0af80e30376032c03281470c3e1b7430286371ef207bc26a841907ae0fdc7788b909ef3032c067819f03422ec45c880571eef0fdc0584f6d9ed20b8c1a682e517c203d40af80e3037601940ce8f6d03de3a8e751863a9edb17347b481b505c60d341728be101ea057c0dd80cb00ca13540a3861f0dba17e47b68c65075610641fb8c629edb057c0718f2380ca01f242cc35706720b8c1a6815f1ed206ec0328bdb184a021c07a8337067a2164791819d1ed7062475186309e473da45ed80cb019e23540cf81a117522e1c02b8179016230c41fb8c29076a297a19cc15f01c63da40dd806506723db45ed80871c5a187c31286dd0d8a17e43098f23018a3dac6048f75807e01da7b5c0e30196033c0328077007200ec5c380af18460a0477f4f239e4630cc0ed8f6b18493dce0af80e3052a39f27b8c5070ae13dbe2b88c5e86730ce47b6c06502be06ec7b68e2d0c3e1b742fc815f01c606ec06b80651cfa01dc14a829b007e3a927b6c15f01c63da40dd8e7d052a2f7a19cc5cd1ed206d40ce815f01c604fc0dd806517b6021c07a8e2d0c4a188c36286cf0c2618c40c4818b06723a346174339810e06ec2cc858d092e30cc0ed82f7184a15ac19c83c101893dae1ae8c229ed307547b3c97b1ecb16342cb846a9e9701cc7a54f6380ca09527b0c29d0526313a7afcb811e5a2e8a7aec40319013d6e01d803d170e3cb45d44f5980ca01041db80789eaf0a946254f559d3e15cc6218c5717fe319414e80e51ea70d741614f518492307a7a7c3ab073d3d361ae8bc8965f035c0678e77046a2cbc5e34f4b81c622445fb4f4981ae033c73b82351d9b2cbc5fa4e7d80ca3b343548649046a00440028e7c9d9b019430086271d9928ae2068e6291fb23f411c49ff8b9228ac19d89fe9e8f10245e74f45989e0b945e44f4381ea0714044831f05ca06247168ec30c613d062b58a4484af005c06282570bc5194e35486529d4b304461d80911d493cfe5f7831f18953ce61ea8c589e6307fc1454f0d81ee3c4a33ec66d0cf93bee77d80c49e0f183c06245eb863e03142f581889e0b30ec18f8c4e9d3f024442a4e99914207b2728c5e90c1138b607a814497b30c7c1304b7f81120982542c321133d29d634f80c49467395407c81b892fb0c8c1948a4492eb019407181bf03da0514761863a90ab081415382708f771aa42f647539d3207c234fc6c50c251a5621184791ca117ce2f9869a8ccf1b8434f45618c2a031215acbe112f62f2a120c6e10d29065e2e482b510aa1d4c2b0897b0482313c5e5806717f2039c0df819701ae07546358667187e) (ReplayFast.packedGroup 6 0xb061ea8c448347068c7b481bb01ae01941608bdf0be2313c0eb81db00122fdc5e48c5d0ae2057c07a850718ae0ec420481471c560e8a2f8c1a31d3e0b0461d8f6917be173418f85f118ae0ec42018c591d1a2fdc0da8b8f1257068446245f1858217c462b48a38a6a099c1328011066606223d2c29d063e004c00a818f0786099a2f8cf6903463a7c72b82c118760a740dd8065018a18443678677019e17241d885f1073e0d941b58f388be3035c28385091edd15661d885fc858317c414b80d70ab2172c0d185710a0e0b047b48e9f1cae06ec5eb8bf517fe0c7c1d885fd08063004746828b170209e449945fd80ca3b922f8c5590346035c2b8850705823da474f8e57037601947328bf517fe301414983b1081217c41d145598582068c0048bf90bfa068c74f80091cea0b047b48e570376019460386cd018a18445eb8bf506c61b3c18f8a4b148a19dc29a85588bfb068c160800906b22fe22acc6cd019e01942e4855b18020f545ff836506da0e7c1d58bfc863b0b8c0ee42c18346035c160856f00120c742ac835d0f49156616081a301ae15bc0048363063a17f474f8e751ed2395c0dd80650b92172c451855917de312c79f8e63147a29141458e7107823a3464545599ed2068c74f8e57037601942ac48a39ed2068c74f8e570376019463685599ce2154e2a98559159917f606b856f0f4a0ae406b856f03463a7c7b485fd148a284c79f8245158117f615c80d70ade068c74f85fd1496154462582751ea117f606b856f1ed2068c74f85751e7d0c760d180d7058215bc00483631d3e3da42e4831d0bfa2b445578a47159209646258bdd187e175c0c38183068231240ec8bc70caf057c4ba45fd9d3e0d7479e8c3e863b068c74f80d7058215bc0048e7506c63da40dd80650b9a172c2fe835d063a2f8404a81a1036a0a2c45145fd9cae3af45688a471592157c79f8c6c863b0d74636831d080e102c79d431d9ed2068c74f8e570376019473742c18b960b042bc42c59d6632142018c8a85830c747b481a31d3e395c0dd8065058209cc162829304ea09e449585fd03b62e6c32b8e8d0bf2322436e8f5d1c971834062492b834624ac0ec8249183917f616082c504f209cc32b82c1058a09e414981a30ae63da474f8e57037601942fc85fd0dba1b3c3068659018a3d547a9840317222f2e7468c669257057c1248bc28caf032c067806500fa3d6403b83b118e200e47258b94858b068c18e85731d3e01cc62481db03b239d461f8bc71ea63bc479442c18b96068c18e85731ed23a7c72b81bb00ca0b141458e8d058231246218c4503b6100c73a8e6e8583172c0d18e9f058a0a2c746831d0ae63da472b81bb00ca0a4c32b81db17960b041ae8be717d2100c75e465783463da474f8e57037601946408c89080639ba160c2930b96068c74f82c505163a3418e85731ed2395c0dd80650b920d8c5e5835d063e3af41608a3d148a196432b83c10d9e1b7c63d85fd0c9e0ec4130800500f50b160d180d70ae20c742b98e9f058a0d8c73a8bcb06ba24c44a78341048a24aa5e5c06518d631940ec83b117960afc0af865d00fa1aa43004e6386ba0c7c498431d83463a7c7b485cd0b92172c18e84050812398c6218c7b1d1a387c77781b5051631c40d08279076e227218ec5731ed2068c74f8e570376019418e8e75049239b273acf61052e30fa736c0c51cde183436e86551ea630fc13a8c14863b068c7b48e9f1cae06ec0328e7506ae39b4149831d018939b60d181d71d3e06ec0328073178e3b3c0af8f791e51399e72b8bdd03f62cba731c40917cd2efe06b80cf03ea07ec7bb41a381ae3c5c0d14585818a0d7418ece6d0585068e0d181d7063a0d0e1a182a3054a30921a1cc37054231b218ecf4b0346075c1a18f690376035c06780650b920c7461b8bef180e31b46478e63010e031430886cf0c8a16146258271006a07d41ea8c8b092e08d417187c393fe0d8c42c45859ed22fbc04381bb00ca398c062860f0dbe193c31780cb019e172418f81fb04c209cc7338189031a000c24b8c8b07a20f5c77e855d9d1a2e7218ecf4b0346075c1a18f69063a30cc6358bed0aba312418f8ed10aba31240fd8f6917da021c0dd80cf00ca1724062860f0c221b7c367864f0cee099c29a8c8907aa32041b2836d0a1e3d3c63b455d9ed22fb404381bb01ae033c03285c904e200d40fa83d51912101c597850f19010c767a581a303ae06ec03285c9081a0d8c18e87c3010e031430886cf0cee15742c28bf3184a30bc61185d71d0516165df81d706c6035c06785c903ea07dc2c282711d4a175c5fa8c451d070d7424b8ab0977f10340dd8065010e031430986c50d4e184436786450c1a1b7432a81d706c62cbc11a82e31dee175c5df8e831802125c4ff4ef7881a06ec06b80cf18ce30fc627849704da09cc15f855709952efe2eb8e8306ba2efc4ff4e83810e10342e48ab11eea2efe24b8c588f87068c0eb8363081a3da40dd80d7019e2f6c5f08bd717be2f742eb835d04e21f0c0fa8f74863b068c0eb8363081a3da40dd8089063a2f6c5f08bd717be07ec1ae8f748abb035c06780650b920f5401a836506da09c46208c210aaa310a18ec40d1e9606ec0328087018a184c362866b0c221b3c32286770c1a1b7430281a303ae033c2e4831d07a20f541eb836506da)) (q (ReplayFast.packedGroup 6 0x17242ae855584f23a9479f43d3898a0d1c0c284c502de0f4c54180930b920f541b68365052228ac0e4808700ca031430886cf0cee02d40c280bf00ca3194612855518c52a0e129833505651eb61d5839c87a713141a3816f030a0f4c3d68a2b010e072405f829f00ca031430886cf0c8a283405a8c248f5b02d463243d3830a163426285950a3e05bc0e4808703460c7c1e985d715062a242a78f5915190f4e1e980dd0ab90f4e61b81fb053a17240498a2b00ca0314306860f0dba1b7c2fc864f04c2317c2f8827906da2e741f783d282df068c2c6859702de1eb474f8c3f055a0d5417a846a8f5b06140b780bf098a024c51581c9010e17243d68c6d05220aa41ea8c65184a313c1b6850f01ca3dac6314c6d8f5a13142e4897581263c4205fc0bf18d91eb60c28c4b18420a8c26280930b920f541b68f6e82df13143d6829101aa05bc1a3ce8d1ef105be0c2858d0b92131404983d506da00cc51581c9010e05fc0d180650b9a165c062860d0c261b7436285f90cd617c42eb8e8d06360d1c171846b08c205540b781b5174223522f8c065190a17c463c47ad898a061451581c9010e01942e48f210f5a3a7c6218aaf018a387c4ba8c409e43024c0d180db01ba3c9c138802701b11eb60c28335068617242628093145607240438065018a183436e86050f5a3c447904f3f80760282790c5d7030a16342ca851f18863084287831b15051eb604980870b92312c136827104e600d40ff83d3183e0f5c1f5803f01422e72262c497098a3c8424b87ad188a13141488185191628ac0e4808700ca0c7c2eb8c5901ca031430986c50cd63ae61ac83448f5b13141488185092e322c51581c9010e01941548c6718b2175c07280c50c261b1433587ad068a0d7460047ad898a125c154831b18cd13160c28497191628ac0e480870346019475c8c45053e1eb46338f57018a183c30886130dbe1b3c362864f0c8a19ac00484c48f5b311418f85d70f5e1eb479f80d89d73061424b8c8b145607240438eb91eaf039462c4f219e56319a262c29f034630bc7908c6706aa0b8c2624f21985e07ec14f81c9010e0c7c2eb826106560d1275cc065012221541388c2f03ea0a8c7818b2e898b019473b4185810e068c03285c9030a131475c80931e9a0f546408c4906da31dc02083ab1d1a2e6c06e82c105220abc62e8c3304f207ec130807b0bd21942160c0930b920f5401482c10add3ae6262808700ca322475c8291055e0ac41558c5d186631ac62480e503f6071c64084030a1a2cba75cc4c51912021c0d18c5d04b631247ab81c71d723c846354f57852615c42838c811ddb03942018558898b021c0e48f5705220abc15884c518ca313c3348c24898b3d5c15582af0522034424b81c9030a021c2e48f7507a23a341f283d506ca3dbc7bc84c5081e3d741d883b718e1131603285690a0e3bb461684c518ad3bb603284091dda3dda7bcc0e501ba2e3a7bbc0650cee19141cf83ab0c6630a27b7c1c9010e01947938c431882037401d84091edd3dd6157829118b230bc63d866981ca10242868558898b07ec2b48507046e2cbc32284c50d9e2a34328866904c20ae41a24f6f87563aca7b5c3ab0bf93d5e24b81c9010e068c0328f570ade15cc12d8f5918ce311462c835101ca0a4c1ab82c30cba1aa430a80c5081231ea7acc5c91eb13d7652f84c314a53d5e24b8185034617242b785710a0e096c7ab8f511eb3024c1ea802905813d460d1825b1e7e3d4406c80711e2d3d4662c85cb1ea13d5e0e4808718863c9c61d840901ba0a5c2ac425b812209c4013825a9ea302345cb828b04f21d0279fcc59188a0cd42e580eb18020d8c768cb970516181e13c8e62858317240498f5907a1096e2e580911ea1061e009839c830b060c0c3825b030a0b0406a82b10c0e31aa160cbd303460b04635835506a20b8c1ab865718090b0618f86071892009c0118270830b060c0c2808700ca0b04768829105620aac5e58c3f0f46313c06e803b04f23bec04e4ed1834617242b78ed101260f441ea841300520362768c2c1092e096c0c3818303463b44633835506a20b8c1ab865718010b0624b85c9063e3cfc01380230052035413882c084b701bc12d860718d60ac479046078346172c18f8f571891096e03781a31e7e096c7b48c6484b701bc79f8497030e060c0c28087034601942e484091eba3da45e58c6701ba00ec04983d107aa0f5c1b2809f0c12181c36786df0bce183c00b825b01893da62ca858d05620d542b882f50a353d7603781a30b923cec6228c3f01260f44158856f1eb3104c06c4f3f8346172c18f8f3f18863d5e04882ab1ea309b413881ff01b23d3e075828e9e9b02441558271006a17241ea4f478a0e2cba79fc31f0812125c04380650b923cec6228bf51e4e024c1e880e300760f5c77e8f3d852e30ea79dc5950b1a024442a82ab1e293ce60728c5c9e533a345cd4bcb98d62e4424b8bca9e4f31245c584971d1a31120d1cf4b03453bde5ea8c6d01ea0c7c0c74ee597fe0b140d08eee8c2f185c0624265863e14d41324ed197a6125c5e84ecf8bae132a759c0c50c1a1b742fc807a9d4b0f5c1e84e8382b6051a732c06502be051a132c33304c92b460cb8f2717dd2b0629a83c8920317242eb849712012abe14e8f5692eb183436e85f900ca17c602083ab00f5) (ReplayFast.packedGroup 6 0x1b3c2fc86770aba0e72785c345037a3c5c1588bf885eb05fc0de8f0b17f20bd41aa4f039d3e1724269858d0b2e30fc26f835505ea119a618c40b0b92068c269806518620d941b58ec91e0631b41d14ec98b923a42618c40b0b92068c2698065073a0e941d7850f1861280e14c82a318450d167a5834487a714d450143478c5e193c1e94345868a0c7c1a38ec904a605fc2e685cb18ae3bbc04a827905162ffc0da81a111313b260b7834712560d1275cc2af058124ae04985c907aa0db40d184d307a20c7c12983350b963a3426f840f05160d8c4958e7314b624cc15c8a369ce70ebc1d58c74925717340bf81b518a62e3c5fb83ab12550d1e0b7834714c631ec0b78345068e298c18f83c1066a315c5ff836318f30d745224a638b92068c26984d5038e01942018c6d09be3004643816718b20d7403e88a103e50d1e1a2829d038e021c03280c50c1e1b7c317864f068e298c1e98c7a94c70d1c1a2829d010e071c03280c50c1a1b7432a8335190a31e45318c7a98f30abc7aa856e94c717240b781a309a60d1414e8087038e019406286110d9e191430786df0c9e0c7c19a8c2d03f6099c1de8c85114615a4207836314c628e419e8e76914701947a34265838e021c1324347868a0a7404381c700ca031430886cf0cee183c36f864f0c5e0c7c0b781a30b920d1c1e984d318da228c1ce4c6d875e137c64348a38c9e18bc0438013002a06243d2c33304c11576003807a87a70c7c14e81c7010e228a1a3c345063e15741a38c8b055e3d421a3c345053a021c0e38065018a184436786770c1e1b7c327862f02de068c2e487a5068e0abc1e984d28abb0d1414e8087038e019406286110d9e19142ae8c2f18531434319455d868a0a7404381c700ca031430886cf0cee183c36f864f0c5e1e941d8839c868f0d1414e8087038e019406286110d9e19dc30786df0c9e18bc0b787a5068d0f4e1ce84df075e32321a3c1a300ca1724269839d074a0ebc283857109be32321a2c1c702de021c2e4834701260f441ea83d7006a0db41a283c71e9a09bc13983d3190a315c63880411dde3b2475c43d3881631e42ae85f10082394405043c7812617241ea836d066a05fc2e68c4318820eac7468b8b036a2fd41b181a118760d7446b43458b92024c1ea836d06ca00a419a8065068a21547a68343018a183430886dd0d9e17e433b85f1078e306461643c780ca0e741d283ab0a1e30a21a2c5c90346024c1ea836500ca310c1a286770d9e1844062829105822aba1a3c16f078e0b141e982a5038e05bc0438065018a18443678677068e3a7c6228c431d3e0dac1a2c1a300ca1724269839d075e0d121a3c3d302de31b473981c7010e30b41528065018a0d1c06a8c198122184436786450c1a1b7432a85f9054a068c0328c571d7209cc137803103ea07fc11a8c1905c60b9419c8bcf02ae055275cc2a5057a3a961ae8bfe9ce70a9404381c700ca031430886cf0c8a19dc7398c2f1e0608dc00a83a49ce7021c03280c50c221b3c33b81a30b920dac73984d3073a0ebc618c4df186139ce1b58065018a18443678c638cee318a63bc1f5165d31b61528087038e019406286110d9e19dc6228c211886019476e4c638a1e0e921e9c16f078e322c1628c4b0122215419a8343038e021c03280c50c221b3c33b8c85034617241b583d3075e32345e5c4df09a50f4e032839c878f071c043806507a63a7c6218a83078e19dc36786111e7a03121e9c6c715060f4a546c2e51cf92a0e14f8f3b18850a7e201829e8d8f0a5c1508c2287a7071c0438065018a184436786770c8a0f1c62183d30acb0aac7b844c58556096a1e9c065185a310c04882ab1ce50f1e2e481a309a6019414f836b074a0e7428383af0ae20aac1a2c4df188d0a7e79d8c4484cb03d40c2c2e503b905be0c2816f04ca32041a283d306b231ac14f81bd18090a7e64783c7053e102c043806503f6143c597435987a6021c0e3835887a703747944359991e0a7c2e48c810816024c03280c50c1a1b743028c5d1d1a15545cd4345830a05bc64782651902102c04980871892215461982a30a1e0f4c1a28c6b038e0d621e9c16f1e710d661ac85fd19010d662e48c810756387c63b426582de3ce40b78c8904ca0d6463543c7801230ca1acc18501690d160d18065012221541548e69186609c41aa835104e60a8c0fa82e306ae08d432086dd0caa0af462e4265830a05bc6478407010e01940e382a5018a183c36f862f0c9e0d1474f8c490a6a0c7c1328267002206221a2c18502de323c2038087038e019415280c50c1e1b7c3278c33068a312429a831f03f6099a1a2c16f186606146478407010e071c03282a5018a184c362866b18ba0d142b98347019a106c1eb831b1d72101c062860f0dbe1a042a88557078e005459743478346096a1a2c2a5018a183436e865506b20b0a0b7c185098a05bc1e98345068e03740048bca868f05bc0c284c507a60d1405f829f012628ac0e4808700ca1724062860d0dba18140048c4f0aaa2f2a1a2c1c9010e0c7c1a380930b920f541b68365053a094c51580650b96031454186110c2618542eb86cf0d8a1aa433b866b0d8e0d14746828b12822a342b28c630572315a546c5cb1512153c2bc8a8c98c701942b2839f05720eac6294a8394560a7403280c50c1a1b743028c5f0126)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb20c3ceb10ce900267a58009016a05bc004401386ba28f2004c01318ca004c16081870012172418f83631d4a28f2009c2c1030e004c004817f034617342e4840308120f1c6358c6709a62fe47468e1f09be06d45c88e73034223aa1e3c0130812100c004831f078e24ac53143c784a617242e58c891d1a0a2c5cd827912690b0662781870582315a1acc9ff10b10b060098403081231644958c5c830f004c00481871456096c14f840b18d23202152c35d10b10a7e0d185c9017e323c26984df06c6301c646835d02ce2164181886084b7260462f41878026068c2628c3f18860f1c14f4013802602d40b78013830e002404380651796096c74f8e75018a183c36f862f0c9e0a94160801318ca39d45e580870b920c7c5358797031e063400880f3033a0984139827904ea3bbc1ac853518f5004e16082a51796021c032818704b63a7c73a80c50c1e1b7c340860d0dba181400485c9002602fc5608c6701263a342aa8b9080270b041528bcb010e01940c3825b1d3e39d406286110d9e19dc30786df0c9e18bc00485c9063e29ac5378797031e0634009801101e60674130827304f209d41ac855b07490d665de8b9d183e01741ac455d8aea2ca2160c25b1d3e30fc5e581871cea00243e18e9f010e0b8c1798f25178d0a965e5808700ca061c12d8e9f1cea031430786df0c9e18bc15782a5058215c4283855918c90b0615780710012021c0d185c9063e1e5c0c7801104c209e4160857101b23d4428380eb1dda2e52152c2af1d3e15c428385591885096e5e58187010e01942ae8343018a183430786110dba1b7c36785f90caa18bc327864504b60a94632800906862f2c04385c9063e29ac0c7801104c209e477785f10bc230da2f8cbcb010e002418f818f000603bc2e4879514de068c0328e770c6601dc17188a302ae055477b42a584b6319412d8c2d04b62f2c04380650aba0d0c06285f1054a035460c8c84914717242ad85571e2a29aa2f8c25b18850a9604882a5030d096e5e5808700ca15741a180c50c221b3c322860f0dbe193c317860d0dba17e40c3825b0be20c7c6128a0d017d17c62c685950a3e002404385c914d629bc3cb818f031a29a400880f3033a156c1308bbd0be209cc13c805f173a0d6607580ae84b716342ae85950a3e0d0c5e581870012021c03285c904b6309461f80bf0122143c5908b2f164a07d42a8826f04e639ba12dc0090aba2f2c04380650686031430986c50d4e1844367867704b630dc6188ecf1865096e004855d0b1a165428f8bcb010e01941a180c50c221b3c322860d0dba19540c381a31146024412d80cd06b215cc73782c304e627fc13782e303ea08d21acc58d0b2a147c00485c906b2143c4b68b2686b300240438065018a183c36f86810c1a1b742fc85c90be2387c645836b06b1228e2e48c4b1cd6143c534834116490a9613882a504d915765e5855d18da3d84632808700ca031430786df0c9e18bc0c380090b920c7c5378797031e0634008819d04c209cc13c82751812019406286110d9e191430686dd0caa39dc451833d1d2d31b65e5855d1e06310a5e5c1c7037a2fe22aec55d1ec2061c004808700ca1724062860f0dbe18bc3278bcb184a0c7c3cb818f031a00440ce826104e609e413a8c09970e3b4c6044bcb8c221b3c3228065185115760c38f3b1e1630fc0e383b118fd0d661e283d708350a960fa82731e21061e0c380b502de061e62b8c4f038e021c032855d18be0a9406286110d9e19dc30786df0d0200240d185c91dca3a7c61d818718da0ebc1ac8bcb18b53b9662f8c311dc9157662781c70aba3a7c62b8c3b0762061a2aecc4f038e002404381a300ca1b1c61180c50c1e1b7c317864f098a30ec782855c9e2b0cec1614f11810e019406286110d9e19140048e71046a0b8c4ff4f03834613124b6c96d16413b962c685950a3e17246278c2318be31742eb850f1649061e04380651ec2031430886cf0cee183c36f862f04a60024782818698ff021c03280c50c221b3c322860f0dbe18bc30686dd0caa17e40048c21187e0a6403d8507000600142b4818f046a15cc19b82c2964f17245948b270ab62c8a636cc4f18da317a638c07b0bf21b74339839c98db172418f85d714dd0d660048087191e31241ac8c8915830dac56048fd91fa0312634c5c90346134c004817f0b9a0b147468e1f09be06d46388ee518fe0ed447547a5834224022aec1fb0f4a06321e8c675068b1b7c34042f581260f420c3c187031d0a6603280c50c1a1b742fc807b000a2cba004cf4b05323db40044299868a002405f816f8562068c75a4009868a31940b785c90346134c1a2808700ca157417a80bf0012102c6278c6917f20a641d781bd02ce280e062860d0c221b7436785f90cee01e4003839c85eb17240b781a309a60d14043858d0b2e0abc2b88f030a0e0b0426f82f508ce3da46278f611dda319a2aec34502de021c032855d017e102c6188a030cee1b3c30880c5037a02d45fc455d8b9205bc0d184d3068a3c2c2ae84031e220ebc6368c6905620b02788cf0b0aba100c1a2817f0b9a172c78b82b10556313c6338c3f1d1a2e4414581b517f2068413c889c9e1716542c682911e2915760b785c90346134c1a285950b1a15741d78c6905623c52634c4df18d1157604380651e16031430686110dba) (ReplayFast.packedGroup 6 0x13c1ea862f0c3e19a40f381e31e860b145e44669948a0ef451c83f718a628dc1d38c568c5f100c62b461f80122d740fd831f00d2071c04380c504ca183c5e485f18dbe193c130827314f90d0e2e484d309be13541b186c700122d6461d8bf5188e0d7407383d5068629141de8a3907ee310c62083a7146d0f5602783d48687071c043818303e218f43628613150603120b5c069038e021c2e685cb051606d42f8831f03f6187c1a1816b170209e4070893b04c20f045c2416b8c460c7c1a185cd036a0d740738e63148a230c13c890b07822e84029826516fa05ac710462380122d3c3038b408c3f0c7c0048b5d17ee2e3c0d0889904fa093c60845f1838e021c2e48c3b17162fd40d080e106ba15560f888e311ba18f41e08a7487a7184c062407d80d20d8c36381c7010e004c16083d3063e15542f08497180a0d740738a450782031430786df0c5e193c03e8275049e30722f0c04f06c60f562cc858d07a9155602785990b1a317424b83d586b20bdc0b88e2087a7013c04a80ed00da0d8c2cc858d18762fd479382a505ee0b160b88080858317342e5828b036a0b0418f82c50686125c602860717350d0e2e48a3d126a0d7413c8b80858b17245fb8b8f18ba068424b88c88583172461d8b8b17ea31240d0835d092e2372009c0090b922d645ae8b4f1c4a0c7c009429f891602020d1c1a1117505be3d28b4082cf0c7c1e940b7918222ec19d88bc81433bec050407d84c200440fd818f185e125c6194009801202d40b780098012068c2e4807d17c2023c0cd80331292002403e82b517c2172404781a3033603e45d8815b1e963cbc04580b7184a3a7c506829902ce3d8a14cc40318c902de004807d056a02dc0b3c1bf17f102de03e8009056a2f842e4808f0346066c07c8bb102b63d2c2f285f90dba187c0778065028d01f600481a300fa02dc74f8a0d1d72059c0e0867312f62f5a0b3c5c9012600240d1896d0b92024c0d18299001201945ef8e5717de039420580c50c221b3c33b8ec906ca0db43d68be2816f01f4004806502ce02dc06082c11d9219cc1b2836d12f6116c5f18be71ce6010463841678d8e172403e80930012068c0b38c5717ce30b4072897b033603e44c0416780fa172404981a302ce0a660cd803307a9059e3638167001201945f78bdf17b63b9c20580e51d920db45f183ab053217bc006823682cf00240d180651e9a3b24019836d1caa2f8c5ef8be717b62f7402083ab01ca01ec2fc86dd0c8230a203ec009032e01f414f8e9f114625ec3ca816718f601f414f8e9f1146172404781a3033603e47a5897b155e01940458343058a03121a1c009032e3a7c34080650c1a1b742fc83430a6a17845d543438c1a1b742fc80650bc22ef214fc1670cd225ec339807d02ce0d0c33485c9011e068c0cd80f91e9625ec531807d0686059c334897b0b32163417b8009032e1f0c2aa825b080a101c1e0829e8aab3ccc04585c9011e068c0cd80f901de3d2c4bd8065018a183430886dd0d9e17e431188590be223ac7ad8bc50aaa2ea2475c08b00ca031430886cf0c8a183436e86550c0a09cc0048197057e39c42a789ff165e08e41de800503ee0b940508bc305022df22f8c06517922ebc2f88c228f87172404781a3033603e4077897b11d624aa0b3c07d0012065c0b38e9f114625ec7a58795155e228c2e4808f0346066c07c80ef12f60b14004819700ca1f0c04580c50c221b3c311868114d214d47418bbc94d301947418baa8d031a045ea47c380ca31145e88bb90112056c753462598b230ec29a8c5e82cf01f41a181670b92068c2c6897b0b2e189478484d28c4b01f41a18f6702cf0b140048bef17d22f6c0b3850f011600245ef80e50ab101f600481a30b9201f43128071055e2f9c0478e950336036407c8a688c4b01f4334897b0ce601f4334808f12f6068c74a8f4b0b92066c01280f914d60aac07786c700ca29bc6108bc5175230bc044815b028e189436286130f860312537c5c9034601f4334808f12f63d2c0cd80f90d8e26023e1c5990b1a0bdc004819707821f0a535c1a314d203624c0cbcf13022eda534c5cd14d119a60048be680fb068c2e685c900fa023c74a819b004a03e433482af01b229a607581b88cd301f44bd86731e96172404781a3033603e43638f17055619a4531cc2f17a22ee44c0c2e502b639f2339c1cb03822f02334c36b0806022c36385c9011e068c0cd80f901de25ec03280c50c1a183c30886dd0dbe1b3c2fc85e30c4619143348673178a3a0c5d446738b92023c0d1819b01f203bc4bd806503f6005c01e8b9f05ca39da334c5c9011e068c0cd80f912f62eac5e38981184101f60048bdf17d20a5c045807d055e15c42838eed02cf07045eb407d86d6100c0048bdf01ca068c2e4866909a601f426f8bea80fb002403283af073a19cc36e85f900fa059c5eb466980122f6c0458297058219a45f64a0d9ec239d461d498182b617924b6c3d517ce00cc0cd492b80ca2f546258c3703960b94745885891d7172404781a3033603e4077897b0012065c032808b080e14d46108bab178e056c17281450c4a1b1430980c501c62fd2451c00915a1218604481dc90b301945ea8bbd0be230da3cac1cb17aa2f44340c535178d17c61728b3c8bc300f42aac15b00ed0f1e74d85f88583072c0e78bd312f6)) (q (ReplayFast.packedGroup 6 0x1a42b985690a0e18ca009c1a30d8e071c04385990b1a0d8c00980cf01ae02dc6178c5919163004034835d01ce03a464481d905ee2f4450982e513f6285c18f855f0aa231147bd8ebc816f004c06b80cf06c6068c2cc858d0b9605ac0ec82f706b2059c13681e302de2fcc6038bc105ca0f542b583bd016e28242bc8551140905be13985990b1a0bdc1ac86c7038e021c0b7835d01ce284c1e081f503ce2f140338ebd0aa20c6c52541f5986e079e0348e7082df16642c682f718463d141ad83d4816f0d640c1833b016e02b451341678b32163417b83630d8e05bc0f38bf317ea301c5e082e502cd079e1ac81c7010e0d740738a1307821a0403380c50c261b1433581e70a6a132461041e7838e30dc62582e5067d05be3128f051e8105ae1b181a3001205bc5ae8c2317ee096c62f8c5d00d205aa009c36303461b1c0e38087001217240098b6d185e31646458c0100d20d7407380e91912079c26983430c7a1b14309865b018a154c7a941e798b2300407380870b9a17245cb81b5034223a447184d30abe13543a940e980122db40368c011916071c04385cd0b9228ac2eb80c51562292c30681830dba23a431b8ef3036a07b4074826680270d8c0d185c90026079c0b781f5068e134c0048b4f01d2013c14f806d0b1a165c162846689930b941eac31b13f50d1e36381c7010e00242e4835d01ce0d1c61b8b571d82134c1a1863d0d8a184c76b80c4868f039c1ae81c7010e17240348347080e031430686dd0c6e0f541a184d287ab071c04380e700d2101c06286110d9e19dc0048edd16d10d1e03480e706ba071c04380090b922ddc26983430c7a1b1430980c5080632121a1c4d501d2013c03681f304cf055c04041f58d8e071c04385cd0b9206d426984d503ea2fcc60386cd170201a407080c50c221b3c33b8edd17fd07d60e3808706ba039c1338b8703421c9c0fa4267838e021c03481f503422e7420380c50c222e54367836b18c507d62e4855482df0d8c0d185c902de07d41a1835d04ce30dc7608c33092e1ed40b543438b92172c6038c05092e175c2bc855c84cf03a4027836304ce071c04380e700d21b1c20380c50c1a1b7432a863706ba01b4040815703e63d4c26a8573083d099e07380690d8e071c0438c8f1456125c06282a50c220b8c3678645049e08d40fb8c1e83eb00242e48b77169e38945ba835d0bae2ac20b7c3630b9a06d40b7834306ba099c0fa80690f82175c61943438b9a06d40b783630b3216346038c05092e24041ac8ba105ee01440ba82b381ee0bec099426786ba07d4203816b1736068418d88c283eb17246478b9d092e068446e416f80122ddc5a7816f16e9079e3638c2317ee096c62f81e703ea315c2878ee11db609920fac09103ea07dc137828118210996034823683cf01a40e38087171e037c06286110d9e19dc76f41e38122172c754826c82d71b1c0e380870b9216642c684970bae0d6455882f702e2220c0f581e70992031434f86a680270d8c0d182b304ca099c0368013011a078a009c1a306c609942e685cb051606d41a3834300260d8c36385c909a613540b543478b960a2c5fa8b8b06ba068444d82c1864a230a133c00916ee2d645a78535063e31e2132c6c70c4a308c61d8f0518be1e845448a45067a0d1c36f86431db2315a0d1c1a305563c5a130c35d1ce1078e07480d88347078c0d18c2f188a07ec0348c5918020d740738ecc8347078c06b856f0ae615c428380cb01a61b1c0e380870b3216341b1801303b20bdc1ac81a304ca0c7c160804f0102055c1ea826117e63ba45e2835d1ea6019c522865d07823a02130c31f038e021c03481fb0c66192432286a90d9e1854328826704c20f0413980c51df2039c0ce8f4317810f5636381c718462f247a280690c6639fc71642c180122d5c5ae8b4f16920d7417289fa84cb076413241a386c616642c681e301ae15c400981d905ee0d6428386c7038e021c2e685cb051606d4132831f03460b041a1cbf30c0e2e1a160c0690c6607ec03486490c8a1aa436786150ca2099c13083c104f23c7406241a38b32163417b8c2317ee3d140d18b8e84cb1b1c61d8c2117ea2f1c034835d01ce0b94717407d8b960a2c0048b590c462d72009c36300260b0403e8c33092e17820f1c1e304c90ade036808084cb311418f8c2f00d200245b6806d18b21b1c0e385c906c630041ae80e703e203a4027826509a6135451b808102ae07cc31d863d0d9e1b14322865b0c6614a47a9429f80da0a7a132c5c9147a292c0048b6d00da173464484c3147e0a7c27141f1988a31642e58ed083c71b1c0e38087001217241b181e316ae30846118bf300da03b418f835d01ce1e1c5228a3d0782125c0628c330c1a134c36e84d50c6e07c40f9819f0342055c5d48b8700ae02020f1c3630d8e071c04385c90b9601a403e84d309aa137c0b580eb06860c7c0fd81e30c3e0f543178c030be2099430782b704c219443678645046a0cf44a0824f0511183e52283bd14720fdc5fe8a37074e2ffa2f8c40317fd09960fd831f00d2071c04380c504ca183c2f88bc08c5f01a41ae80e7148a0ef41e08a39081e3d1c2b4461f89be00242e48b4f16e20d745228a3d077a28e41fb8b65146e0e9c5b441e380d201f436383630b92134c26a816b06860c7c07584df00122d745fb8c5b00da) (ReplayFast.packedGroup 6 0x182234fc8a103dd19c633885f88d3700d41c946918b461752347c2950a1615d471882648d0f0c441a946198d0e1862142c2850ba91a2e25d85d48d0f25ac0a346818b52168c18b405380a60ada33fc1d701ee0552131c2931e1e098a305c1c5028d13264b584c883db03d40de86090c163b0c281814503da0b8c33bc357069519ce2f480768ce325ac30e466d81d60fdc059466b9d86051a0cdc08904ea07e40cd46699cf601da331c37106de168232ec139097a06d2328c0e1008a09fc320464f8c8e080c0a5464d82be132208ac3230229192676d839e8c8b03d40a5404980d201220cdc293033519060428eca81430214050463f80d22cba31ec0691d9918d603488fc8c67037c77e462f80a20ada316c08b1dd917be03585ee8c5702245ec4625852e3d4a311c4051da9187e2d18e288c3b06fc7324615837e3dca309c0851e7d184614d89788c1f0024712407b80ca01ea03bc06500ed01e60328078846b01a411a42638112098a0c5c0870315063e043818e874301ac1d0439f80d60e7a04ec08501390e76035839c874b01ac1d243a380d60e8a0c6c087031908ee034823a847301a411c414b80ce052a0a3c067028d05260338148828b019c0a243c581160f1204fc085013d028e04280a28793022c1e4460d8dc21a2a00bc6cf002d181e367861c8be31b7472545ed8dba19fa2f3c6710cc5179633886348bc719c431545e18d6a1aca2ebc6b50d49161635a869a8ad71ad434845658d961b022afc6cb0d1d157637286bc8aab19b436445538cda1aaa282c6c50d4d140e362863c89ff1b7c27f45018dbe18fa00bc5e7002d13fe2f18016831301940de80e502c600f40cf818889fb0aa413844c981ea019c74e40f3837a03ca255cf2b1d6912a60488e3484d3024413442dd80ba0b72253c0ed083d02ce04680b2894b169427f42e18b520b821e7c093079d091e038824684e30244138426b812209aa22ac0911c31113e2d3844e88a7172425344518b9212a2226c5c90949055603781548163023405840af811a02ba1eac5a509f90f0e2d285048783169428043bf8b4a140a1afc5a708a90d6e2d3845086b3169c22643478b4e114a0cac08f0329064e04781928333023c0cc43438b9212aa19fc16d1e190c6e2db85c6863301c470742c580122dd215ac00916e10a960048b6c853f00245b4429980122d92137c00916b909b60048b5884cf00245ab425b80122d4a11bc009169d07d60048b4883e300245a241e780122d2a0f1c00916c1068e15880d88337193413141899d3201da079c08701e6067c0c4419781ca17920bbc1770342067c6a741779ad206946c9416f852e039c1ae82bc82d73b1c327404f809e01b472d40e989a610b425440c58cda1a1a05fc6dd0c59012673b82591d55004e009804900122db41268c2f049e306c0fb8c670d8e25ec5e8806705ca08d432086dd0caa16642c682f718b205fc0cb83631802039c1ae89fb057a09641398f33188901260bb824d049e25ec03e808b02fe031415a8c2517f2313c60a81bf052a039c0fb80491caa035c0ea8c6b0f462cbc283850b0ae202fa024c1f7052a022c0bf819701de03e45d8804901d22cbc11b83bf03e903a62868c64818b0d8c4bd807d0b32163417b8177011605fc0cb86c706b20f041e183bd0346072c0cd80d7019603a45fb8bf317e20b945df8f490c921aa430a85ed018a03847af80f102d503a60e586c712f601f40748f2d02de039c1ae80c51ce2183413986dd1e663be431b819d03cd03a607481e303e20d744858e7083e32e3c6088c3b04fa0114050419b92f601f436381a3011e17240cd80ef01f207c45f98bf117460b940fb8049046a07d600b87bb0c9107c62e4808f033603e474a819d03961b1c4bd807d02de039c1ae80c51ce2183413986dd1e6618dc0f3c1ed02b22e9c13a8baa82df01f46118baf18223d140fb8e8702dd068e4bd8bc117922f0c0e080e706ba39c413982751e662f1a0bbc08b02fe065c4bd808f001216642c68b6116ba2d2414b806703960d8c4488b4f02ee0d74799885504e60bdc73883c1054905de045897b00122d744488b49169e019c0e5835d02ee2d140788159034607545ba84051d4d068e004897b1692019c7518e9482ef00245ac8b5d0b963cb45a0828b04f20c64498416f81e205640a2416b8092005a040c033003a0e5203ec06700d22f12009c009002601f41268b4a80fb01f40098009049a2d8203ec36300263a7c004807d16da30040f8804f1d3e01c42e5808102cf092c144407d80260d8c126807c81d3039c06f8b8e810303b404080ed0b9a16342cb8ef903663bd40bb846680fb3a7c00485c916b22d745a7807d063e0d745228a3d16d20ef451c83f7146e0ea45b2401380262f6c0348be901162f843638bdf032e2f5c0e0835d01ce03a45688bef0122101c062860d0dba19547388f5304e6153c63b826e81d32f845ed80e908062f9a074c0e70382022c0b3857301d1059e07381c100d21612074c0690ade15a415585071ccd02de02a8e208027004c633836317f202dc05f8c4f0b2a16342e585790a2e15d41af8ac2816f313c5fc8c25053200245b0824f182a07dc07381bd052a01a40438b2f0aca30fc07381bd052a01a404380c5016e039c14a8069001203a45b040b78c221b3c32280b681d3093c73640b7852a))) (q (q (ReplayFast.packedGroup 6 0x20542d183990fee17242ea4399810e022c21f87c285071f9c1cc8377011602141f086890aba0a0c1c288c110090a0e1bb87e7041a0e64225805f07260a0c2b5c123102a168c2ea83f18b1a171a1f6c32d06521cd4097876e87331f9c106805f06ee042c3ed808b010a1fc41c8836d07c2021c045868d0d121a5c34e84410f8611bc3fb86df0ffd0a0e045808514261ac41f0420d8ad6083414183ed119215241c7c38f00420e621f6c2830fb615ac3f886a10ffe11bc1848123102a168c04283ed0e2e25e21f6c7db0ad61fc435087ff08de0c2449a42838fb615ac3f886a10ffe0834237830901160224141837d06f220143f388c907da37e43a9828107850fb63ed856b0fe20c2435087ff08de0a0c1be880511920de43f38123102a168c04283eb12f10a0e3ed856b0fe21a843ff820d08de0c2409188150b4602140448c751aee37d414185d4841b1f6c2b587f10d421ffc2378309024620542d1808b010a1a8c402837d041a31d47058d770baa022c04283f10fce202c1eec3dd0d622162106c6a30fb615ac3f886a10ffe11bc0458085041a24ac030839907da0ffc6bc420d8d4620143ed856b0fe21a843ff874f08de048c40a8883041a0c3c3b74883811602146b78de700b60fbc1cc46a38fb615ac3f886a10ffe11bc18488c90d4628ac441892b07a928ae09188150b4616542ea492b8fb615ac3f886a10ffe11bc1848123102a168c0428061125624d41f789799732175249ac123102a168c0458c870ba924ae3ed856b0fe21a843ff846f011602141c8836d1af223ae07580b29107022c0428d6f1bce0f0c38bc05b07de0db41c846a38246205410585c70b1e1292350c7db0ad61fc4184808b010e1a843e187f7099a138a350c56b0fe20c2421f87f70b921a8c2b287170d42203a38bc123102a168c44185d4887f1a8c2b28123102a10fc1bb837d100a284c47546a18d46159440c808b011214ea21fc4230d421a5c0918815087611dc18a8716861324ac3ff8935096e12b425c86a10fce1fdc39a869706f2108c184843e9257021c045808508de25e43e1892b0fee1cd425887e706f20f74346869708820c261968113021e1edc3b783090e2d25e604580850d46157c4bc87f709621f9c1bc83dc92f3199c357846f1cb22062475c3d50b1e171a2b5c819010e022c042853d0fee06a425d84b50fce1ffc1efc3df093914f62578427089d048e09186d30ad5048e09188050d7e2302091c1230ad61b4c333853d0ffe24d44bc87e711d61afc50989018b4a1752475c0870116172447587f7070e24024bcc56b0da61afc4bc8a139032022c044853f0a76203a4bcc56b0da6199c29e87ff126a18342d28123011602141f0837711d61752485c22b05c123ae043808b0b2e17241a3890a8a7b15ac36986670c1a048c47587f10a7a25e43f383790fb525e6045856b0da6199c04381230c1a23ac3f887c30fee12c4451874f11fa24ee05681b88a7b022c2b586d30cce048c30688eb0fe211c435f8241011214f421d48eb9032021c045808512f212743fb84af068e0ddc1c383dd0fcd23761c383468ad71f6c40c85ad0ad61ffc23d85c28f3b16fc23546c3884a0d6a2b5c8190b5a1f6c2b585c286df166c25283d500c20dbc1c8456b824611b423a87f1096a06a6212844e824723f447581a90fee042c09781230fe21c5c23c8a128353022c04281a911ba203c29f88830a82150c40286c30fce1d3c2b5893a835306a43ff879d095a1724191876f144f16a42ea48dd8a5a237249dc3e106660cbc1bf87350ede04bc3f8453b9016154429d41a9821606a43f884710116022449d86d304821afc21e853d8afa14f249dc81903521fc42388e468d63157434445e58d5e135a0d4c1a9144e1cd40f0893a8353042c40c85ad010e02142f281a90e6a049438b847f09b61ac42e145e58bca1adc26d847b0fb5289e09788ea942f13b401b493b866224ea24ec4c3093925e6043808b0842109c4bc4a13810e022c3e18423141b390c350453d8a7a202a504c1eb09b52816096834693ff13b427580369303109c2264979893e1fda45dc8bb0ba925b609782e092930494227493b8e2e04a43b74935810e022c25684b5121524ae043808b097a12cc485c7f712031f0c3f848fd8e6a0c9c3ce48eb8ede0c8c3ce43df8d46157c1ef48bb8a8622ea474c08b010a0f7a46ec8051193151c45d48c190162166045808910b122f62a488bb8e9e228e192879c9143105406c48838116022429f880510162166272853c90ab04bc22747c38846127a3e0c2a91e691eee034867b1dc63a24775800d04c91ed625884508f5b016c05841cf839e07143d641cf839e36b40e68dce839f072c0e381cf1b5d1eb60e481c71b751e961b583b1078f0e7c1e3807a8f47019c3118e2b029502760d3809c8f43010407283b700f51e5625c81b88f0f01041d5839f00f30f1c03c47538a92100231cc09d0c7207ba393c10503251b960b681548dc3072c17281448dbf10b425684cd0899098e13a81f904c51b7627085d489e713cc2d046cf8976169c2ea46cd897a17522f5c089053a17aa365c66307211b2621283588d8f07640aa46c581ba00ec03b46c187f2175235ec5410ba91ad62a1828c8d67150470d41a383b6068a355c1d700de068a354c1ef013e18e678086388d4f198c1ca46a58c0e) (ReplayFast.packedGroup 6 0x4d42d48e1a8e770a84546412988f611bc23e87f30e3604a4092877506621cea568c34b1c0508262dd820895871acc0bc8493088e1acc2498aaf8b4e2c8456846d79c1a16ec36b451d8a3a2c8406483b107720edc5618c7d1c0e106437e8aae95872c84359869d02f231bc561849296af0c3409d468b8d16124a28ec3b10a392d4e1b5840301a6141c2698495169f0f441d2451d964203245da84190dfa0edc5578da08a3314742c78518969712ec0d44b499a7e06fc69d4b45801e0e92352c1a70d492d065a08dc9034a359a5a0c1a7033e357259ec06f1b66056c6c846698cd2187246ec42509762372597c5bb14f92ca62d685d8964f00a400c85410a7e0e4a34ec1790892124a1e8c3d107890f1e01483c6822b034c0128e1b032903ce211843b0d261a7424d819f022a03ca592c4af0ba92c86069806d0b92134c16247618ec2325c0d28cce8ec3069c0cf8c948d4b027c3528116878f15041e74005802a00141e341438ec20c8c3c641418286050412b4b038bf23a6c1ce4afd822211023c3c3670f0d1ace2dc86b30b8d1b5e069806f0dae134a104c06f04111b5e21684668d671b5c359464f8c9e08ea399ce1b0e651b5e06984d30b46172406484190dfa1b5a568c6fd0ba91ace24286b295871bf4381c4470ba91bf6064841f0a821062359c6fd02ae01b416285a30192009400c87031586107c20c86b302691c0e1898157004a00643818ac115a11c0e0378dc31b6e0ec43814ad182b6057c6cb4ac380de01b46668ce902b232e2560c30f02711bf624686fc8fa339242ee46fd861e0c4c37e47058032009c2a28549045d1c0e3e8870503d61ec237ec70306521bf2558c5410d152abe1f985d4951329f43894a838966175253ec07109d2146a53ac2950c7d17be2f7826494df0a8c1324645897a0d62250c4a1069d184624b818e8ac7071432245558396052a15dc08b0a6a07ec31f82650c22192c15d85550ac529ae2d484688823104406c4a69836a1e5407c834e91ef0dcc1e7482b94d229ac415811111ed29ae086811310f529a642188b1021e275a531c40f0725291621285bf0b4128e621483928167174c0da81b300ae02ca515c5bf08c1284e167812105c11266261849892831524056828a84570234048854704560a32464c08d0122231e10e8286917714cc3c748a38b3611aa3e2c325064e1c822f3c313117625042f387c5060e0c8c39f47c58eba0234048828b0a8e1f1418383230ee51f1629685330fb11b6e11082868bcf25043a0831311761dec2f386db0e491d7604680910f891b6e18388a28bcf231c46487990416284c08582df0eba0b1c16c85e70db63874188870094270234048808f036e25e62e9828a92830c94183832f0eb924ee25a8483035124d613e82751ae524ae6b682791bc51e160488785125606840d28d8a92571e1404680911a8a067c6b148e981a2033c049835500251d9e211843c8e5b024c04784af11d11c3639687670dfe044c3864767821e04343b3472d8dee1c8c088872c917722ec3d548fd864a1d5a32ec08d0056006c047865d036122ee18388ba91d3109c22848c9811a024414348c18ba606d2441c0cf0056055418888828f8b150c1454785811a02440478d591b8a069c6bf477d8f8a1e1419d877c8f8b0cdc1a087c48f4b100c3d24859843a0a3242ac08d011e17d62fa88551b1a06946b245f590b2371a174c2e90bea1b6a441c8c111060c9c1908728918300ac06788c102a9231e046808f097206d2460c08d011e05b40d848bd86421efa45dc3230ef1220e01580cf02aa05b44418725011a023c0d848839106228e198875c910700ac067830d02a921666c081a71ab521560cf81a11a9120660d28d6a902b053c104c42508cd081e10382090b410f26201836b074a0f441e44407880e0dac28783a48747143c1d1480f879e3a44258813c901703840738c96900b074c0c947ff8b66176a3fbc5310a5a2c0a3f8c5270a56148c57e46e38dc61b423f3c06f08c51f8e25c84830fb7109442a47d589ca13e23e3c7d50f8e0df43f147d586fe0de43ea47c380f20e723dbc05d02711dbe04882a901b11d3e07880f51a791cd6082834e8d63019c75346a380c200da350c4ef0b7a16820b5c293057a05ac5bf468983a60aa41a5456b89ae1abc12083a9088114ee12c85511be112761a08e4c887f12fc49d43f1865226921f6c9a5065e25021efc8c7065a28ea1eec4d9073317843754309896a1752141c4b506b104f62168452826f04f400e8136841b15442ed412391fa083414187f702461ffc40c84c308da022c043849d0cce1792091c12309122052141c4b30b92048c40a85a3050622ec40742838966172409188150b46175414188e9117a1f9a141c81901160224344855d0a7508363ed8819010e022c04282830ffe083418487f1097612bc3f383df0fed08361068123102a0e643f883ed06261eda1ccc28311461d3c3ed8123102a168c1cc87f70b9217542a4830b8a86105a141c123102a0a0c3a7832b065e1edc185876e85071f6c2b58283024620542d183dd100a151c2ea843f0b2e0d643f843dd8fb615ac09188150b46022c04283f10baa15243f3880b06f60f722b5c4b506121fc21f8c12307e22052141c2830d421fc4106844b11461d3c2a4856a8d430a0c451874f0a921f6c21fc3090246)) (q (ReplayFast.packedGroup 6 0x3c04036806f198e338c078807119fa042c06a8063004e067421f81a5194a0fdc1f58d251a5a012c1b4861904d6342230cc08903f613fa0d2c04302bb037c04f4129834a11bc094806d00de331c0ae846d0216034c012817d0d7a1c3c66c8463099a0652094c1a5086a00a400c806d087234941c886c9097e01b409441a580da01bc663815d02161aa40d28ca516ce0a7c06480190c3202c405785490d811af6036806f198e0574236810b19c605f40cf86f48c3301b40378cc702ba11b4085817d0e1612f40d441a580da01bc66380f10d7a33640e2861903491af60698025069d1aa6236806f0a7a118c26084cd0d661a7e3f5847b0fe5069602181a5022d14760148019096a1a7a247c4b70d7907c60d386a882532d9c28e4047819201b409487e703e2123c02384190dfa2d844018cb300da05e414f8774900701c4037806d08120ea467d8cc5039a15de6708d1107d3143414a80e70f760e94007801514e9011e24781f100da011c67183c780da0aee1d48ce0808f2b4424781f10fce04a40368b6109c2200c692806d053e011c14dcca501431c142ea404780da0a7c0e180df008e175406a806d004e02842a18577078e344c1358d331a5a0a54684840d0a160aea050c0d5019201b4031802708360f5c2a483e904d634b468484050536028413c8d1290071f9c24188028e0b03241fd87050835200e0f8848f00da200c1d48cb090072b440f887e702521304012801902f204e416f850d061e2c841e0880316db01c42dd851a96b30a545ac4b698192106c29f87c696cb13040378f6496c301b401280190b52169c5a1817902712d6614d8d0296af01bc0368b2787523312568c48f03e201c40368cfd075233ea247c3b7091d2b061728614891f07c41d887e71b420024064848f08321bf40bc8c6f0eeb1c0c3ba448f83e20ec43f38da102f201bc6de80250032376c0af87190e36123c56047198a5614cc29887150e321c4c561c53f0fc313a41ea41f18fce1f84036802900320e4422481f1088a2b0a3f0c129098201bc7b287e70fc201b40f88ad0964301bc2cd858f08d52b461f98ac28fc305e43f04ac38ff620563f685d48be717cc21d47e7825213043f347fd81ca0a542f886b10bf2000c03b46d780da147614f85d488b30eb41d98d24888f0edc1dc8e06825311641d8812884ef07ec31f41f3853609da094c4590a3a01bc40a8dc11bc2057c0718129088e381c020807700de37046f081bf02be038c0388def01aa034c2ff850303e60d5c6fe861506ba0b8c56844478a3a205422384590dae31f426e80090ff920561dc84588ffb17543fdc0c907ea2c9c20d471f8b7e205236bc3b91c191a7e25b839088b3111c28e869f0ffa0324036845908361b5c1d683b316ce34945938e268daf032420d87fd09ba01b45b78d2f0baa2c9c36b4705803223ac37cc5430ba9116628e806d1586116431cc6d71a5d11660948459088e147434f8ac316421c1426e87fd01aa01bc0368027075a331c6718cf11a4a05840df804d1a26039c2ea854907f609ac65287fb0df218e4186819d0e3d2d4e1a58d1a964301b45b78b67074e2d8a382c06d0e0a2dbc1d68b668e0b0b7c38287fd1c4d2b0e223851d0d3e1ff41fa87ed1c4d1ff603785970b1a119a39ec06d04dd1c7e39e83310e3d1fee13c827f19d51fb601480190b4e16941ca469f80da34c41d68d388a3b111c22c806d0052006428e84df058a34c40bc83a90d3d1f8622487e08d3f1a7c69547e18eea112436447c78f8e1f841bd87ec8a3b0edc22384590252137c28e46c9805200641ca8545072114760048029003214746ef81790d3f11241ca83910a8a1dd228ec51d00de009400c80e3076238246e1844902f206fc09c813505be06746f2869f067114760048029004a00640ab851d08920e541c881350b4a151470d451d80de137c6df815f1bbd111e2238ac308b1111e22381290d6620041048b20888f111c09486b3100201b43f584750a3a1b2436bc3a91a511b2609486b310021fac23a806d0a3a34e4223802900320e441eb806d07ca34d4038806d1a022d4c28687fc888f04a4359880108b201b436b84470fd611d43648d2f076e381a364c6b302f2124a223c459088e1b5c064841909761b2236bc1290d66200422c87fb0fd611d434e86b310021b5c590c52b0ff91fee09486b310022abc1c385310ff52abe06484188d170904220445988b204a43454813897610941a3468b80da32cc6d483b91b4e137c35988010a561a2a22cc3b108b119c6338833888b31164359856b8b7212242e3445980da01c46578cb9025211642b588010a1a1a2e29887fd165e1fea2b5c06f00da122c0be4459875a01b465b84df00da32dc0f8868a825301b426a851d0d662c840948aaf196e1a2c0368cb700e232bc65c8cb300520064243845907521434658839514fa15aa345c0c908321bf40368b430d15200e4018812955f04a426a8b210d6614740368b570dfa2d64697412989aa1acc069806f08da11ec23787f308c6134c094853c888f111c557456b8ad61fba544c71b0b8614ac2d587150a622a225abc51d16ad2d7627484a496af1bf4064841916421acc5ab8b5982f2124c2d38702900714ac298880296af01b45ab85d5075a2dba5abc025003212ec25f8b570ee92a362cd858f08cd1dd601280190272) (ReplayFast.packedGroup 6 0x27c24280af013e17140508377002e11b4037870b09121c3c35984c108d6108421d82410d5e136a04fc0170052006438d809f072a02fc53e852b0e2902fe00b809f015e1fb424986c90a3a16342ea409f802e0284057846d013e1c3c544839b0db1028600b80af008e042c0ac80a109aa02fc249871b01e22374298871281e3028426a8aae817f028426a804702b21fb400b80af00de00a400c85c50d6613045b2848508d60e44364842d022a1754094829b028902860238159002e02bc3878489008e056400b870f037e0ddc057846d01e200f401480190e36027c1ca870b028e18a42a980bf0142170c20485f3098d02fe2d585af14fa1c52050c017015e011c0ac871b08da00f403885c30da2384c38e85d90a9a14642848714813f011c085893a813b17dc2ec4017807a011c057853d002e0274050837702ae045c1eb804308da03c4038806d013e336c67f80df017d027e021809500da069466e8ce510160a54201836b03de07140e58ccf19be027c33a850d0749027e0128f01013e067440241ef80c606940218095010a03c403680251d7e17b41728f0119be027c0ce88050ec1069602180f106d10286302815701e201c403680f3194e325c64d808b0806028464f409d815e027400b40a1852a057204ec3e5022d005e29e80af02ae011c078803d019201b404e83c7037e005c20c83d707d60ea465181a703de0692025c5890b0611aa00bc15707f60f1c0148ec901e2135426f849101420d9c02580170f8e16945b486dc802f06fc03683d707d6005c05d840903e232aa00bc07100da018c1fc8cf7002e327a1fcc1bf01e201c403680e703e2326c1fc8caa814306fc038806d19f63444695829501ce1024358409d807a02bc29e83fb02ae011c07880d500e201b403180270142339467f8d271a2a06fc1b3804b01ce17b478084ff0c3207dc6858cf304d609cc140809d194d05760df8434814300f41b584030c0a02bc29e83fb02ae011c06480a102ba17ec20c415d8c0a055c03684e109be12440ae81bf039a33a20aec15d0baa0dac20185770bf70f5c1d4807100da018c67d8ce1002e328a2bbc07100da2da42bb8cfa82bb01b42e785a516c610043e340a1880603c4038806d02ba137c0508b73169a2d545ad83f9839a17ea0aec0c908321bf41fc806d02ba1752302c0d501a63c6c00943fb80da00a404583fb1d920a921fdc605011601b430383f907d60fec5b585d48c0f032403684190dde124405086f106f22d8a302c08500da0ea465145ed8c42051a0f6c2e30d1105761d48b62822f03240148019083212441c840f38fda07b205fc15d0d4a100c1b586090c0a181c76180bf0bda045c07983c48537011c078829a8be7108c2f9419f834e067c6b0453d876200f2057c03d076202ba1cdc5e109b50826069806f005200642318209072214f426940af815e0eb401e420980de118c5a584c10d661a7c237847510010516085806d0ec206c437a40af808e03c401e810b00de01b40a28ce702fa06fc30d839b08061c540a38d3504121884057870b1e0234a41bc804b0e1205741f58ca88c3705140368047021601bc0be86ed19ce06fc038806d1a0203c468b85fb852a10d607386b084671784337414580da011c0ac8ce6802f010c04280f1037e057406f86090c0a3b0c00b85f1046605121b4c1bf02ba07be335860883db1fec06483f70832065e28e85d4825300a400c83fd03dd045e0e68146815f00a400c83e51c3e14f41c8403d83da375c02381ed0252034c012803d033a02bc0c98b40815f011c09481ed007a06740858b3d00e237540cb86011d760a5407280c9003202bc139832d057900f60378db301e2042c59e80711baa065c2fd861b1e02039401e8117086a0da41db8dda86d300a400c839107ae0fdc04f8d668537038c01e866883df11141c841ed83da06fc03781c31b862f34094804702c601b414f810b03de389c26f84dd053605f438281b90de907be037816301c600f4064841907ae0edc6de807707ee17ec6ab8f0102b907b6094804702c6038c01e80d3019200940f784190dfa0f5c1b486270c761b5c25f84b107e606545a083b701aa034c0378d751b7a37440ae80f103da18246ff8ec30dc118ee085806f0b4a17443f68bcd18de2e4c0dc80f1034e1a941be872e8c4f032437e841907ee0fe436b83b5876e31ba1b4c0c9083204a4023807106d235c41fb83b71bd50da603780711b7203c4064841907ae00f40ae86091d8618720f7c129008e058c071803d06d207ba050c4e101410da6339863a83df1354094804702c6038c0f7829b81a60674012804702520a6c5a08195095a069c1b487fb076e35d21b4cb930dad0a6e0cf819d00da0a7c06980c9004a006405884b707ee0a6c0ca836918de02821b4c0c9003202c41f584b700da0a7c1da83690b1231f426f844c86d3032400c80b1096e028214dc06d053e2f94050412980da0a7c023806f16ce331c07881291a5e338c0ac81bf028e3b0c31d836909c2189c06f829a8c4f138426a806d00de331c0df815916ce0a7c0f781a705350da6036806f198e011c67181bf01e205640a386271d7618840368ce30192106420f857306d21aa4021804b194a0fdc69246a987ae3c04036815d194a032400c80af04e601c40368cfd1a260a5407382be82bb069c0ae436987ae))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c2d047338e662a74555846f15711cce399847508e22a521efc06b07bd1e7619e833b140d03f60a9879c81f703ec07e85a0916b12f40dc48b3897e1d4a456c4b308991f9e26187e6913f02940da486f8866114a425c98506822642419c4b90ba920c6419847508f220c2419c953090220ca417c5bb0a2d1b1e23386c708c11f1e3e389f68a6f139429b48198a4a2cea40ac3291239202e1bf880a812b042c04a480b86fa2b5a401c37f06fa2b5204ac09503711f1e29789ca8b5f16ec2d080bf89de02fa278c4f10f8d16161c0834681e716ec07942238b5a16ba10ac215044600da1f0c09507c108261bf858504112006194898a8ff714c454a46b784460b822eec48503510f761ee85dc8d2312fc3484565865e25da27cc37709f114e62b284e50a71178e2f186b68fef0cbc4ab47f3877a0f6a3f8c05702711fbe70b85c28fdb11f457147eb88ee2702116c12b045a0b823f3c37908de1f5671f80a08bb315442da85d88f8f08fc28d43c189d20f023e1c53f16b91ec629f83c28f4701541284789844e0f0a39dc73b0e5d1dd6238847508f221aa3b0c5b50bb51cf6197895c8e7711cc23b8af88e671ccc55345778aee272c4f0846f13b115de39d857708f626f239dc9c108ea2752399c47b15211cbe443887308de21f2273c4e70a9e14e2387c4bd0e1d1c7e29989c48e3b023c04681b68e370db41e74719865e25fa38ace490bb11c4e2de824509d2145a387c425090a0d6224fc17f093d0f361b683cc8c5f109431746918a821a42385c54d0af118be242862e8c3f187c49046ed8b761682374c53f06e51b962ad86e51d0a1ffa371c6e306520cc437646e38dc61ba22f7c5ef07991c2619789728e0b0ca4197894e8dfb103c17a46bb821e212a2c2c5850d751bd6198889e8c3f0ccc459438b878612941c58a16891b123430f46f1885a28aa370c4e90b7a1b82377c32911611bb6197889a8dd3225c19588aa8dcb139c2ad85368dc70cb4199891880b3016405846e1848a146a36bc531134d16162c2844086e70dcc1b683d48bdf0dcc2f746c984420a222f7c36d0bdd1b064be86068d7b094418882b68d530c9c456462b8a5a14c44e446278c56189a290c6a90a411ace25d838914091aa61948323146d1a9600b87b08d3f00cc748467381ae25d2304c3230c1119be0198021027119ae19089968bf7266419089ac8bef17dc19185fa8cd30c8c51e464186522af2163c2c705b118ee08886948c6716d419e85da8c5f16e4230457f8b36163c230419583a203fc0ca443d8afe10f2315c3310652239a313c8b7065a26da24cc499084611c4506462389d2188a312c5b30aae1762311c5b70a29186e0898111105d126621184988c3310c40a8879c8c27044c08888288c23393c220460986522922303ca851365181602e828e8bf70ca451d45f7932a0c844d445af8dc6170a2a9c5af0aa515962b286e90bb517ce2ab87fe8bdf08841df45ed86522a722d5c221051d14f62d5853c8bd7087c14745c58646232a2d7c3310646233a2d5c32906620c8c461453d8a7a0cb419088a88aef11bc23889ca8aa7267c19388b48a7b22ac19389908a43269c19089928a3f12e4534449d8b6a127228ec1c70bd51386070864089ab24d449544c7890e1c7a254c1cd0f451286076862e888f0ec422341c983921842244c5a714890e8e20583a2886b148c3fb43fb853a18aa0ccc0e70c49048e035862281ab037430940d3810e022c5f48be701122f7474f8bdb1e9a2fbc2ca858d024500a62e48199006639e474881d30025009e01380d504e200940698e551cae01bc03681f503ce03d414f80290b923a4415284030e7a01c41338295038a004c448831d06a9041e0ea810687f3143c00241238a1e147c09143e786520c8c3c443df9406000400787c2878f03dc00e8033072a0e9e5a583928737057c39d436986ce0e820b7c27502dd001600285ee85e3076c26942bb86460c8441d429b87be0c8419388da84130dfc3ea419f833e20646e641f1896a113a0f7c52f0a5214cc59941a590e6149c437419793862b7408988ec828b1484297852d160904a657f87f115f5041e08384a0822f07dc1508234822b109c22940f38b42198c05fc4f1006d02be10284a8813f0bc43e0408581fe3c4a031c4b90df1011e07b82ed0dc9010e0fe8246807b143c5374017808e00f400b8043076201bc03681f502162d1c66583a7198a1fec0cb8208808701bc0368017007a010c1d88cbc808700f41d880af01921064023801700de01b405f8c93008602140388cbf168e02bc0fa803d01aa018c01383d70dfa027c25883e7022a332465d84030c6609c45ac409f80da01bc5a3809e81e312fc0dc40bf802e00f4036806f03ea03cc59340af807a0ec4037806d002e07d401e8b470dba1fec5ab409f83ea175200bc53d002d006625d8346802f027c023803d00da005c0ac82ba802f027c00b80af008e02fc00c84930d6603c42608b208033042c06980c900da009400c8425068e12f425d84af0dea0654058876081e32db437e871507aa149438940bf802e02bc05f84890e3502fe00b809f0e310286211843a813f02bc01e80470142027c3fd815b017e11140788814817f03c43f6802900320e541c886c9165e02fa078c06d046d02fe038806d017e143466d40bf8fde043c399409f815e) (q (ReplayFast.packedGroup 6 0x1f2c2918adf09c6133c59d88a0829b053421b418383061e3a0a6cb3d0b4a160c2d385cf0b12119c0a7814d1106105420788a1071e0c445198bfb0af2314415786ab184e3184286835d1421126e0cb80a708da160c2d385cf0b5216245a5849b10ce105423385790d560d8c290449b8b4a169c15cc47516c1065e05385a50b46169c0cb83ad07720ecc24d82b90e5d126e5b3846d08e3160c2c4817108cd10de2d285a70573103c1c78c6e832f168c2d385a915c6272c0888873062217b2053c10b0b4616a45ab8197086e10e42388b071396044c479849b083e17442d285a30b4e0c440dc8733014a029c4a7838f0572314224dc5a30b52272c3ca80eb08360fac1fb88b30e7911c60cb8437021616942d185a908de11c44f48b2b022624243ca80eb08360fac1fb88b30e1111c621b810b0b4616a429789f7165a044c489879501d6106c1f583f711661c6221bc5a50b46169c58e41978b4a169c0cb8b590a6214cc58a419788da042c2d285a70b5210dc23a847109362bc40cb89c30f2a03ac20d83eb07ee22cc3fb449b967a042c2e885870b5218ac2968435022623c457b87dd09c61e545218b090982133c26680eb02fe0364577849b0486175c41786eb0a9a2ca25abc5a516ae2d9423a847910e214b44364b658b4a169c5ac8b61890214c443d4b598b4a169c56e852d15c12d5e2d285a30b4e2d645ab8b1d962e2c742978ae296af04445ab4b598b4a168c44588950a5e21ca5abc5a30b52212423b89ca96ab23e408888b69697042c2e885a70b521c743864b3d8b06162403784669677159c2bc4a338b0e160c51988a08d9b169c366469b803e1a6a599c2210a8e1292328c35d052e1942555caab06712c962d385c916492cbe2618b28915f12f44574b27932a0db40094b21927612d42418b1380be0d62582c54507852b1e25e8346948717440d944f18b7613c4553803694232b1c521834114210fe620583f895f70aac1384ad795ae353257ccd511b0e06846ca4ad79b2206846c1464983f6102c3244ad5856215ba184c5a706112abe69884971a592aae77882bc92c3032c20d401d803a25824b2c3231279258e6bd815f195905ae0fc827502d5066e6a38d41033635124b0c0330725257e0ec84d2928b014409c491d8f760e7c40ac00f0c7f005431f42eb80ce01a417546f58a860a22079c81512ca258c40a896512c224744a8853112be03cc37a48158626251440a896192c20c3c4b2496195562584295895095572abc5554ad1821e1102557c2250f86258e4b1853312a12aae4af853112a12a9e277851a91bf09141aa48af9c220d622e2c8df060e171445740a386d6100c035808b038a185c78380c512d23c041e28b7f0306028a544c0651d652a16076806d03b6036253ec40306d60e720a5c1cd02950456257811494eb039403d4949897a2522537c5430af129a6058828e9497081c13848b3815a22ca511c4ad144521be259886e8437151c10d414180ce0502522c0671d7d012612e80488c93143c324803c9477103c1e74a0d8a7e129249ac4c31c8123ae052828e919703342b7469d81ae15ba08cc5a50a7e04647118225094a0c3417d859b0b2a16742c7883305c21a7408e86c68803023404984008c73111c31c47ed82a2119a3c4c5910b26042208cc0f3097e14fc2d28e370baa0f541fb802681e714fc2d280f304422d7408c84a48dd313ac1c283d485ab0f0c25284eb072103ce29f85a501e612f43c486e915860b5447587ec916b0ca43df47ed804e20ca16ac0f30b4a14fc25e82d48fa714fc2bc46e98fa614fc2d288cb10661ba476447d38a7e24d23c4c53f071a1e22388c71108f611fc38347118e2212043e9466d824a22d2079c53f01e62b0c2d283d502331654419893481e703cc3368e33023228ec3ca45138a26168208cc0f30a7e19b425c85a502310dbe0ed835081e714fc07985a505ab106406580eb141903ce29f80f30dc224d2079c53f0b9a38cc1b785a5083224d406380c916ba089c10b82d501e513b61c687ec843713b410d84a4947b06e40da80f90f6d28ee02f813892fb25f45694a3584e210be0668418823320cc3ca81b50b9204644cb8a1886eb10bc1ba4a338ace145250bc1b9036a047450b4a2b8642245a511c4cd0279286617a8012942f023c01b49ad812626b2509c337131d21be0c8886e941b175451981b4940f032c20c4935883224d42bc4a05926a1062501c06107a926ce0e880ff02a9265e0e9834e804f009c0da81b9011e265c07c8f1f00be004c4d6c36d006d254e4a98a5308ea29924a9c47112a524a61928323125126a64d48ccb02c636d24d4c15902b6339a0c4cddd1a5237ec6d181891ba5269e27e8362932f00d40188ea1132b3b2400948eb881e23aa4beca8f066e28d24bac4b3086606444b7c3cf08a11e7650c8a1d08e2288a174c5ad05d2391a39dc79d0e75257619d89fc92a711ec52742cf894a167427584ed05c2047401b42cd859a0b3c01b47ed870a1fb2495c2d1125519b602d866c929f25744b7846f12cd24d60668570915b10b4456492b85a600da465c8330af2394c00948679196219c23f8ada919711e4238886a8fdf16b43f7409d8b5a02723fec0690ff91fb609788ca8e7729241a08a148e5f1cec39787ed1625233e52583231371232e50982e1059a00da461c5bf0862) (ReplayFast.packedGroup 6 0x1eac12c809b01be14fc181824f016e0f0a04bc045018a1d5c1268249012d037e0518817103a0344048856d103e153c6fb850d1bd1028e04186e10089026e684850d19e9020e074808281332d0456b4097811a02440d08097193209d464f409784f209f46764083812602340418091011e179c04c80970de61e0c40e87bf11061eac0b0833719ae34146508d1d1a1e330c12e825904be0384201836b038a03d405183d304ae0ef40c0809b0315025e02280990bce034401680970282091c3dc878b02c2143406f8cf8812f011404c80d1028215c404b87d30305025e0688571005a091c04b8718830703442b8881110361e044068551067a348a0a0c0d10c46050429f856e82c302440478d090afa336204bc50d012d050627485b70a3609245ae40c5811a024436d4045808a0266062809881d303440678140813303a404c41418bce0d2a04cc5e70131048e6a084f71a9503a6063801b062a0ada062c305018a0bf43df40c5860a0c843d54099917a1eaa022c099008a031418287ca81bf02440478cf5063e3342062c305102d02660228161012e14342f387b906421e7a04bc0d1005a091c0678091011e33d4668835519f2179c18f878b0ef60cf43d7404581a2033c02280970b7a0d5204bc099018a025c09f88a30a36011406880cf11bd026602280d1019e024c047809901be0d0a04cc0450246026439685c9019e031c049808f01d212c420e80d1019e02441aa835106021d7440487f50fd220743d5875706fe0964683412381a2033c049808f095a114406fc5910b36237c28d40998e5a00bc00d8394812f141c0b08093011a00bc00d80970132324c66480c5092a1cb406f83951989037e1b5840307520f641e8839e818b026406784d301be16ec06284df1012050409140c5884a120c2334099819e00bc00d845d08b6026426980df10121fe4062814102460e4c1ac4141881e1baa091c7f510120584017801b072e1fa41bf87df075a34a2062c4b7096a060c40e4099818e024c0478a230f6a106204bc097008a03440678e92812f141c0b08093011e32ec6668cc9092e10241b58b4f012633240468c93005e006c062404582c201ac049808d010600bc00d8091011e01141828883032e05040e780991976324c6608ccd1992125c204836b012e0f14062c3d707b20e4c6624097853a125c18f86850d06031432981810c2e07240c6809700220fea06fc0cf0ad6134a04cc3051106065c0e5850700d6024c04680830122026469b8cab1a1a100c14e81231dc63bac06f8ce88247024c69b836b08060e9204cc1cb0a0e024c017801b0122102404c8d0b053a048c1d283671a4e18bc1ca412381260234653840900d6020c7718eeb01c2345204cc507011a023c09186751d62061c04c8c95063e03d40e44187824619e428282030812072c048808f19a603d424b8563030e0d0426540998a0e048c7718409039601ac041808f053a026477580e119a9065e2838093011a020c048808f1942347466b8d050282330c04c8d20828316dc0a084df0b8d0506049802f132a033c063808f01d2134c25884188133071407a836b0806125c2548123079219d433c8eb1068a080c0e4818b078a051c12e825f0132026c0a040458a0e05840498091104201143d582450ea61efc19d8d1d1a0a33e4201836b032e07ca022c8210a0e05843c187530f7e0cf402283290ef101160498d1d06d6100c0488d05011a328416b83a50cea19ec2808e8903e633e41248cef09aa01140fc820e8eff22d43a9c2fd0bcd1cf63cd87a70a5e1e3a37dc76d0ee614bc3b141878122023c6698d0d0246061c0e446eb903e14bc3ef41a1993a33ac13f8d0283071fd44048093005e006c3f4839706fe0ef46934161830605840d0881c8afb0c7c68d41a1812234240498d2d0a6a34cc40480d10e7a15bc20787e90f5a1f7c1bd8d2482c30244684808d06260c541878305034209240b08d13050e33c413a86fa8343141c0478cd90122342406880cf003600b467e81fb03e6190c4b4857d19e208bc13981a08afb024468481fb011e33640468ca501a2033c13e81a187f62d4a0b0c0cf00560c1418a8155198e0c3c0488d09011a0924689828719e209d43a684f702c234920c1c0cf00561bac3e581830342149418a830f060a0554663870702c3338c015801b02b205846598e5d1a5d068606880cf005600b41898315060a0554123877f198e15f467e4183811a32940498d2d003602440168d2507b21f240c184f719e20c3c11789790ea5060e0c187d90a4a14a44034183812602346528d2d1a4a0f643e4808f19b2150420084b1097e060c29287310342338a0c1c08f19b21f3c0c1872a8f931f9429287c88f97202429287de8f5b00bc00d87e9072e0ef439687f88e7b202414f80cf012600bc00d808f0e7a03a426984b10e5a1fa41cb87f506fe349239ec08f19b2024c55787f9085a0d0a38ccd330a1633f2375c81701a2033c015802d060a091c3c08cfd06260c540aa8cc70afb0b945a9438b8a8a0e2a27cc4210afa13e456345ed8a8a0f522ebc04f051d126e2a389008873087414440d59ca2035221bc837109a044c41241979db60e920a6c3f70f59029e05381970b52168c2d385770646254a053c0a7029a0eb41d98436829b126c0cb80a708da2cf42e885a50b4e173c0a6843915ba))) (q (q (ReplayFast.packedGroup 6 0x3522072c39b1a7d038e69f834b01ca06ec0af80e31a76075c0e881d90492352469e8d531a82351c14b8087007e35341d884091511083e0738d3e81cb093410780e512d6051e0dd81d703a634ec3a7814681cb17e41a58d4701ca0d44791436986d2352a1b5c3451a750d9e2058d4c86a30ec46a6434b849a32421a2c15f1a7d083e1078d3e868703946a3420f81ae351c05ccc911a920d7414b80e304923504555827304ea11546a240438762030c05c829106d6083c28380431a8200fc581807a841f02e43d2803f041d08ee0e5806705ca0d0c77581dd181a004411d434380160034327430181da324217cc15702be055469d42bf852609d433b8aaa841f09246a0420380da190c32389690a02080c0a4814705ca000c3a78d49049e074c3b78d411a8a083c6a342bb875e137c6a8429d833a064a0e0c1c1052e17c213dc2951a8d09de33186a2812710240498d5284bf09d415f425d811209da12ccd4b04af0f9438d40938806353c0498a84813f05c40b98c91075e354203ccd3f037606f40e08d3d1a9226cc03c8d43055a1a1a03cc09f1a8a35344d98171192205cc6a883af02ae01e46aa82b106a901e632483a3000e01e211ec50f06ce102c1d2420f83f209d4107832316fd073e05281b88167150405941c98e5e219c3ba848108f621e20d0c8cf06420fc20cfc42508d5065e4a68321127d06362a18438831704e4192832b1321061e5178abf066e29ea0bbc177141e0d045204177867a0cec50041658e7625f20b0c0e30479054e06f887e8277054c2df846482730ca41978323126103ce15d884f065220e2074c05f02750386070850b0a1a320a070cc350a1230aa06fc61b0d7622e206ec35506c5033e19e895c813716e404d40c5865a0c84462403b86560cb444e403595320c8452b402d806a0e52011c023061a033c016803b0b8204643a980c50dc5033e01d80cf0a6203743a2832f01be00ec06785310f6603843b140df81ba0c841958740814704bc05140dd8eba00b2067c0cf0eda00b43ae832f0e99033e3cd802d031a0c943a6402d805a033c06280df0ea9033e062803b0a66033c192878e819f00ec2998744814712f438e4097812e0cc40c34097819e1c8a016c02d007614c42998806805b00ec3ee852d0fb1008e0168023007622ec3d3402d805a008c0b28160805b02340478097036200b411587c4812f00b40118165012e1dcc11583250ea9025e193802d02ca00ec046802b0036023c2998527012e04d409c88c10456028c5ae83250ea1028e112802c812f1d8c097872a805b008c01d873d012e14b401683270e7100b6011802d0e7a023404780a2812f008c016873d011a023c04b8731014723040c5832501b9025e01183270e7900b601181650df5008e0bb8023032e06341908740804705dc011830706561ef2011c097003602340168023005e05dc50b84bf011e06c409780a3021600ec07980e9064a03cc04b81770076065c046808f0362042c051812f003600b4011802f142e12fc19080e8832f06340e440e9803600bc1cb809301221e4c38087970f221e6c23c837f04120ef46f9820b04f603a43a040f3812e006c046802d004600bc0bb8a17097e12e404781b1025e028c085803b01e61e4c3cb87990f220ef424c87ae81e7025c00d808d005a008c0178177142e12fc11584b9011e06c409780a3021600ec192874901e61d2c3a383bd09321d620bbc65d012f059404b87230eba033e199873e812f05dc05180e1033e065c17d80a301a2033c1a58855012e1ebc05180d1019e0d2c3be8854832f05dc0518197033f038439487850f1606340e482590f7905de0bb81a1031a07240cf83250e4907261838742834305dc0cf819786421c920c6c08d0122150c42c418b811a024442c417783160594015801b02661da439187650ee20ef40bb418b82ca00ec2e0808d0056006c047840f0a82065c37f872302661dac23f818d03421db40c584928343059401d85310ec5067e199832711921d020cbc1970e560c9c3c741978076103c38885c10a5614c40cb8731064e1e6a0cbc541081e0234015801b011e062c09a8493031a060c39b418d833e2be20c1c2250f850596198816482ef024c046808f02ee06346e581a71abd05960b2808d011e060c0d8819683070b5c015801b0305065e197875d0e410636049808d011e05dc6c24187865e1c820b2c03b02ca14cc0c383310e55062e25d83870801061e16b865c83071974099416585ae0cc432e873882c300ec3b985330ec505062a385aa81d3023404886b481c30be42f340df864a1e9a06ec03b0eaa14b43a640a38e5a008c046802f0056006c0168135027212cc50b409b890a171a04cc27d04f2366a022c5491c3500ee01d830f0089020e2c9859d0a29011601d88c911fa1eaa01dc04500761dfc3bc403b80760c1418a865d019e00ac0aa808d0036023c099808300e602640ad81631b5502664b18d7c812f0cec19e877a8077123432e801b005604cc067803b0e1a025c1828154812f1214039809702ca26a204bc08d011e020e37b809907621c1a01dc01b005604cc049808d011e020c04c817700760cc437f403b86260ec43d980d1011a00b40ef8d3f01ba00ec18287a50a0e14341238d8881071c8c18983290e5101160418305008a031405180830122207440b8757012e) (ReplayFast.packedGroup 6 0x3341248d4101b602ec1778319057e351205cc03f01b601ea045c50704ae0da2034c41b096e107a01ec02301b100c610282ad04e100ae69f8c911a8e00c46a1803d192200ac05c403d9a7e32440188d43017600ac2ef4031805602ec30a8ac105c60d546a4402b855e0ac46a18ac11a9100960198d4d007a34f401284090806354c6a784a31d2100960348d3b01c603bc012802b0176022c01880d901da34fc6a38c9102be0572045c1011a8635340348d3b01c6022c08b80d71aaa143c11d8d49055235140f9864b0cfa101c11e8d4f1c3e352a06bc1011a8601a469d80e301de0ac41558d491a8a072c1728860811704046a180d71aa600f469e80691a76038c07784a31a9e022c08b81031aaa0ac46a481cb0309040e08b803d1a7a035c6a984a31a9e12540808d431a9a01a469d80e30a1e08ec1e48d490a6a0aa46a2410182020a9c6a2808901c6351c10780691a76019c1568d4903963bac76180ef1a7e18741a54101828e01a469d8025005602ec69f80d9037e03b4648815f01ae354c01e8d3d1a9a01a469d80e301de1ac41ef808b0756353c6a584a31c3d035e0808d4d01de01a469d814b0c5219f406b8d43039a038c0818d47073a083c00781dc8203035c6a180691a7607346a680e305c6351c107824d0492040c6488d41007e01ec3018101151219f42838b44820709341d88c9081af040c6a340318062022406b410380d234ec0e68d4d01ff0fa469f40938a1e020e3dd8815074900f60348d3b0106350c04982e51a920b8c6a3803d0375024e6a3803d0106350c6a680691a7603fc6a481030126324430a8d3e8207351c10781c681ff00f40418d4300d234ec012802b017603640768c91158234fa01ec20f007a35540418d4300d234ec0e28d4d01c603bc01982b1055635246a282e5063e03fc08181c6807b020c6a180691a7607146a680e30a1e102c01e8d47041e05fc17281811a9100f60a38d4d0816020c6a1850f00d234ec0e2808700ce038c2b086171d1219f401e417f9a9a102c0348d3b038a038c04380831a86143c31a40838106045e1078d46810705fc041811700d234ec0e280871a9a038c0c78d55049a32442848558831f021c0348d3b038a038c0bf8083022e03bc01882af063a091a08bcd4d00d200c42058d55055e091c169818e8107020c156814700d234ec0e28d4d01de009401580bb01b234fc08b80ed0bf232444b58e64838f01a469d8087038a03bc07181dc810705fc0348d3b004a00ac05d8083055e03640768d3f1a8e324405cc15f0171020e3c480830a2a166c08441bb81760d520d8c1bf1a7d063e218810883030aa46a38d45041e0972091c24d1a85040607183191a8a022454440ff8c6230340fd807985ca08d2034cd4d00f204046aa82af1a8601a41558d4503f6038c286826480d301e40808d55055e350c03480ff1a7a0ac46a482ab1a8a0c7c6a3820f0246021c07180ef0066190c6068eb102063baa080cd471a9a06046a181011922019407f8d3d00f20ab46a4820f0246021c071840b0ac23aec0c7410181fe34f403c81811a860ab46a482a71a8a0c7c6a48d3f06ba083c0b5824b1a8100f6080803c83030d9c034820f024601e407f8d3d010e038c2b08ebb1d1206046a4818f9a7e15d40cc4181855235140fd803d1a99048e07f8d3d037a34fa080c015074901e605d80791a9205441aa4079836206040a380ff1a7a01e46a180310202141c6a680d7038e038c0778033063e0974081c18f080612547488d4e820300cc091814701fe34f404380e3038e01e46a180690202040c0158025017603640dd85610ca603bc01882711a8a07ec28e833307f506ee0dd8d53080a203c6a741bb96f62de46a681bb0806353a0ddc56d082623dc22f85a08363048c07180791a86051c32d8647006234fc6a3835d058615cc2b6850703e6035a0a3c025005602ec4974123804a00ac05d892f1aaa03fc69e81c700f2350c034808701c60d9c7758ee31a9a143c31f83a480f30bcc03c8d4c81af09c46a24079804a00ac05d80d9060200ac01280bb01b2036c08181010062091c07f8d3d01c62de45bd80d71aaa102c2838087076201e42fe411781da34fc648815f01cb0ec479140e3852200c41388d450526351a06bc5110a2502ee6a380bb1922038c6a180cb01ca107c4b084b701ae048c0a38d49049e05c46a08d3b05ca045a0a3c1db02f6138a091c15701c6350c14a81bb019605c41018d3a81af032c0718d43052a02ec64880d7016e0adc0298123003e00e46a081f7028e09943218501042209cc13a826b1a89051e2868d4c81cb02ec6488d3f01ce038c6a1829500d206ec2b9824f028e039405b81230f621f5c43681b10cb2195460681d10be106c669f80e701c6350c14a8199058635240ef81d3036223b2072c0e31a8602ec648824f1a8207dc69f80e7052a01a40dd80cb02ae05c469d80e50cb206646a481d31a7a021c775820303a307446a640e581c6350c14a8ec3181a08d41728d4903a603920a3c0bb1922051c05b817b1aa20eb46a641479a960ea46a640bb868602ec0718d430376353428683b1123a0a846a481d7028e39ec79141d783ae0daa072cd3d0e9e182a05dc0bb01ca354c2048d4c81cb038c6a181bb03b2076c69d80e51a91074606180e31a86143420482391aa607640ed8d3b05ca)) (q (ReplayFast.packedGroup 6 0x71611087b102a70524147413b899e04ea06fc0df02a623ec08689da8213054408441c3952614c455640e99c6603a20ddc425050506c6484852f1225044e0898b55021e04344ec411390fa20b40898848834f0cf419d89828337284c4d2418f8c561f1a0c5cabb064229da0c3c2210785061655d832913cd05de0bb81868303290419688cc82ff164c2c585990b3e292a0b8c59d0b2616642cf82071d3e2bec28b416f86462772093c5a71561046e08d8127006d00962dd802482d709cc0c54161897616120aec5bb154d05562578980829b1094590414b8b1a165428d8568829303ac0a6414783fe28d20a2c543051d04a602e8e44824705d4250411780ba00dc09987b7045e0e1445741038b922a0a060c0c10c0d0406242804681ff150c36640e5833a154a060c0c1138d035e05284188193130c3e840c181ae0324060852b01c903be537854d0e2903b6248894881cb002c4f640e380220e4a06dc4b909c5035e18989f4819314c44f240c38906138a060c923064a267a05ec5470d9102ee0898440805b0184016822e817312ec1ac40b3889201c204fc4e90dd9024e191891a808f10940d4835900be0e4c019837106da118423381d902da3c4c0aa804700261222045c323127d0226164858081070ac40ed8e8f0105021e4fb83231515020e158836e80f7043408888da80f301e444d8321113101e619582c080ef0ccc193893e80e3017c337839480df270c036c9bb06fe26f2032c12b023a02fa024c05f0d4d010e19b8341153d01060da8057036500fe2a18b24807b015c0584003800607bc01e85310a562cc201ec1ef166a13d40f788188073150c059402b8a8617aa00cc389003100962778514802b1524147401180660084099400f83aa0d3a006c547077d002e2a3822116b9001e1f783cc800b069c3284003825210d40a28b068003002c17180031a86001c69d8049192234fc0af80010186001406d8d47052635146a683190086141c6a7878704b1002e0018d43000e34ec0248c911a7e057c000800501b6009405d8d4705260a5c6a28d491a9a08141d88f23001617e42648d3c80172014134834f0966073a001c27b000300046a680071a760124205802a8003001c69d804919220d1400880011a86002c6a380071a76001406d80491922019412a80390006010401f8a451a963504171803c8017022474f8d448003001c69d804919220d140038d3b000a036c0248c911a8e002c1ab80010bfe18042818ebb1a7e0af40df833302c1000600280db0092324403b80110002003a005c00b000e34ec00681b1001d00460038b48801f351c0038d3b00921ff4648400d800e34ec00280db009232440448087017a351469e81ed1cf9002e6a3800501b601246488065000e34ec6a481cb00163bac6068ec3001a350c172807900221552006c00f000e34ec6a481cb00923244032800501b6002c2f885f9001a352c00a8039007e350401ec1fd000a03340648049192200941238507135a353c3168d4c802b003c0038d3b1a92072c0248c9100ca001406d800b004a02ec0368254801b012464880410029002e0078d49000e34ec000800d0016350400a85f91d6e01e41248d42802b001406d80491922009405d806d00ed002e69f80491922002c0038d3b000a036c0af8670801f35246a3800f010e34f400582e3000e34ec0248c91004a02ec69f835d053a195a007c2e3000e34ec0e5800501b6012464880650be23bac31b8ec3000e34ec0e580491922009405d8d3f1a8e19341ae8d3d053a0582003cd4d1a8e00f46a18295000e17e474d8eb7001e143413280150741003e00385f91a8e00f46a18295009232441d78d510a1a116c0078d52800f0124648800501b6009405d800702aa055c04f8f22800f01246488d47007a350c00280db0192031c0128b7b16f216fc0378d5308ba116c6a883af017201ec7918d410082001c10082771a9501be14a840901c6001406d8070807b009405d803d05e6055201ecd4d02ae001406d8049192200f42fc80e4807b055c6a3800501b601246488e9b013e092453e8d411a9e0ce404580d6801f102474d800501b601246488065074a003c07185f0800f009405d815705da0552002cd4d000a03040034005807a350c2868d47052a0124648820f000a0ebc6a8800700de34ec22d80e31aa501be0d88007812601bc04184030812353c0038d528107351c01e80ff1a8501c62868082800f012464880bb1d8a001c1d582bb00e1001e6a3803d1a860a540248c91041e0fe46aa82ab0a1a35140f9864b1d6e19f42fc83a1000e29d2015c02b1aa9024e6a3803d1a860a5410780ed1aaa102c04940ed9a76012401540719a960f9420c403d807a0a9c6a282af1aaa351c1078049192215d41248d4104c603b429a86591a9e17a412b87a11a9500f603880bb007903b6149825e80d3106c034846880db0be469f40499a8e093c0248d55004601b407680bb01b2350409185750522083c69f850b03ee09943478c0d04ea19646a2819905523522024c02300da03b405d80d9041e34fc01282af05560ac46a18d451a920d741278d41033605ac02482e305ca34ec0b8815481c7070c69f40d7849235043008ebb01ae35240778d3b05e6038a077c5f901ae35241248d410c023aec4b581cb01c60b8c0a440e3863235140b78d3e81af) (ReplayFast.packedGroup 6 0x273429889ea84471fec559420395ca14c458c41ff911a14c443a41f1953e14c455f40db85fa036c29685310b822a6c190825c83d30cc4486415982b20ca40e6c321134105665238323136904f6090803681db03b44588323119904964f58117864629ea06dc2fb022e036c4f3411785f614cc2e0823d04b9041e37788e081df0cb419889ae81db0c9c198899a81b70c8c53b40cf93c603161988904818723bc19889c48083150c3668f371cc202d47578041056e068c05682f50c1d01be01c8a5d00860c1c1354043852200e601c8043064e01ba01cc03900862314183825e812b120c0dd4089896a030a037c331060e264a021c0c50073010c067803900de0224236809508fe036c076812512920ce42cb812681db12f423f846d035204bc19d40db9c76214204aca53020e12f43ed408983fe391c3688e13012a03b41a080db022e24d40448203007e024a044c3411c8e1b447098935059219942d682e7046212743f784c10da6183425e812f01121724213803f064a0554093834712a20eec1bb83da8113153435c85ad15da13942ad808901de2baa08bc2c91c8e1b4433285ad06820b9c11887ef0a9a1b4c35c8af509ca156c0448af301de041e19189c081df04bc27c820b039e25b2076c1ff14a60c1c2d68263007e294426180ee812b27f404a803f064a24b204aca1d0b5a286c26186d480df00e40218247019e010c01c806f03fe03b4188809481b70d0472386d11c262bc449a8ae90b9212cc192829712ad02561a087ef05920ba409f849d0982391c36c85e10da2384c36982410926036c04a84b3097e041c49a84db15b221a4401815908810256249849d06821fbc2068e470da219942d882c905ce0a8c17481cd09820bac70983570ae6045c04a813d126a21a43e68325064607a44aa89bf1d7a150c62d8a26827b2b6c4358ae702b21a5208bc49306821fbc16482e9027e12742608e470db2178436984db020f16c457a84e50ab6022457984210b76119206dc34115e224d406d8ae881db010c01c806f03fe0d8c19a831114a6391c3688e13044624d426080db14a101be01c8043031e01ba06dc4b3012b0cdc09e406f944a1e7450e82230982130c50d84b3027a0c4419b40398086033c2f384b900de03b40ff818f012a11b406d840f082a07c419c811f09420d8c0ed81a304aa15e453782ad0072094408381170d360d6204ac2230982120c06d406f8086033c2f381ff012a0c44037846d01b610541b181a314de0c94418406f881e0c1c1258e470da60904306832300de26ec05089bf07b60eec36f409594aa293c04a847904ed025625c8e470da61834120840f149a0dfc1f18095088107fe52f8307064627320e8c0a303a1010e0678043047214841148599041d010e12b8293008607fc19085210e662a5424e84c109862a4c259813d061a0cda0ffc0cf069a12e411c852103fe17240b3c6fd0025010e067834d00860a4c0b3827b14a6088c26084c314a212cc09e8337061a148219bc4931366118a0b3c521097208e452c8543144e16342ca801303c60eec3728a570a363a7c0b3429394be0c8454f4283815a12fc0da425794160c844fe423594ba0c8419182831539071e0f084da831f0cd41b140cf819e0974191818f1385033e18380ce836f12fc0db40cf84ba095c11a4043819e282c0678043146d033e0e38337019e2892049c09304c508a611c80ff0189086621282ec842b0d1c10a842b085208a410c8036818b03141498a36855f033415782b704a10cee191883c867312f4227835f08520e4c119c05b037107f64cb836283e312f4097823303fa07c40308a3884c7098c49942918522297218fc125097a0d1c21f866d00b60e4a12ec25d14b90c761358a5c8603013c12842f983a606ca076c4bd01da049424884e3020e06ca177c9c301f70cc44764017802e03ea0eec01703b904a600b812883a3005c0e8411b802e046a08bc017022d02fe00b80be85db005c2d74065802e0192172c01713fd0b3e00b84f0859b005c16742c3802e26b2160c01705990afe00b84ec857b005c20842bb802e24aa155c0170715068e00b81a281b3005c06c4037802e00da154c8f30662272a01dc03b11ae0ccc4a142a7953a0cb4479429d953a0ca44e5429783fe08f2149c321064e235a148c32115390a0e18389ca84f7254c52e427786222142135c323139506de05688b3036e0eec24f42658652270a049c3250125098e197899284bf0c8c354425d94aa14b452d42598a9202b4146425786422a6c2968a9c84ab005c450424b864626f2123c311039108f619189c28477296c192895a847308e41928321128508e6499832b146d08d652a8321152d080e19189be82872b8c4058afe81730e0405c40178406005c1838142842b08541704233825e25b42cf844e82bf057c0ac8b42845f04bc56342158b3e0d1a108c5470d99083e10e896c802b02b400a420584660d82101c6a5002e0c843c641ff8a86289a0fec4bd06bd03ee2d380fb088604a20f9ce9f051107be03789d706f227420f6c32314fd077608d835a83b30c9c19188b683af032c20f41d591ca3854319407780ee234c19288a48133026400041d18b3e10a4215821512d9073e2c9859d0a2d0036110800c8397073c0e587eb13a9073e41e884108de20fa0e5c47d08e626f20e3c0cf14bd)))) (q (q (q (ReplayFast.packedGroup 6 0x5542a382210dd20f0c135837712ea2c8c1de85c30da618341f08140830b120471d888e82ab14cc29580170ac9054e1c3815481b3005c295853303d2031600b80c50a5614c42e081190309031606c80170189033e00b80350b82024c067815300de098c1108331024e151c0e14153819e062c0a941c58b8227142918119138500e608c80388317170408c8336830f09ec14441538126150c06780170186148c0e282ee819f005c299852b019e27bc19182d8818b150c06281870442054a062c52b0a620312067c0930a8614ac2988017019e062c4f1822103870054149828e8317170408c852b0a62005c0c2c32314e5033e00b80cf0126052e2a181c481270364049412791de149c478412585b2149c52b411b806a287c2938a2081bb2b7c2938ae081b3005c29582ad055d033e2958531019d005e00b800b01b101fe03f8418802f005c09280350b8201bc06e811b044a052a06ec12701b9052e01182bf0781049e183811b802e024a06ec0170075036600b83368083152436740178082002c06c8017045103661838533002e089a020c0170a6614c40c580170a6614c453b80170a6614c40c24017824a005c0208543004615e42b3841501ba036208ac3ad1a35037626780888083005c005804080ff03ac1454041802e010410e807e813b169c10c407f802e01042a1818d061a0752020c0170082150c2e08035024a01fc10f8213062e008c243824902ba046c08a407f85123a7c0ae8251062e05ec03f81750229010601a8017024a0274124803f0a8614c4011842502ba3a4406e80ff097a07c418f801304ee010458f40dd802e29bc2b38249024a0d5c2a18213049e087c138828b01d602c40e1812704da099c13781fb112218f204ec6f5028a03ac20c80ab1d3e1af200bc0dd013a049401a853f15861ba43e1802309d216ec49d80890fa6005c267856706aa2c9a06ec09d0f86089404e85c1052e0274092803509d2052c50387d30ace03720ddc425095e113422881bb09a21c9a04ec09d060e08f20f8c47b090214c471d8884824b049400581f103fe08e20f8c1ff03e208a6299822906420cac49e422992960c9452341ff860e07fa101c69d06a907fe04981f10a66089a0f8c125001604943e185c1023208940f88325064e0c8c44b41f183e2245c198889883e30ccc19788a8830b0c1c19189e6824b04940c280350b820cec037830d05d506160928339030a07fc10e833b160214cc59b854303e107fe01a85c100de0cec09283390b7600d429981ff145a087447286d10cca00d451685ad004629dc16483410fde0b9c2a68231039e145c170830700ca23420ffc185024a0ce42a1821d03e306340eac28f009e063e74f8250830b0c34092c185031e080c11481ff024a00d42988a250b62044423c85c305461b4c27b824115f9063e0c282b90b5a061419c80350b820cec72386d30482063c03785331112279c58a811106620a8c483820b002a2bf41bc8b0c831f07c42a1818f048e07544d74247865209520f8c03513160c8c500418f831e29ba0c2c18504520c4419481f0830b061419d8311048e099423a832913ad091e5548475152d061601a85c106760c44123806f0a660612123c33b06720c44174854303aa0cec1888255048d0ba601a82e883ab1c2c0ea42b985720cda19cc339060e00d42e08039013b14c44a380350b8200e4298832b01390cee01a85c10a6201ba19cc0350b8208f40374337806a0cd62e0803885d7120423a887a847b14c4175891f064a08f2175c323065e24da174c801141d02fe05f851685b329fc2958a5a834b0694438429381520b520f6c3830bd9052e1c385ec806b07b4149803505f6052c131c2d90a4e1c7a0f6c1ed0a66149c14980350296098a0aac4bd0a8a2374582811f02a907b60f6852b05260c8c52d41ed852607b4149814b00690b664f7852b13910abe490832513390ab619783231271089e1138925064a2682113c32f12c9052e2d2802309d20914389815d0296230c1818217055a15ba10bc227042e00da156c3c104960aba151c5c30da60904330843d05b1055637485a500460f542cd85950b1e0552149c5c1006a046429f81c505250a5e08c86e2852700d42e0811905f60bf437142918b7e1fb213dc059051509de19a870b0fdd09ae01183c3094a0e3417242638646295a12fce391185097619388e084ab0c8c520409d864a290201ac035013a0ca419082fb1335027617e8a4106460bec4d74035813a14c429182fd0069088e25685d4831f15340c787ee8387008c59d80d88377169c2e484270b4104f606d803680f301e41968333064e24c2098c1310279045621283a706b5036e589844e813b0bf417d809d048e0c8411e409d81b60c0c122815d013a11b4194825508fe11e4111825f029a298c0dd409d848a1464194811501b60c0c12a81f11c8e1b4470985ad048a05742de80230a9a176c04e83350982265412e81c30c76097c2d38425029a120c0dd82bb05da0f1c232425f952214c4554425d94761b7a08ac1f1048a045428c42578ba615e212ac8630a62216a08ac2230606391c3688e130b82153404e8b2f0982070c37881150925064e0a68483072606ea0aac129068d0456212824502ba008c08a8155079e186407e82cf0d66064a125c0610f45091e36b89ae847b264c298899a8453) (ReplayFast.packedGroup 6 0x7644d1833111a5022e0458927064a268a045c32f01150426218810881b302a406c402b803600aa0a6c9b308c9021619f80850365052629884f5066904960928148807b00f4147414991720c9c4d24143803e2bea071c44f01b6038c1ac4135895e060205cc429017104ae0da81b901f2265a092c33106462352091c32314c904763e088c08207208c193883881f7109424381dc81ab131c06a40f1871a0e140e040d9897a04b40dc40cf884a06a406d80ce81ab24ec0a684250906033e1488132819b169410940c78232105a05fc01d0071024e06a86c4812305cc235403d851200f4066827080f3198c03bc20109e5007617d801c80cb016c1474051816e0942024c2110285010e04c8d98805700bc1ca8400803b0c1c1878017032e00ac00e8183012500ae1878307043200740158307069a0c3418785a900a208742a1828f02aa0124027829b0086033c09281e306fa11dc247838f0dba3802028c307061e01e2024c5a902d6040c0b3402b803a0c3c1838017032e08742a1828f00560c8419688d3015a035a015c01d060e0c3c00b8197031a3a7c129875d043a01940b28abd142a2b4c52485b5064e14e4473854d0ab600ac56281cf0b760b8408e80be804b077c01281eb1205009643281df11cd00761878307002e08ac183801d044a0c3c012817100f10096183830f002e012400e8307061e005c0b2807700f2151c01280910be61b9c35f843904a6139c0284025802e009203bc01d061e002c03b4091802e0cb44874079802e065a012c02514910196565805186422a1a024ca8f06422b4a012c32711cd00761878003003a0c34012804f049a012425c81b900a20adc06388cb00ca20ba024c307061e0c34012824f049a005c0248165069a0a9c02782e1039e1a7439385f5036101260918025803a01e43f18091061e0c1c00b8165069a078c01285bb0091009600e80790122036425c871d01e20b04012815c81e312e411940d9812201e4097812b023a03640f44091860e005c187834d0086059409a407981e2052403c88c7043a063a03cc01d00f2005c49d830f060e0b6c1a681650122078c07d40f1803a025403cc30701e20e3c0a483f500f2087414740f1860e0d341878017054e089c09a401d861e007400140d183ca20b200ec4a7061e0c1c2d480d1069a070c0b080a3097a005c0b281e30baa03c400e869b0a96083c0a988c7043a0c340548301004a00da078c4bd0b52078c2ea8161025e0ffc07841c3882e03441878307045d03461878307061a16a40e48493082e0ad402180d1008a005c0ff852f038503460e48493008607b41a682270446347c6ec80d102c6367a117c4bb069a01e4535821903c5065e117819680a710540294135826a34641d88dfe826b0edc1d48d1a81a304d40f44091802e0344048422f864a0cac52440918ade024206cc02f01b10246048834d103a1d5c3d58821103e059429d422d818e1062115cacf06422a2a114c3fd051d089e0bb853102c908461088b1706f20df4587421186f60df458541df83c2077c55c41e5910e079443241ed842207b203bc01700ed088e70083b71a3d086600b81648427172411142118a6614c444442038cfe0bc423540d9859e009606c80248387070c4bf41ff92e60c9453c41c592e614bc4bf41bf86c6071405a41bd837a06fc0f3897b03e907ee34f86c683e718e4223845883e320c44b38477106907b644a852f111507a602f839483ab0fcc1c741358066008409a41d183ae397c20f41c58562080a0e1c325151505a62f1816883830b9415d84888303109c0c0836d08a106de1bf898681df1d9c050810b01dd0696048808d0519062e048808d0515061633489aa801b0b940064181884e25ba03dc61300f6217a0b8c22b0a8e12942ce822d059905ae2d4883282c3074411741558a8608741478309069a3a3400941538b1605c209cc1310555009e2e68026826313ac0f6412788520582080c5b90201039e07381c0824b04941968321104d04964148327109d046e2a18308820f150c037c5d700dd03ee2d484251276053409082ec809316a402486b70d4d03be1bb81b681bb12f40d940cf819e060206cc2430add033e190825c805702a401540c581de041a037c1f304a1007e00f821314d100ee49483ec807304e40b58a2b1231005e2e08023002e00e401d800300de046c2d880c50a8e086c5998e23061a16742758377034a242c085813101ba11e430840c5802e00ec03780c50a4e08ea062c959064a0492037c017007617040018039006a008c299852b146201bc2a3821b1666388c186859d09d60ddc447890b0902239408581310da61a2c58d406f8076005c299852b12ee0c9416c403b807601bc0c5403b807201bc00b80c5060e00ea037c01700720314011806f019e14fc11282cd141a167411640cf8a62005c2958039018a25c41928a72818b00d4049c543031a087418c828f04a20c34027406f80720c1c03c4039806a170406780c500de024c5998595042200e2061c4cd011100e606280170072049c19882628073031400b8039138a148c4e18093038a052a01cc0c5006a170401c80930296031400b80c30a4603ea062c0170b8214c429580c504c6278c08c85310a56278c0a5852b0c3d031629585330a62033c00b8035018a2cc45188b390b6203640a98b11030a)) (q (ReplayFast.packedGroup 6 0x6c08f80370a8606ac003828b0d121b3408c8012803700f40108033003600de01f81fc80370084093801a8043109456384bd0bba24ec01080d9018e0e4a010c4250d6602b42a4808f000e250401087c1006e0644020869f002500f600384bd0bba38ec0be40258082126c08040219e620a3a00cc62702920312003c2fd060a001c010801d006a06d40c785250539003e17e83030b4e10942df800f000e00640108305004a01e404a807704be01741a3812701e6000a012c01d01aa093c11b80350049008600c821f007a0104212800f0b4e00f435085bf0032001c0c98393008e0d1c010822d025100861828121023e0082023c303097a011c09c812101a1011e212800f0b4e00f435085bf095e12f400c8201008e023402c8037019639e408440478032174c212800f0b4e00f435082450b7e08040c58979008e00da01ec0190b2a16fc124851a8033131c01e8007001e006421285a700de172c2e985490d420d1c1c982450495011e2df815109fa0bda01ec007060a00f200dc93b082d006600380190b7e15242a185d3008e120c20b4019803216fc00d84250b4e1c0c233401b8032175c00d82e304b60a640fa804d00ce015c1b2828f1e5a034c0f3856301ea188427f81f703f2099c74f826c80af172402b8e910026076c25540578b7e067a00dc5bf084a11242334019834a001c00785bf084a169c0a8801900be006c3318393006e081c12c80ce8037172470f801a807b041c001401b9e26004a00cc15100321094322845b0bae3c4c17980a304e60a3c07c86cd01a60a7c16282671dae004c0f1826f046e06f420482a11e32098200cc2b300ae0a3a003c00f0a8e001c2448019044201ba00cc14f090e2a32003c00b0b2a001c0098221141a0602003c0070b92151c2f7400f860a006c04a8019001e10ba00cc03d003602540bf894100320294185828a803300f400d809502fe250420c400f898e006c16982d10596167421284bb0a92100400c8813006e04cc1ba82830796003a00dc2fd00c6006c16882d300b6023401b84c70702166407882cb0b7e109405580f9016604d4230895f08cd02ae169805b011a018c00d82d1006e0e04161859d0b7e02ac06b81ba8157109400780dd059614f2031c01b05a20b4c02d808d006e131c1c0859901e20b2c21285a7090612d4071806300c3029420d405b80360b4c165842500b6120c09d893b0186147c181813280b7016c16882d30156018420b40ab85a205142a182d300b601840a3828a80c3109425d8549031602e202dc449088a06e4242803d8596008601a815280370b44165801900be016c030801b0ba612140dc818c803310942a480ab0c0a006200dc0210036109406d85d3097a018407d86c305ba00f2007c2d3001e03f41a740d185fa14f2012c02501a1033e181801d026e112422580ce821b10dc08688bf0222229a08ec28f023a0a1a0adc6af141104be6d88ce102b6363a051c0a3025d063e32089e880a70074029816482fb007418b4165802e215a0a5c32310a504f61a0876080bb0b7c02e41198b92070a08ac01713ed040e0e987348123024424940f3940a095a05ec21b14de2bec05e40ef8436151c0d889a700fd03a619180ba81cb039400b89e081cb0c4c2fd40cd8482199c07740bb8176005c53840bb862628fc00e8329133102de0898149105502c603d88aa81130c8c00e805580a6212441e80550a66211a02ac0550206212408c80891085025e26187d48113052417e80f280ab20e419083131075014e18980f2805f14fc066856b0232005c017840f003a015402980e5077a0cc44e9405386622772017c53f081e063c00b801d005e014c04b80b1011204dc0898cb4816314fc207818f002e007401780970162022409b81131b2502c62078097005e007400b853f031e02c40b1831d0762022409b8da4816321cc4498877110220b442483b707721fcc34686970176022443e4055922223fc1de88f4805f122c29f802f00aa025c2bf405594061292017c53f00aa0f54207809709c612d41c8802f082a12e4058818f00a6007418a831101d205f40ca83030af2005c355831d02ca17d408a891111fe23d41de8e0480ab025c27184b9081e12d429f82d500a6163c27d85c703e6007400b82a880a7025c207853f0b4a014c12784a50f6216542ce858f00aa1b2c25a849109c5014e02980b70f61025e29f840f0b4a15e420a84dd012e068c0e040978ad604640a5801d012d017602e8132822b0ee408a409f8b4a027a05cc0b9027906661cc85da821b043c086898880cb013c03240f980ae03e40d5813281df108c0774123803a048c4ea40e78332039c32a4139803a04ca098c131042e04e20d8c5a50a8e001c1108b0504521752003c1cf0a8e165c2c685950b321724005814b044215a40d880b50026001c14741bd837a08da0e7c2210029070e3398e54825f12f40978214838328642ea41b595020c8c00e89f0836316941df85cb0b4102664d8884503d6277a021c099008506a638489e8832f09a41b1418f86e60f3a032c1b9036a03e44a2406180c201920c6c01702a5060e2618e3f0ecd05860b08609134506062b480b482130b4c08441718b660f720b5c4d7073218920b3c9af03d6210a04cc001013209fc6ce416186420c8c4db415d852a1382008c011024d05561be89ce82a7) (ReplayFast.packedGroup 6 0x9201ec433004900c62598024805f10b4012401f8b920092007c00f010d004e009800f0229004e00f80128053071c71e8ad0803f01c400f800f031a024c08a8035001602740038577006a0394003808f02d61304456886f028202a4006c7170019007e012854700e2007c072818d0126012c026401f803e073c0468057000e021200fc06b064e0222009c019002d003e049800f0115004600e8092801f003c2078363001e00d42a18415030e007c27e400f801e00bc1ab8543062200f424981c9002206740258045008e01241c78013035e06b40278188802737ec03c835704e605146bb824f049234a46f6807502b900461838311001e0724249802f0a86024409b8bbb008e00440ea8da280230c1c03c801706fa02141988066801f017c007805f007e0c1c2a1802902360c440088e61016a103c036401180260bd4008899480530c441b1802900820514027803104a101061b18ead00530d8c01f802500be150c37a828b049e01fc1f582f1008200a43074017802e0162043c017010d027600b81b48127005c0b0408b802e022a024c0170091024600b8112811f005c3bc408d802e274a044c0171345021600b89d88107005c5474081802e298203ec01714cd01ce00b87aa80e3005c4fc406b802e22da033c01711f10196292807880c321bc012405f809603fa02ec44d0049016e1bc8078809700d42e585c90b9a009402580150512016c17f83630f820bc417a81b302ea183a02dc04b0b96175c02585cb05123a7c1ab826f04b6099c0fb8363112202d431e84c480970c4412783630b9a172413983570256092404281bd015a0a04137807d1dfe02d44488083058a2b542b982f500ce10141524035897200d4017849b06c606fc05a83490add00d6003831109720d8c18982fd003a00d400b838f00ca012414c80010096018408e405994f20c8c00e89e88097012c51e40578fce01e2028c4730222060a000c0010df101160008044809b0004419404b80020a12023c0010ba9010e2588024806b0004023804505063c7c1b14025804a00d402d40258626009201ac32900bd00b62948078805711f403c4025802e017200cc52f00f100161be8078800700744f54001800600040bd84708003005c00185d10b46169c2d4824f009e01940898005049a01442e7828f0b4a168c5d28bad1766000427b827f12e5001600185a70b5205d409b40038086160c001846d0b1201e400283af08ce029c2d385a3039205b45da4005800600145a38019014e05b45a14005827e000c23685830b12119a001c079011e00b42d385a50b9e17441c7802b16ce01ac5ad8005000615cc2bc83e508262dac0d1840316be00945a6402d80f216942d3803500f201cc1eb80050b4a168c2d385a9009631f462a84df07ee124c5c98157012609cc13f802d182d012e1d88078800b160c2c484610b4e169400285890b06168c001804d071d00160258004809b103c048404b80e601e2002c04b0b46169c002801916de124c021c0030b4a169c2078079006b0e3c047401996b6168c2d385cf0b52029c5a180f70fe21edc59f828f16a209fc0f88078800b05cc0b68b6f014e2d0a001c003014601e41288019008600d41fb800480870ecc1db8b6e806b2d8c1dc8c728033028c1288079083603ac002c5cf051e16942d18017015e00d2001c0a30b4a168c2d385a900f2000c1288245047e0204002801903da1a0404481370086106c00a8017035214bc02640438b4a168c2e780eb11d6065c02c8017038900660bc83110032122c20b403580b2071200cc5a50b46000c12280790b5200d421f8018806b005c2d285a3015e071410c834d1826313413a8c3c800b028c2d185a504a2000c12280790b4e0e3c1eb83f7006a015c0ab8179011a010c0388b5b16be2d440028b4c80e30ec40498c5504fe305a01ac5a50146168c1288003048a090c01a83110139010e5da83b1168500d62e785a50b4e0e3c1fb828f0b46000c1218079004617442d4849300e20af417c80351cd2005c02180a4810301e42d285a702e6023c02b80811e25016602c8b8d170609d45c440a58b4a168c0e240a38492160c2c3851b0b46005c0da856901c1027624581d706a502561db807880e701cc047c08f076a2d9a047c3a907622d8a046cb9307622cfa044c08d076e0222046c12f16c6058c5d94089968e057c5a64033898600ca03cc089062601e2044c01d0a4101e600b823480ef0c4c05e80be80df130c05d406d8286061a034c5431e9e1062012c02501cd019e0128ebc80c701b41bd815480bf0074335405d94da00740b7405b803a061202cc05904fa09fc61c4059981609e4607405786c61a02029c173136500d60898035016d01361838086808f02b43ca403d8112059201bc08900a500ce06685e4804b005c012402f805e03ba012c025003a0f9c3af83210eb5009e0878054804b0c4c3d48313064600743bb4021803a17da00dc0e901c9001e00d84bd0366008425e801b000e169c44f8068804303fc003c01b1c76001c2128021090617242c6820300260a0c17a402191d217242c681fb0026398433f8465034602d200dc4bd003606ac010870f004e0092010c021003606ac08f812d1c76001c047817d028200cc04a80c306c6009c081809d000500ce01080331282105a019ce3b000e05f43e083628043))) (q (q (ReplayFast.packedGroup 5 0x26405380c9082e009409840038006073403c4003800e002c01a80e50032136c3568e13000600b402489f3007e18ca001c0e509b61ab4709800f0076000a007c5b5041a0302005c0090136008400380e50216055c4c7806b021a26240f584730656245400783dd09b205c42bd86af01520904005843b087e06dc4c5400f81ca130c00d40098136003c004801d005f0084029402b800e005a004c02103a2003c00e8083005e0024003801d01ca00ac0ab805f03d6005c0398183003700c400d4009801200f201fc575015d00f60228416805f001c0728157026e36340f581e1010100460038010804b00f42a28043003e015c3f0810507ca00fa007c329001e00841918062801f003c0ab809b05ae02440928417097e006e0038015082d003e0038017001e197c34986ad008e001c194801701360b1c105833102ae0b5c171876715fa0ddc002802f004a130426b801a805f174c01883c300fd0096017808d004a0134235400f81360b5c01c832906460b5c05280a300ee1574709800f0aa2176400f802f0062130402e83bb093614dc0304025811a053401240af83d60814504406f803a01bc2ad80c0815b001c056406f8652156c2ab854d00de0b5c5378038815b001400b40ab8222005a01dc00b007500060188000815328a4088898c80f701d41918060802b02b451e8014804f037c086833d00f6004c013801680a7014c0cd80728107007401c405b802e001402d80828027004c05840498026012203bc0130d81003603b800c8133004c04c40a78026059a03dc01300f50296009853c8147004c0ac4039802600e204fc01302ed027600981a0813715ac00640938d220032048c0130e09023e18d800c811b16e4006408b80262a92044c0131569021e0098aa0810b004c46c408380262a8a040c013115501fe00988e080fb004c42e4079802626d203ac013135d01ce00989b880e3004c55b406f80262b22036c01311c501ae009898480cf004c5664063802627ea030c0131481017e0b484da80a7004c0d3884a809b0034182805308b60132027c315001900d6023802b02450086182800c802f0084009c3130019004603181ee801b001c00e808b001a004a007c551027a01bc2ec400d85ae0634007801100be00d419180bb00e6020c03e8017039e002c0a08081013a02a4020804f02d600c401784c100ba01840064017802e0064007405f85ae022a025c04b0d31016602d80410141015e017809e802700740094007803a026c045800701360632027c4c300b61f52026c4570049012e2af87f2809300744d8400f803a003a023c47700f101062378078804b114c012403f88a2) (ReplayFast.packedGroup 3 0x2408b8007001604440018009065200341208afd0ece03b402d801f01250036004806f00421b9c04f87fe8017027401c80070056002c027809b0396000c072800d000200cc26180110fa9002e003800b009e015404d80e503d6072c00b800f0032025402f4019888209040ad400f800e005c005804f00aa026c07281cb0006008406f810d021e009c19585b5112e29bc2a681991411002e01c8003000e005c027805501360394239800900ea01cc05680290102025c0004009801a000a000c01f0001000e0278037003a001c00180ab0011000e017809b000e00d407281570016008c00181eb00f201cc01680190b6a)) (q (ReplayFast.packedGroup 2 0x11b4038803906621714000804b014100360068007002e002c0458331009e021403e8051000200e2006c07b0072002c1988007002e00140068001008201b402780130412082c034400d800e005c02080590d32157c3f9809700cd000e0328007001a000c04d8034801b002c004804f0295000e00380170016) (ReplayFast.packedGroup 1 0x74004800b065202940008039000e013c25f80148003026c20b800700f6005c0028003001600340448087011e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27624 : (runProg 6 (evenMask 217) (s27624,get4 s27624 0) p27624).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h80 h84 h88 h92 h93 h99 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s27624 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),(R Z5425 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨Z3357,Z7772,Z3357,Z3357⟩⟩,⟨⟨(R Z189 u100 100),Z4881,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1108,(R Z5579 u93 93),Z1108,Z1108⟩,⟨Z2262,(R Z6644 u99 99),Z2262,Z2262⟩,Z3663⟩,⟨⟨(R u65 Z427 65),(R Z5035 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1427 92),(R (R Z5697 u100 100) u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2610 u116 116),Z6814,(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z3996 u93 93)⟩,⟨⟨Z605,(R Z5311 u127 127),Z605,Z605⟩,⟨Z1743,(R Z6044 u80 80),Z1743,Z1743⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7059,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4732 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R Z5451 u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2083,Z6404,Z2083,Z2083⟩,Z3424⟩,⟨⟨Z270,Z4932,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5601,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z6722,Z2334,Z2334⟩,Z3737⟩,⟨⟨Z476,Z5203,Z476,Z476⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5828 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u52 Z2667 52),Z6853,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4056⟩,⟨⟨Z654,(R Z5337 u93 93),Z654,Z654⟩,⟨(R Z1789 u43 43),Z6108,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2964 121),(R Z7145 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4792,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z5515 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6464,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3498⟩,⟨⟨(R u7 Z315 7),(R Z4965 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1206,(R Z5643 u117 117),Z1206,Z1206⟩,⟨Z2401,Z6752,Z2401,Z2401⟩,Z3806⟩,⟨⟨Z496,(R (R Z5234 u93 93) u127 127),Z496,Z496⟩,⟨Z1566,Z5956,Z1566,Z1566⟩,⟨(R u126 Z2812 126),Z6887,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5356 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,(R Z6176 u80 80),Z1885,Z1885⟩,⟨Z3071,(R Z7274 u99 99),Z3071,Z3071⟩,(R Z4465 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5540 u93 93),Z1044,Z1044⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6570,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3564⟩,⟨⟨(R u7 Z337 7),Z4985,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1339 u94 94),(R Z5669 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u104 Z2491 104),(R Z6785 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3875⟩,⟨⟨Z553,Z5263,Z553,Z553⟩,⟨(R (R Z1631 u28 28) u64 64),Z5996,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2842,Z6928,Z2842,Z2842⟩,(R Z4266 u100 100)⟩,⟨⟨Z771,Z5401,Z771,Z771⟩,⟨(R (R Z1949 u46 46) u54 54),Z6260,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3318,(R (R Z7470 u80 80) u99 99),Z3318,Z3318⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4688,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z856 65),(R (R Z5430 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),Z6352,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3375,(R Z7800 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4891,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u107 Z2274 107),Z6664,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3671⟩,⟨⟨Z436,Z5045,Z436,Z436⟩,⟨(R u92 Z1432 92),(R (R Z5706 u100 100) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u52 Z2619 52),(R Z6822 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z4006⟩,⟨⟨Z620,Z5317,Z620,Z620⟩,⟨Z1756,Z6054,Z1756,Z1756⟩,⟨(R u121 Z2952 121),(R Z7069 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z5468,Z907,Z907⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨Z290,(R Z4938 u93 93),Z290,Z290⟩,⟨(R u71 Z1169 71),Z5611,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2346,Z6727,Z2346,Z2346⟩,Z3756⟩,⟨⟨Z482,(R Z5207 u127 127),Z482,Z482⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5836 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u52 Z2672 52),Z6859,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z4072⟩,⟨⟨(R Z674 u46 46),Z5342,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u52 Z1821 52),Z6120,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7155 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5519 u93 93),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z2177,Z6484,Z2177,Z2177⟩,Z3505⟩,⟨⟨(R u71 Z319 71),(R Z4971 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5647 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2425,Z6758,Z2425,Z2425⟩,Z3825⟩,⟨⟨(R Z518 u43 43),(R Z5243 u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1584,Z5964,Z1584,Z1584⟩,⟨(R u126 Z2818 126),Z6892,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4224⟩,⟨⟨(R u7 Z720 7),(R Z5360 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R Z6192 u88 88),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7300 u80 80) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4841 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5561 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6588,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3609⟩,⟨⟨(R u71 Z361 71),(R Z4990 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5681 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2535 121),(R Z6790 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3884⟩,⟨⟨(R Z572 u28 28),Z5287,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u1 Z1666 1),(R Z6004 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6940 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4284⟩,⟨⟨Z776,Z5406,Z776,Z776⟩,⟨(R u104 Z1953 104),Z6272,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3322,Z7577,Z3322,Z3322⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4700,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),Z5438,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 Z2071 104),(R Z6360 u88 88),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4898 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5588 u100 100),Z1129,Z1129⟩,⟨Z2281,Z6713,Z2281,Z2281⟩,Z3677⟩,⟨⟨Z456,(R Z5052 u117 117),Z456,Z456⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5744,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2652,(R Z6831 u88 88),Z2652,Z2652⟩,Z4024⟩,⟨⟨Z632,(R Z5327 u93 93),Z632,Z632⟩,⟨(R Z1760 u100 100),Z6068,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2956 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4772 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5500,Z917,Z917⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6436,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3445⟩,⟨⟨Z295,Z4946,Z295,Z295⟩,⟨(R u71 Z1175 71),(R Z5631 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2382 126),Z6740,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3760⟩,⟨⟨Z486,(R Z5222 u93 93),Z486,Z486⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5854,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u52 Z2680 52),(R Z6866 u99 99),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4100⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5347,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u52 Z1828 52),Z6136,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z3022 57),(R Z7194 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4814 u93 93) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z5524 u93 93) u100 100),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z2186,(R Z6502 u88 88),Z2186,Z2186⟩,Z3521⟩,⟨⟨(R u71 Z325 71),(R Z4976 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5651 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2440 107),Z6766,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3858⟩,⟨⟨(R u107 Z535 107),(R Z5247 u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5974,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2827,Z6897,Z2827,Z2827⟩,Z4236⟩,⟨⟨(R u71 Z742 71),Z5367,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6212,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u126 Z3205 126),(R Z7370 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5570 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2254,(R Z6604 u99 99),Z2254,Z2254⟩,Z3620⟩,⟨⟨(R u1 Z389 1),(R Z4999 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 Z1373 92),(R Z5687 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u121 Z2548 121),(R Z6799 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3935⟩,⟨⟨(R u92 Z580 92),Z5298,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u65 Z1695 65),Z6016,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6964 u99 99),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4300 u117 117)⟩,⟨⟨Z782,Z5410,Z782,Z782⟩,⟨Z1960,(R Z6296 u80 80),Z1960,Z1960⟩,⟨Z3328,Z7659,Z3328,Z3328⟩,Z4571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4707 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5444 u100 100),Z895,Z895⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z6376 u99 99),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,Z3412⟩,⟨⟨Z262,(R Z4923 u93 93),Z262,Z262⟩,⟨(R u7 Z1139 7),(R Z5593 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6717,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3712⟩,⟨⟨Z467,Z5195,Z467,Z467⟩,⟨(R u30 Z1449 30),(R Z5778 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6848,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4038⟩,⟨⟨(R Z650 u93 93),(R Z5333 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1764 u100 100),Z6088,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2960 121),Z7083,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4396 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4785 u93 93),Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5510 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2151,(R Z6450 u88 88),Z2151,Z2151⟩,Z3470⟩,⟨⟨(R u7 Z305 7),(R Z4951 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z5636,Z1197,Z1197⟩,⟨(R u126 Z2390 126),Z6745,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3776⟩,⟨⟨Z490,(R Z5230 u93 93),Z490,Z490⟩,⟨Z1555,(R Z5863 u117 117),Z1555,Z1555⟩,⟨(R (R Z2741 u54 54) u61 61),Z6878,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4112⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5351 u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u52 Z1838 52),Z6148,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7220 u99 99),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4825 u93 93) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1032,Z1032⟩,⟨(R u107 Z2221 107),(R Z6512 u88 88),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3547⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4980,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5664 u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6772 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3863⟩,⟨⟨Z547,(R Z5253 u100 100),Z547,Z547⟩,⟨(R u30 Z1608 30),Z5984,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2833,Z6920,Z2833,Z2833⟩,(R Z4252 u127 127)⟩,⟨⟨(R u71 Z749 71),Z5380,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1931,Z6240,Z1931,Z1931⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7457 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4492 u100 100)⟩⟩,⟨⟨⟨Z163,Z4861,Z163,Z163⟩,⟨Z1079,(R Z5575 u93 93),Z1079,Z1079⟩,⟨Z2258,Z6628,Z2258,Z2258⟩,Z3647⟩,⟨⟨(R u65 Z418 65),Z5019,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1421 92),(R Z5691 u100 100),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6809,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3982⟩,⟨⟨(R u92 Z588 92),(R Z5306 u127 127),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R (R (R Z2926 u88 88) u116 116) u128 128),Z7023,(R (R (R Z2926 u88 88) u116 116) u128 128),(R (R (R Z2926 u88 88) u116 116) u128 128)⟩,Z4308⟩,⟨⟨(R u1 Z817 1),(R Z5417 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1965 104),(R Z6316 u80 80),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3351,Z7674,Z3351,Z3351⟩,Z4644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R (R Z5427 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6336 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3359,(R Z7778 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z194,(R Z4882 u127 127),Z194,Z194⟩,⟨Z1112,(R (R Z5580 u93 93) u127 127),Z1112,Z1112⟩,⟨(R u107 Z2269 107),(R Z6650 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3666⟩,⟨⟨(R u65 Z428 65),Z5040,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5699 u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2611,(R Z6818 u88 88),Z2611,Z2611⟩,Z3998⟩,⟨⟨Z609,(R Z5313 u93 93),Z609,Z609⟩,⟨Z1744,Z6046,Z1744,Z1744⟩,⟨(R u121 Z2949 121),(R Z7061 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),(R Z5452 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u57 Z2089 57),(R Z6408 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425⟩,⟨⟨Z271,Z4934,Z271,Z271⟩,⟨(R u7 Z1148 7),Z5602,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,Z6723,Z2336,Z2336⟩,Z3738⟩,⟨⟨Z478,(R Z5204 u117 117),Z478,Z478⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5829,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u52 Z2668 52),Z6855,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4060⟩,⟨⟨(R u30 Z655 30),(R Z5338 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1790 u43 43),(R Z6112 u80 80),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7148,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),(R Z5516 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2171,(R Z6468 u99 99),Z2171,Z2171⟩,Z3500⟩,⟨⟨(R u7 Z316 7),(R Z4966 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),Z5644,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2404,Z6755,Z2404,Z2404⟩,Z3808⟩,⟨⟨Z499,(R Z5235 u100 100),Z499,Z499⟩,⟨Z1574,Z5958,Z1574,Z1574⟩,⟨(R u126 Z2813 126),Z6888,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4204⟩,⟨⟨(R u7 Z714 7),(R Z5357 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,Z6180,Z1888,Z1888⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7275 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4467 u127 127)⟩⟩,⟨⟨⟨Z88,Z4832,Z88,Z88⟩,⟨Z1046,(R (R Z5541 u93 93) u127 127),Z1046,Z1046⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6572,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R Z4987 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5670 u100 100),Z1341,Z1341⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6786 u80 80) u99 99),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3880⟩,⟨⟨Z557,Z5265,Z557,Z557⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z5998,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2848,(R Z6934 u80 80),Z2848,Z2848⟩,(R Z4268 u100 100)⟩,⟨⟨Z772,Z5403,Z772,Z772⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6264,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3319,(R Z7513 u88 88),Z3319,Z3319⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4695 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z5431 u100 100),Z864,Z864⟩,⟨(R u7 Z1996 7),Z6354,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3376,Z7804,Z3376,Z3376⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4892,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5584 u93 93),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u107 Z2275 107),Z6672,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3672⟩,⟨⟨Z440,(R Z5047 u117 117),Z440,Z440⟩,⟨(R u92 Z1433 92),Z5715,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u52 Z2620 52),Z6823,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4010⟩,⟨⟨Z621,Z5321,Z621,Z621⟩,⟨Z1757,Z6056,Z1757,Z1757⟩,⟨(R u121 Z2953 121),(R Z7070 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4745,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z5487 u127 127),Z908,Z908⟩,⟨(R u121 Z2119 121),(R Z6422 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3439⟩,⟨⟨Z292,Z4939,Z292,Z292⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2347,Z6728,Z2347,Z2347⟩,Z3757⟩,⟨⟨Z483,Z5209,Z483,Z483⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5841,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u52 Z2674 52),Z6860,(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4076 u100 100)⟩,⟨⟨Z683,Z5344,Z683,Z683⟩,⟨Z1822,Z6124,Z1822,Z1822⟩,⟨Z3018,(R Z7173 u80 80),Z3018,Z3018⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4798 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z999 84),(R (R Z5520 u93 93) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2180,Z6492,Z2180,Z2180⟩,Z3506⟩,⟨⟨(R u71 Z320 71),(R Z4972 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1265 121),(R Z5648 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2427 u43 43),Z6760,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3830⟩,⟨⟨(R Z519 u43 43),Z5244,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1600 u93 93),Z5968,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2821 u117 117),Z6893,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4228⟩,⟨⟨(R u7 Z722 7),(R Z5361 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z6200,Z1902,Z1902⟩,⟨(R u126 Z3197 126),(R Z7301 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5562 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6592,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3610⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4994 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1365 u28 28),(R Z5682 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),Z6794,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3885⟩,⟨⟨Z574,(R Z5288 u117 117),Z574,Z574⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6942 u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4288⟩,⟨⟨Z777,(R Z5407 u127 127),Z777,Z777⟩,⟨(R u104 Z1954 104),Z6280,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3324,(R Z7605 u99 99),Z3324,Z3324⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4702,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R Z5439 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z2072 104),Z6366,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3386⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4899 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5590 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2294 u100 100),Z6714,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3707⟩,⟨⟨Z459,Z5054,Z459,Z459⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5772,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2657,(R (R Z6832 u88 88) u99 99),Z2657,Z2657⟩,Z4026⟩,⟨⟨(R Z646 u93 93),(R (R Z5328 u93 93) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1761 u100 100),(R Z6074 u99 99),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7076 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4384 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,(R (R Z5505 u117 117) u127 127),Z928,Z928⟩,⟨(R u121 Z2128 121),Z6440,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨Z296,Z4947,Z296,Z296⟩,⟨(R Z1177 u88 88),Z5632,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u126 Z2384 126),(R Z6741 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3762⟩,⟨⟨Z487,(R (R Z5223 u93 93) u100 100),Z487,Z487⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5855,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u52 Z2683 52),(R Z6868 u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4102⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5348 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u52 Z1832 52),Z6138,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z3029 57),(R (R Z7195 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4820 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5525 u93 93) u100 100),Z1023,Z1023⟩,⟨Z2187,(R Z6504 u88 88),Z2187,Z2187⟩,Z3524⟩,⟨⟨(R u71 Z327 71),(R Z4977 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R Z5652 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6767,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3859⟩,⟨⟨(R u107 Z538 107),(R Z5248 u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1604 u127 127),Z5976,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2828,Z6898,Z2828,Z2828⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z745 71),Z5371,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1922 u117 117),Z6224,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3207 126),Z7373,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4488 u100 100)⟩⟩,⟨⟨⟨Z141,(R Z4847 u100 100),Z141,Z141⟩,⟨Z1076,(R Z5572 u93 93),Z1076,Z1076⟩,⟨Z2255,Z6614,Z2255,Z2255⟩,Z3642⟩,⟨⟨(R u1 Z392 1),(R Z5000 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1375 92),(R Z5688 u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2556 u117 117),Z6800,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3966⟩,⟨⟨(R u92 Z582 92),Z5301,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u65 Z1704 65),Z6018,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,(R Z6983 u88 88),Z2878,Z2878⟩,Z4304⟩,⟨⟨Z783,(R Z5411 u127 127),Z783,Z783⟩,⟨(R u104 Z1961 104),(R Z6300 u80 80),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3337,Z7661,Z3337,Z3337⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4708 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5446 u100 100),Z897,Z897⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6380,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,Z3413⟩,⟨⟨Z265,Z4924,Z265,Z265⟩,⟨(R u7 Z1141 7),(R Z5595 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6718,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3713⟩,⟨⟨Z470,(R Z5196 u100 100),Z470,Z470⟩,⟨(R u30 Z1450 30),Z5780,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6849 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4042⟩,⟨⟨(R Z651 u93 93),(R Z5334 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1771,Z6092,Z1771,Z1771⟩,⟨(R u121 Z2961 121),(R Z7084 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4786,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R Z5511 u93 93),Z943,Z943⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6452 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3471⟩,⟨⟨(R u7 Z306 7),(R Z4952 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,Z5640,Z1198,Z1198⟩,⟨(R u126 Z2391 126),Z6748,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3782⟩,⟨⟨Z491,(R (R Z5231 u93 93) u117 117),Z491,Z491⟩,⟨Z1557,Z5866,Z1557,Z1557⟩,⟨(R (R Z2743 u54 54) u61 61),Z6884,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4114⟩,⟨⟨Z705,(R Z5352 u100 100),Z705,Z705⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7262,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4826 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R (R Z5529 u93 93) u100 100),Z1034,Z1034⟩,⟨(R u107 Z2222 107),(R Z6520 u88 88),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3548⟩,⟨⟨Z334,Z4981,Z334,Z334⟩,⟨(R u92 Z1317 92),(R Z5665 u100 100),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6780 u80 80),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3864⟩,⟨⟨Z548,(R Z5255 u100 100),Z548,Z548⟩,⟨(R u30 Z1609 30),(R Z5986 u88 88),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2836,Z6923,Z2836,Z2836⟩,(R Z4259 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z5381 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6244,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7461 u80 80) u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4495 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4862,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u30 Z1081 30),(R (R Z5576 u93 93) u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2259,(R Z6632 u99 99),Z2259,Z2259⟩,Z3649⟩,⟨⟨(R u65 Z421 65),(R Z5020 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5693 u100 100),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2596,Z6810,Z2596,Z2596⟩,Z3984⟩,⟨⟨(R u92 Z592 92),(R Z5307 u117 117),(R u92 Z592 92),(R u92 Z592 92)⟩,⟨Z1724,Z6032,Z1724,Z1724⟩,⟨(R u57 Z2940 57),Z7037,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4316 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5418 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1966 104),(R Z6318 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3352,(R Z7708 u88 88),Z3352,Z3352⟩,Z4650⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5428 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6340 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3372,Z7783,Z3372,Z3372⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z5581 u93 93) u117 117),Z1121,Z1121⟩,⟨(R u107 Z2271 107),(R Z6652 u99 99),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3668⟩,⟨⟨(R u65 Z430 65),Z5042,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5700 u100 100),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2612 u116 116),Z6820,(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4002 u100 100)⟩,⟨⟨Z615,Z5314,Z615,Z615⟩,⟨Z1746,Z6048,Z1746,Z1746⟩,⟨(R u121 Z2950 121),Z7062,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4736,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),(R (R Z5453 u100 100) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6416,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3427⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5607 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2342,(R Z6724 u99 99),Z2342,Z2342⟩,Z3739⟩,⟨⟨Z479,Z5205,Z479,Z479⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5831 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u52 Z2669 52),(R Z6856 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,(R Z4068 u93 93)⟩,⟨⟨Z657,(R (R Z5339 u93 93) u127 127),Z657,Z657⟩,⟨(R Z1791 u43 43),Z6114,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7152 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z5517 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2173,Z6472,Z2173,Z2173⟩,Z3501⟩,⟨⟨(R u7 Z317 7),(R (R Z4967 u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1208 u20 20),Z5645,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2415,Z6756,Z2415,Z2415⟩,Z3823⟩,⟨⟨Z514,Z5236,Z514,Z514⟩,⟨Z1577,Z5960,Z1577,Z1577⟩,⟨(R u126 Z2815 126),Z6889,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4208 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z5358 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,⟨(R u92 Z3107 92),(R Z7295 u80 80),(R u92 Z3107 92),(R u92 Z3107 92)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4836,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5544 u93 93),Z1047,Z1047⟩,⟨(R u107 Z2238 107),(R Z6576 u99 99),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3572⟩,⟨⟨(R u7 Z340 7),Z4988,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,(R (R Z5671 u100 100) u127 127),Z1358,Z1358⟩,⟨(R u57 Z2512 57),(R Z6787 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3881⟩,⟨⟨Z561,Z5266,Z561,Z561⟩,⟨Z1659,Z6000,Z1659,Z1659⟩,⟨Z2850,(R Z6937 u80 80),Z2850,Z2850⟩,Z4272⟩,⟨⟨Z774,(R Z5404 u117 117),Z774,Z774⟩,⟨(R u104 Z1951 104),(R Z6266 u99 99),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3320,(R Z7549 u99 99),Z3320,Z3320⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4696 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z882,Z5435,Z882,Z882⟩,⟨(R u7 Z1997 7),Z6356,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3382,(R Z7827 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4893 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5585 u93 93) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2278 107),Z6700,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3674⟩,⟨⟨Z452,Z5048,Z452,Z452⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5740,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u52 Z2623 52),Z6826,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4012⟩,⟨⟨Z623,Z5322,Z623,Z623⟩,⟨Z1758,(R Z6058 u88 88),Z1758,Z1758⟩,⟨(R u121 Z2954 121),(R Z7073 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4749,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,Z5496,Z910,Z910⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6424 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3441⟩,⟨⟨Z293,(R Z4940 u100 100),Z293,Z293⟩,⟨(R u71 Z1172 71),Z5626,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2377 126),Z6732,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3758⟩,⟨⟨Z484,(R Z5210 u100 100),Z484,Z484⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5850,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u52 Z2677 52),(R Z6863 u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z4084⟩,⟨⟨Z687,Z5345,Z687,Z687⟩,⟨(R u52 Z1826 52),(R Z6126 u88 88),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z3019 57),Z7179,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4803,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5521 u93 93) u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z2183,(R Z6498 u88 88),Z2183,Z2183⟩,Z3517⟩,⟨⟨(R u71 Z321 71),(R Z4973 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R (R Z5649 u117 117) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2428 107),Z6761,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3835⟩,⟨⟨(R u107 Z526 107),Z5245,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5970 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2825,(R Z6894 u99 99),Z2825,Z2825⟩,Z4232⟩,⟨⟨(R u7 Z723 7),(R (R Z5362 u100 100) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1919 u103 103),(R Z6206 u99 99),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u126 Z3198 126),(R Z7303 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4483 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4843 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5564 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2242,Z6600,Z2242,Z2242⟩,Z3613⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4996 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u92 Z1370 92),(R (R Z5683 u100 100) u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u121 Z2542 121),(R Z6795 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3895⟩,⟨⟨(R u92 Z575 92),Z5293,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6950,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,Z4292⟩,⟨⟨Z779,(R Z5408 u117 117),Z779,Z779⟩,⟨Z1956,Z6284,Z1956,Z1956⟩,⟨Z3325,Z7608,Z3325,Z3325⟩,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4703,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),Z5441,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z2076 104),Z6368,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3388⟩,⟨⟨Z247,Z4901,Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z5591 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,Z3708⟩,⟨⟨Z461,Z5193,Z461,Z461⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5776,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6833 u88 88),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4030⟩,⟨⟨Z647,(R Z5330 u93 93),Z647,Z647⟩,⟨(R Z1762 u100 100),(R Z6076 u99 99),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2958 121),(R Z7078 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4782,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5508 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2136,Z6446,Z2136,Z2136⟩,Z3458⟩,⟨⟨(R u7 Z302 7),(R Z4948 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1184,Z5633,Z1184,Z1184⟩,⟨(R u126 Z2386 126),Z6742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3763⟩,⟨⟨Z488,(R Z5227 u93 93),Z488,Z488⟩,⟨Z1553,Z5860,Z1553,Z1553⟩,⟨Z2735,Z6870,Z2735,Z2735⟩,Z4103⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5349,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1833,(R Z6142 u99 99),Z1833,Z1833⟩,⟨(R u57 Z3031 57),(R Z7198 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4437⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4822 u93 93) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5526 u93 93) u100 100),Z1025,Z1025⟩,⟨Z2188,(R (R Z6506 u88 88) u99 99),Z2188,Z2188⟩,Z3545⟩,⟨⟨(R u71 Z328 71),(R (R Z4978 u93 93) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1282 u93 93),(R Z5655 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2454,(R Z6768 u88 88),Z2454,Z2454⟩,Z3860⟩,⟨⟨Z540,(R Z5250 u100 100),Z540,Z540⟩,⟨(R (R Z1605 u93 93) u127 127),Z5978,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2829,Z6900,Z2829,Z2829⟩,Z4244⟩,⟨⟨(R u71 Z746 71),Z5375,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1923 u103 103) u117 117),Z6232,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7416 u80 80) u99 99),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z4848 u100 100) u127 127),Z156,Z156⟩,⟨Z1077,(R (R Z5573 u93 93) u117 117),Z1077,Z1077⟩,⟨Z2256,Z6616,Z2256,Z2256⟩,Z3644⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5689 u100 100) u117 117),Z1384,Z1384⟩,⟨Z2560,Z6806,Z2560,Z2560⟩,Z3974⟩,⟨⟨(R u92 Z586 92),(R Z5303 u117 117),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R Z1706 u99 99),Z6020,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u52 Z2885 52),(R Z7009 u99 99),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4306⟩,⟨⟨Z811,(R Z5413 u117 117),Z811,Z811⟩,⟨(R u104 Z1962 104),(R Z6304 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4716 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5447 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6392,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,Z3415⟩,⟨⟨Z268,(R Z4925 u100 100),Z268,Z268⟩,⟨(R u7 Z1143 7),(R Z5596 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6719,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3733⟩,⟨⟨Z472,Z5197,Z472,Z472⟩,⟨(R u30 Z1455 30),Z5786,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6850,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4046 u127 127)⟩,⟨⟨Z652,(R Z5335 u93 93),Z652,Z652⟩,⟨(R Z1787 u43 43),Z6100,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2962 121),(R Z7107 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4787 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z945 84),(R Z5513 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6458,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3472⟩,⟨⟨(R u7 Z308 7),Z4953,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),Z5641,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2393 126),(R Z6749 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3801⟩,⟨⟨Z492,(R Z5232 u93 93),Z492,Z492⟩,⟨Z1560,(R Z5867 u127 127),Z1560,Z1560⟩,⟨(R (R Z2744 u54 54) u61 61),Z6885,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4190⟩,⟨⟨(R u7 Z707 7),(R Z5353 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1879,Z6168,Z1879,Z1879⟩,⟨(R u121 Z3059 121),(R Z7265 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,(R (R Z5530 u93 93) u100 100),Z1038,Z1038⟩,⟨(R u107 Z2228 107),(R Z6524 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3550⟩,⟨⟨(R u7 Z335 7),Z4983,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z5666 u100 100),Z1322,Z1322⟩,⟨(R u104 Z2482 104),(R (R Z6782 u80 80) u88 88),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3866⟩,⟨⟨Z550,(R Z5256 u100 100),Z550,Z550⟩,⟨Z1614,(R Z5988 u88 88),Z1614,Z1614⟩,⟨Z2837,(R Z6925 u99 99),Z2837,Z2837⟩,(R Z4260 u93 93)⟩,⟨⟨Z762,Z5395,Z762,Z762⟩,⟨(R (R Z1946 u40 40) u46 46),Z6248,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7464 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4504 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4866,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1082,(R (R Z5577 u93 93) u117 117),Z1082,Z1082⟩,⟨Z2260,(R Z6638 u99 99),Z2260,Z2260⟩,Z3651⟩,⟨⟨(R u65 Z422 65),Z5031,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5695 u100 100),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2607 u116 116),(R Z6811 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3986⟩,⟨⟨(R Z594 u80 80),(R (R Z5309 u117 117) u127 127),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1726,Z6036,Z1726,Z1726⟩,⟨(R u57 Z2945 57),(R Z7053 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4320⟩,⟨⟨(R u65 Z840 65),(R (R Z5419 u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z6320 u80 80),Z1968,Z1968⟩,⟨Z3353,(R (R Z7714 u88 88) u99 99),Z3353,Z3353⟩,Z4654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4684,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5429 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1993 7),(R Z6348 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3373,(R Z7799 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4887,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5582 u93 93) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u107 Z2272 107),Z6660,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3670⟩,⟨⟨(R u65 Z431 65),Z5044,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5705 u100 100),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2613,Z6821,Z2613,Z2613⟩,(R Z4004 u100 100)⟩,⟨⟨Z618,Z5316,Z618,Z618⟩,⟨Z1755,Z6052,Z1755,Z1755⟩,⟨(R u121 Z2951 121),Z7064,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4369 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4737 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5463 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u121 Z2115 121),Z6418,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨Z288,Z4937,Z288,Z288⟩,⟨(R u71 Z1167 71),Z5610,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2344,Z6725,Z2344,Z2344⟩,Z3754⟩,⟨⟨Z481,Z5206,Z481,Z481⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5832 u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u52 Z2671 52),Z6857,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4069⟩,⟨⟨Z663,(R Z5340 u100 100),Z663,Z663⟩,⟨Z1820,Z6116,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7154 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4412 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4796,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5518 u93 93),Z969,Z969⟩,⟨Z2175,Z6480,Z2175,Z2175⟩,Z3503⟩,⟨⟨(R u71 Z318 71),(R Z4969 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z5646 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u43 43),(R Z6757 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3824⟩,⟨⟨(R Z515 u43 43),Z5241,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1579,Z5962,Z1579,Z1579⟩,⟨(R u126 Z2816 126),(R Z6890 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4216⟩,⟨⟨(R u7 Z719 7),(R (R Z5359 u100 100) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,Z6188,Z1894,Z1894⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7298 u80 80),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5549 u93 93),Z1049,Z1049⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6580,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3579⟩,⟨⟨(R u7 Z342 7),Z4989,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5680 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2518 57),(R Z6789 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3882⟩,⟨⟨Z564,Z5275,Z564,Z564⟩,⟨(R u1 Z1663 1),(R Z6002 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2858,(R (R Z6939 u80 80) u99 99),Z2858,Z2858⟩,Z4276⟩,⟨⟨Z775,Z5405,Z775,Z775⟩,⟨(R u104 Z1952 104),(R Z6268 u99 99),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4699,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u20 20),Z5437,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 Z2070 104),(R Z6358 u88 88),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4895,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5586 u93 93) u127 127),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2280,Z6708,Z2280,Z2280⟩,Z3675⟩,⟨⟨Z453,Z5049,Z453,Z453⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5741,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2632,(R Z6830 u88 88),Z2632,Z2632⟩,Z4022⟩,⟨⟨Z625,(R Z5326 u127 127),Z625,Z625⟩,⟨(R Z1759 u100 100),(R Z6060 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7074 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4376 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4750 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5498 u127 127),Z915,Z915⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6428,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3443⟩,⟨⟨Z294,Z4945,Z294,Z294⟩,⟨(R u71 Z1174 71),Z5629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2380 126),Z6735,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3759⟩,⟨⟨Z485,(R Z5218 u117 117),Z485,Z485⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5853 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u52 Z2678 52),(R Z6865 u99 99),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4098⟩,⟨⟨Z696,Z5346,Z696,Z696⟩,⟨Z1827,(R Z6128 u88 88),Z1827,Z1827⟩,⟨(R u57 Z3020 57),Z7185,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4813 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5522 u93 93) u100 100),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2185,(R Z6500 u88 88),Z2185,Z2185⟩,Z3519⟩,⟨⟨(R u71 Z324 71),(R (R Z4975 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1271 121),Z5650,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2434 107),(R Z6764 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3854⟩,⟨⟨(R u107 Z529 107),(R Z5246 u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5972 u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2826,Z6895,Z2826,Z2826⟩,Z4235⟩,⟨⟨(R u7 Z725 7),Z5363,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6208 u99 99),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u126 Z3204 126),Z7367,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5565 u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2253,(R Z6602 u99 99),Z2253,Z2253⟩,Z3618⟩,⟨⟨Z387,(R Z4997 u100 100),Z387,Z387⟩,⟨(R u92 Z1372 92),(R Z5684 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u121 Z2547 121),Z6797,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3931⟩,⟨⟨Z576,Z5296,Z576,Z576⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6955,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,Z4295⟩,⟨⟨Z780,Z5409,Z780,Z780⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨Z3326,(R Z7614 u99 99),Z3326,Z3326⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4704,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),(R Z5442 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z6374 u99 99),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,Z3390⟩,⟨⟨Z261,Z4921,Z261,Z261⟩,⟨(R u7 Z1137 7),(R Z5592 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,(R Z6716 u80 80),Z2310,Z2310⟩,Z3710⟩,⟨⟨Z462,(R Z5194 u93 93),Z462,Z462⟩,⟨(R u92 Z1443 92),Z5777,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R Z2661 u116 116),(R Z6835 u88 88),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4031⟩,⟨⟨(R Z649 u93 93),(R Z5332 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1763,Z6080,Z1763,Z1763⟩,⟨(R u121 Z2959 121),(R Z7079 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4784,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R (R Z5509 u93 93) u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2140,Z6448,Z2140,Z2140⟩,Z3469⟩,⟨⟨(R u7 Z304 7),Z4950,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1196,(R Z5634 u117 117),Z1196,Z1196⟩,⟨(R u126 Z2388 126),Z6744,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3764⟩,⟨⟨Z489,(R Z5229 u93 93),Z489,Z489⟩,⟨Z1554,(R Z5861 u127 127),Z1554,Z1554⟩,⟨(R (R Z2740 u54 54) u61 61),Z6871,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4104⟩,⟨⟨(R Z703 u94 94),Z5350,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u52 Z1834 52),(R Z6144 u99 99),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z3046 121),(R Z7199 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4451⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4824 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1027,(R (R Z5527 u93 93) u100 100),Z1027,Z1027⟩,⟨(R u107 Z2219 107),(R (R Z6508 u88 88) u99 99),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3546⟩,⟨⟨(R u71 Z330 71),(R Z4979 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,(R Z5661 u100 100),Z1288,Z1288⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6770,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3861⟩,⟨⟨Z546,(R Z5252 u100 100),Z546,Z546⟩,⟨Z1606,Z5980,Z1606,Z1606⟩,⟨Z2830,(R Z6910 u99 99),Z2830,Z2830⟩,Z4248⟩,⟨⟨(R u71 Z748 71),Z5376,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1924,(R Z6236 u80 80),Z1924,Z1924⟩,⟨Z3231,(R (R (R Z7437 u80 80) u88 88) u99 99),Z3231,Z3231⟩,(R Z4491 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4857,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u30 Z1078 30),(R Z5574 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2257,Z6620,Z2257,Z2257⟩,Z3645⟩,⟨⟨(R u65 Z415 65),Z5015,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5690 u100 100),Z1393,Z1393⟩,⟨(R u52 Z2576 52),(R Z6807 u88 88),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3976⟩,⟨⟨Z587,Z5304,Z587,Z587⟩,⟨Z1712,Z6028,Z1712,Z1712⟩,⟨(R u104 Z2907 104),Z7012,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4307⟩,⟨⟨(R u1 Z814 1),Z5415,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1963 104),(R (R Z6308 u80 80) u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3341,(R Z7672 u99 99),Z3341,Z3341⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4724,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),(R Z5449 u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6400,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,Z3422⟩,⟨⟨Z269,Z4926,Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5597 u100 100) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6720 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3735⟩,⟨⟨Z473,Z5202,Z473,Z473⟩,⟨Z1461,(R Z5827 u127 127),Z1461,Z1461⟩,⟨(R Z2665 u99 99),Z6852,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4054⟩,⟨⟨Z653,(R (R Z5336 u93 93) u117 117),Z653,Z653⟩,⟨Z1788,Z6104,Z1788,Z1788⟩,⟨(R u121 Z2963 121),Z7141,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R Z5514 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6460,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3489⟩,⟨⟨(R u7 Z314 7),Z4956,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),(R Z5642 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2394 126),Z6751,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803⟩,⟨⟨Z493,(R Z5233 u93 93),Z493,Z493⟩,⟨Z1564,Z5954,Z1564,Z1564⟩,⟨(R u126 Z2809 126),(R Z6886 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4192⟩,⟨⟨(R u7 Z710 7),(R Z5355 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1883,Z6172,Z1883,Z1883⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7269,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1041,Z1041⟩,⟨(R u107 Z2234 107),(R Z6532 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3563⟩,⟨⟨(R u7 Z336 7),Z4984,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1328 92),(R Z5667 u100 100),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u104 Z2485 104),(R Z6784 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3868⟩,⟨⟨Z551,Z5262,Z551,Z551⟩,⟨(R u30 Z1620 30),Z5994,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2839,Z6926,Z2839,Z2839⟩,Z4263⟩,⟨⟨Z770,Z5398,Z770,Z770⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6252 u88 88),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3317,(R Z7465 u80 80),Z3317,Z3317⟩,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4867 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,(R Z5578 u93 93),Z1088,Z1088⟩,⟨Z2261,(R Z6640 u99 99),Z2261,Z2261⟩,Z3661⟩,⟨⟨(R u65 Z424 65),Z5034,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1426 92),(R Z5696 u100 100),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2608 u116 116),Z6812,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3988⟩,⟨⟨Z599,Z5310,Z599,Z599⟩,⟨Z1729,Z6040,Z1729,Z1729⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4348⟩,⟨⟨(R u65 Z843 65),(R Z5423 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R (R Z6324 u80 80) u99 99),Z1969,Z1969⟩,⟨Z3355,(R Z7769 u99 99),Z3355,Z3355⟩,Z4655⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27624 ok27624)
