import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28581 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822320309438543102010) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 1130514568553513002) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229187940496) (lf 1044949469739221014) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 9445854497302812360920)) (node (node (lf 1216014783430770704) (lf 126458870415456) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 136352328261814) (lf 1103512763877933126) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 8191210142822503530532) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 50031738740763) (lf 137998641578004) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128323) (lf 7010456379322219577356) (lf 46734412128323) (lf 46734412128323)) (lf 15504007363) (lf 7527091322972686172188)) (node (node (lf 11476967587) (lf 1130534358689366042) (lf 11476967587) (lf 11476967587)) (node (lf 120410282221763) (lf 8781415872393642328084) (lf 120410282221763) (lf 120410282221763)) (lf 15906676941) (lf 123159530176596))) (node (node (node (lf 1409359877) (lf 8412634137495366893632) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1103496269726875696) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 7969849208440028119066) (lf 48933972254741) (lf 48933972254741)) (lf 2007229)) (node (node (lf 9731940489) (lf 1130493675550572552) (lf 9731940489) (lf 9731940489)) (node (lf 12685107357) (lf 1103512765085892696) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 972874282441408560) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 981886983952621714) (lf 1130512368053829652) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 127007486189767) (lf 7969759128750899150860) (lf 127007486189767) (lf 127007486189767)) (lf 61029942616103) (lf 112160655638556)) (node (node (lf 125905692565637) (lf 134705073340448) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510062301325) (lf 7674755343157132083220) (lf 121510062301325) (lf 121510062301325)) (lf 7449944145) (lf 100067101294636))) (node (node (node (lf 1122313) (lf 119860189937736) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 134705074077790) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568621060294) (lf 118759604551712) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3350935)) (node (node (lf 945853788618653843) (lf 1130525561388253192) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 105015911309471) (lf 7969786148149640167432) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 8191327250706466537534) (lf 123710025195727) (lf 123710025195727)) (lf 3342667)) (node (node (lf 990895282651873420) (lf 138000118136854) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933703852101) (lf 972854491232108556) (lf 48933703852101) (lf 48933703852101)) (lf 131407143297191) (lf 102266795671606)) (node (node (lf 15436529831) (lf 1130514568150859812) (lf 15436529831) (lf 15436529831)) (node (lf 6375989319) (lf 114354578259990) (lf 6375989319) (lf 6375989319)) (lf 2007267) (lf 123156845821996))) (node (node (node (lf 9887797121271134789636) (lf 125358016593996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 65425170161687) (lf 138002265882692) (lf 65425170161687) (lf 65425170161687)) (node (lf 1777877) (lf 1044949469739221024) (lf 1777877) (lf 1777877)) (lf 3293455)) (node (node (lf 152835740327954) (lf 1103478675124649996) (lf 152835740327954) (lf 152835740327954)) (node (lf 1153027620231151800) (lf 7453151215494289850380) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9445746397716005191888) (lf 100066027552796)) (node (node (lf 14966841503) (lf 134700509429786) (lf 14966841503) (lf 14966841503)) (node (lf 119311039013001) (lf 1044916484389912596) (lf 119311039013001) (lf 119311039013001)) (lf 8121032777) (lf 116561118134336)) (node (node (lf 26941055131661) (lf 1130514568285077542) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 114361557975062) (lf 53331750395977) (lf 53331750395977)) (lf 2007253) (lf 112162400469046)))) (node (node (node (node (lf 548883) (lf 8265096210403906191418) (lf 548883) (lf 548883)) (node (lf 8707709976289488486564) (lf 1103509463463952426) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 1044957166320730134) (lf 5704933395) (lf 5704933395)) (lf 2056411)) (node (node (lf 13825720464) (lf 136354743648356) (lf 13825720464) (lf 13825720464)) (node (lf 34088820293674) (lf 1130525565817438282) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154083866) (lf 792726997469364266) (lf 51683154083866) (lf 51683154083866)) (lf 3326241)) (node (node (lf 10404369013426501156891) (lf 1103472078591655956) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 55531042054213) (lf 855760899175350284) (lf 55531042054213) (lf 55531042054213)) (lf 57731139018789) (lf 7379535384781250838556)) (node (node (lf 12013854883) (lf 138000118136864) (lf 12013854883) (lf 12013854883)) (node (lf 119860593524939) (lf 8781442893991406600212) (lf 119860593524939) (lf 119860593524939)) (lf 1957999) (lf 1736788))) (node (node (node (lf 2483134469) (lf 9150539929242110165056) (lf 2483134469) (lf 2483134469)) (node (lf 4362477615) (lf 1103509463866605616) (lf 4362477615) (lf 4362477615)) (node (lf 48384216432660) (lf 101166075904032) (lf 48384216432660) (lf 48384216432660)) (lf 9445858999802391134396)) (node (node (lf 14026940553) (lf 1103478674856214536) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 1103512766159634536) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 111063023042628) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 15944730714125) (lf 1130517865612050452) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278210) (lf 792710504794947596) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 61029808136231) (lf 123155772080156)) (node (node (lf 125355399856260) (lf 1103473179177041956) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 8191327227616722354196) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7382827088) (lf 105564659515436))) (node (node (node (lf 145140366778372) (lf 125357748158536) (lf 145140366778372) (lf 145140366778372)) (node (lf 12550824099) (lf 138001460527166) (lf 12550824099) (lf 12550824099)) (node (lf 135254830153926) (lf 936853181466918944) (lf 135254830153926) (lf 135254830153926)) (lf 3260681)) (node (node (lf 5704491029) (lf 1130534357481406472) (lf 5704491029) (lf 5704491029)) (node (lf 105565935550622) (lf 7969903241739952013320) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070927) (lf 7969930297422576746566) (lf 14967070927) (lf 14967070927)) (lf 3342673)) (node (node (lf 2214846491) (lf 16845832214) (lf 2214846491) (lf 2214846491)) (node (lf 48933166948361) (lf 7674737324360576057356) (lf 48933166948361) (lf 48933166948361)) (lf 8781695141208057757862) (lf 123157516910646)) (node (node (lf 3020251171) (lf 1103509463061299236) (lf 3020251171) (lf 3020251171)) (node (lf 14027448519) (lf 765702099425329174) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 136350985551916))) (node (node (node (lf 112710479093893) (lf 119860995244116) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107957927) (lf 138003205521476) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 1044957166320730144) (lf 16711885001) (lf 16711885001)) (lf 3227925)) (node (node (lf 14563844233) (lf 1130507969470382092) (lf 14563844233) (lf 14563844233)) (node (lf 1597507) (lf 8559955859918876213260) (lf 1597507) (lf 1597507)) (lf 1153045214564909264) (lf 116558702215196)) (node (node (lf 53330676293649) (lf 1130496975293464602) (lf 53330676293649) (lf 53330676293649)) (node (lf 972891882211819656) (lf 855765297221861396) (lf 972891882211819656) (lf 972891882211819656)) (lf 136904835899593) (lf 112163608428616)) (node (node (lf 26391299309580) (lf 1130522264866586662) (lf 26391299309580) (lf 26391299309580)) (node (lf 101553310987325458780586000) (lf 999903577189629974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7986798647) (lf 8486484158687564480566)))) (node (node (node (node (lf 1335429) (lf 119859250413626) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 138001058758704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 1071941381091754010) (lf 14295916691) (lf 14295916691)) (lf 2056413)) (node (node (lf 3288473613) (lf 1103463281693196296) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 1103500669920936016) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 8560081977201117233194) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 120407060603027) (lf 1103478675661520916) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1071933684510359564) (lf 1630279) (lf 1630279)) (lf 57181383196708) (lf 8043645193033766928412)) (node (node (lf 8338730055520019054755) (lf 16845832224) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 8560145015501272629268) (lf 44535388921869) (lf 44535388921869)) (lf 7449927759) (lf 126458870415456))) (node (node (node (lf 4630814725) (lf 9150593972437638709312) (lf 4630814725) (lf 4630814725)) (node (lf 105564995944592) (lf 138001461477438) (lf 105564995944592) (lf 105564995944592)) (node (lf 1098999269653364884) (lf 792726996127137824) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303889002688)) (node (node (lf 1543675923) (lf 1130507969201946632) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 7969624018563054534664) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832738461) (lf 972886383511928902) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 15944663597068) (lf 1103509461987557396) (lf 15944663597068) (lf 15944663597068)) (node (lf 57729259987013) (lf 101164465553420) (lf 57729259987013) (lf 57729259987013)) (lf 131407277777063) (lf 100067101294636)) (node (node (lf 1324114368627269666) (lf 1130500274499485732) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 1695823) (lf 84664543035414) (lf 1695823) (lf 1695823)) (lf 974947) (lf 109962706092076))) (node (node (node (lf 13490069641) (lf 8265096220299510841420) (lf 13490069641) (lf 13490069641)) (node (lf 409620) (lf 1103500668712976446) (lf 409620) (lf 409620)) (node (lf 66526963769429) (lf 122052099473440) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 117108525670547) (lf 1103466580496564236) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362584112) (lf 6051198665889813790732) (lf 4362584112) (lf 4362584112)) (node (lf 53332690018385) (lf 8781623070961850581072) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 2080595991) (lf 138002265882646) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745161) (lf 8781559983183671934988) (lf 57730333745161) (lf 57730333745161)) (lf 1908841) (lf 1490998)) (node (node (lf 102815948431523) (lf 1103478676869480486) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 792726996127137814) (lf 14966972619) (lf 14966972619)) (lf 2056403) (lf 8264979114614571089974))) (node (node (node (lf 918820095555379332) (lf 125358553464916) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653869361651925158) (lf 138004682096708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 7969759141945038684196) (lf 15101272277) (lf 15101272277)) (lf 3277079)) (node (node (lf 14496727176) (lf 1130514566540247052) (lf 14496727176) (lf 14496727176)) (node (lf 5570617411) (lf 792710503452557324) (lf 5570617411) (lf 5570617411)) (lf 827491) (lf 126454307012636)) (node (node (lf 1335331) (lf 137999044608026) (lf 1335331) (lf 1335331)) (node (lf 1044953874766045320) (lf 972858889278324756) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1117020816129425608) (lf 136352864600136)) (node (node (lf 103915728511147) (lf 1103512761730449446) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085556937) (lf 122052099473430) (lf 123709085556937) (lf 123709085556937)) (lf 2023655) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 125356808634426) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 138000521003056) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 6494019610548032061466) (lf 14698569923) (lf 14698569923)) (lf 2105565)) (node (node (lf 5435957257) (lf 1103466580228128776) (lf 5435957257) (lf 5435957257)) (node (lf 9224218816401005428890) (lf 1103512764549021776) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029609626) (lf 8781623050071129653290) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162411)) (node (node (lf 837756402579759250) (lf 1103486372243030036) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1468229558850879559) (lf 8781388846397831544844) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1099008066820260004) (lf 109961632350236)) (node (node (lf 6778363941) (lf 138002265882656) (lf 6778363941) (lf 6778363941)) (node (lf 43985633099788) (lf 1044916484390289428) (lf 43985633099788) (lf 43985633099788)) (lf 16040902862) (lf 1867876))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 138002266783818) (lf 1466419) (lf 1466419)) (node (lf 14967054535) (lf 96761587040288) (lf 14967054535) (lf 14967054535)) (lf 3227907)) (node (node (lf 12013707411) (lf 1130514566271811592) (lf 12013707411) (lf 12013707411)) (node (lf 11732412989545260630046) (lf 855758700152094728) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756454942) (lf 1071975470918910040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227975)) (node (node (lf 121506572181645) (lf 16844587030) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 972878683977744396) (lf 44535120453641) (lf 44535120453641)) (lf 131407143526567) (lf 125355869110316)) (node (node (lf 127005875298467) (lf 134701180813348) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449747535) (lf 1044919782924828694) (lf 7449747535) (lf 7449747535)) (lf 679987) (lf 9150539918246993887276))) (node (node (node (lf 42334217805837) (lf 9150593979034708475980) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 1130531062570352702) (lf 34638307680295) (lf 34638307680295)) (node (lf 1549304248956297288) (lf 972886377069330464) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3162383)) (node (node (lf 117108525670533) (lf 1103472078054785036) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 828743704692031500) (lf 106115557171377) (lf 106115557171377)) (lf 53332622901328) (lf 3252619)) (node (node (lf 6375596055) (lf 138003608223766) (lf 6375596055) (lf 6375596055)) (node (lf 128107668906183) (lf 8560262104693537964044) (lf 128107668906183) (lf 128107668906183)) (lf 7047274569) (lf 123157785346106)) (node (node (lf 102266125508770) (lf 134701315031078) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040845519) (lf 936845484885409814) (lf 16040845519) (lf 16040845519)) (lf 1728691) (lf 7822284278442500816950))) (node (node (node (lf 647185) (lf 125358956118106) (lf 647185) (lf 647185)) (node (lf 12953526455) (lf 1103500669249847366) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 7674638258362913259556) (lf 136904298930377) (lf 136904298930377)) (lf 3195163)) (node (node (lf 1269787) (lf 1130525561656688652) (lf 1269787) (lf 1269787)) (node (lf 15235342531) (lf 936825693675896844) (lf 15235342531) (lf 15235342531)) (lf 811043) (lf 8264916049926136627228)) (node (node (lf 3422871587) (lf 1130522264061280282) (lf 3422871587) (lf 3422871587)) (node (lf 6107553867) (lf 7969732111551181389844) (lf 6107553867) (lf 6107553867)) (lf 7449698347) (lf 125358016593996)) (node (node (lf 95119232770189) (lf 138001058709546) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 936859778536783894) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 66528373178456) (lf 8265006138411358617658))))) (node (node (node (node (node (lf 286725) (lf 8265042167208377647162) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 1130517867088445482) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1071971067906097174) (lf 1728595) (lf 1728595)) (lf 9445854497302812360888)) (node (node (lf 1302673) (lf 136354475212896) (lf 1302673) (lf 1302673)) (node (lf 1531963) (lf 1130534361642156102) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 8560199067492894195748) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 50031738707987) (lf 1130488178797658132) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530505150531) (lf 693631312992616460) (lf 55530505150531) (lf 55530505150531)) (lf 15504007331) (lf 8043600157037493141532)) (node (node (lf 12013838499) (lf 134701180551200) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300482) (lf 7010555462912068419604) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906676909) (lf 125358553464916))) (node (node (node (lf 2483101701) (lf 9150503900445091135552) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 1130517867491098672) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547396) (lf 8191210137324945391642) (lf 48384216547396) (lf 48384216547396)) (lf 1941725)) (node (node (lf 11879456909) (lf 1103473177297993736) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 1130534362850115672) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 8781541988576371720240) (lf 14832853197) (lf 14832853197)) (lf 3244337)) (node (node (lf 1286173) (lf 1103492969312894996) (lf 1286173) (lf 1286173)) (node (lf 15503794375) (lf 8560054939110678544396) (lf 15503794375) (lf 15503794375)) (lf 57731273252903) (lf 116558702215196)) (node (node (lf 94569074278532) (lf 138003608223776) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323533) (lf 7969903248337021779988) (lf 130306155323533) (lf 130306155323533)) (lf 7449944113) (lf 7084387488397454164012))) (node (node (node (lf 145136608681988) (lf 123158724870216) (lf 145136608681988) (lf 145136608681988)) (node (lf 12550856883) (lf 138003608961118) (lf 12550856883) (lf 12550856883)) (node (lf 122060287918278) (lf 127555697704992) (lf 122060287918278) (lf 122060287918278)) (lf 3178761)) (node (node (lf 1220629) (lf 1103509461182251016) (lf 1220629) (lf 1220629)) (node (lf 864796144299327646) (lf 972878683709308936) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025195679) (lf 1071965570347876420) (lf 123710025195679) (lf 123710025195679)) (lf 3178833)) (node (node (lf 8117414155484147122316) (lf 134701985955862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874309) (lf 999876089398984716) (lf 57729796874309) (lf 57729796874309)) (lf 135805189808295) (lf 112162400469046)) (node (node (lf 126456052375714) (lf 1103496268921569316) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 118753161642006) (lf 7449731143) (lf 7449731143)) (lf 2007251) (lf 9150611975841031946284))) (node (node (node (lf 95118293082253) (lf 9150621000632472748108) (lf 95118293082253) (lf 95118293082253)) (node (lf 531458844581576742) (lf 134704133701700) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101272265) (lf 1071971067906097184) (lf 15101272265) (lf 15101272265)) (lf 3326223)) (node (node (lf 152835740385303) (lf 1130500272888872972) (lf 152835740385303) (lf 152835740385303)) (node (lf 1153027620231151792) (lf 7674512144379207122956) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1013431976714764496) (lf 102265050841116)) (node (node (lf 122058542669978) (lf 137999044313114) (lf 122058542669978) (lf 122058542669978)) (node (lf 128107132035209) (lf 7010456383720266088468) (lf 128107132035209) (lf 128107132035209)) (lf 136904835916005) (lf 119859653066816)) (node (node (lf 24741897609229) (lf 1103496269055787046) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448841) (lf 118759604551702) (lf 5436448841) (lf 5436448841)) (lf 2023543) (lf 8265096208204882935862)))) (node (node (node (node (lf 548899) (lf 116560715481146) (lf 548899) (lf 548899)) (node (lf 8707655931444491223180) (lf 1130531061228175402) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 855768595756744730) (lf 1745107) (lf 1745107)) (lf 2056379)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (node (lf 34088820293658) (lf 1103509465611436106) (lf 34088820293658) (lf 34088820293658)) (node (lf 50033282596890) (lf 7305703380186586021930) (lf 50033282596890) (lf 50033282596890)) (lf 3195173)) (node (node (lf 10404369013426501148690) (lf 1130494775867523092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 55531042086981) (lf 76970377609228) (lf 55531042086981) (lf 55531042086981)) (lf 57181383442500) (lf 7527109337371195686940)) (node (node (lf 15235080355) (lf 134701985955872) (lf 15235080355) (lf 15235080355)) (node (lf 119860593516738) (lf 101165002424340) (lf 119860593516738) (lf 119860593516738)) (lf 909415) (lf 123159932829786))) (node (node (node (lf 4630618117) (lf 116561118134336) (lf 4630618117) (lf 4630618117)) (node (lf 4362477613) (lf 1130531061630828592) (lf 4362477613) (lf 4362477613)) (node (lf 1098999269854716114) (lf 855774093314916384) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 17249018081)) (node (node (lf 14027202705) (lf 1130500272620437512) (lf 14027202705) (lf 14027202705)) (node (lf 35738356244535) (lf 1130534363923857512) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 114361557975108) (lf 15101304989) (lf 15101304989)) (lf 3277119)) (node (node (lf 18143888187405) (lf 1103500665894404116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 7969786150348663422988) (lf 1646665) (lf 1646665)) (lf 128108608643271) (lf 125354795368476)) (node (node (lf 125355869642884) (lf 1130494776941264932) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854109071898132620) (lf 8560262109091584475156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7382827056) (lf 7822320301741961707564))) (node (node (node (lf 145140366835721) (lf 9150620998433449492552) (lf 145140366835721) (lf 145140366835721)) (node (lf 12550824083) (lf 1130512370872401982) (lf 12550824083) (lf 12550824083)) (node (lf 135254830104774) (lf 972881979022753824) (lf 135254830104774) (lf 135254830104774)) (lf 3293449)) (node (node (lf 10182981046450943836164) (lf 1103463281961631756) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015844192414) (lf 666609712141336588) (lf 105015844192414) (lf 105015844192414)) (node (lf 14967070879) (lf 8191291228506517274698) (lf 14967070879) (lf 14967070879)) (lf 3178841)) (node (node (lf 2214846487) (lf 138001460477974) (lf 2214846487) (lf 2214846487)) (node (lf 57729259970569) (lf 7969885229540465754124) (lf 57729259970569) (lf 57729259970569)) (lf 9076843046387410583718) (lf 125356540198966)) (node (node (lf 3959791659) (lf 1103512761596231716) (lf 3959791659) (lf 3959791659)) (node (lf 14966989007) (lf 792723697592205334) (lf 14966989007) (lf 14966989007)) (lf 2023635) (lf 7084387493895012302902))) (node (node (node (lf 112711552835717) (lf 8412724220483030745172) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091751) (lf 138003608223812) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777865) (lf 828755800930730020) (lf 1777865) (lf 1777865)) (lf 3162391)) (node (node (lf 14564139157) (lf 137998105083916) (lf 14564139157) (lf 14564139157)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (lf 1153045214430691536) (lf 119857237147676)) (node (node (lf 10625612834976808796176) (lf 1130500273828397082) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1044949476249747592) (lf 81368424120340) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1117020816129425608) (lf 116561655005256)) (node (node (lf 24741830492172) (lf 1130525563401519142) (lf 24741830492172) (lf 24741830492172)) (node (lf 114912858317001) (lf 1071961172301299734) (lf 114912858317001) (lf 114912858317001)) (lf 16712130791) (lf 119858981978166)))) (node (node (node (node (lf 1597573) (lf 8412724206189379584058) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1103486374122078256) (lf 3288719403) (lf 3288719403)) (node (lf 1794259) (lf 6272631660065350516762) (lf 1794259) (lf 1794259)) (lf 2056381)) (node (node (lf 5435957261) (lf 1130484879457419272) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 1103503968455868496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610245001371) (lf 1044936280029069354) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 120409073885339) (lf 1130500273425743892) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468216364308684866) (lf 7010501415318493364236) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1099008067021611234) (lf 8265006121918684200988)) (node (node (lf 1351717) (lf 138001460477984) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 891794094777991188) (lf 42336231399437) (lf 42336231399437)) (lf 7449927759) (lf 1835104))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (node (lf 12886352044) (lf 16443179076) (lf 12886352044) (lf 12886352044)) (node (lf 1098999269854716052) (lf 972870983906312224) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 3187075)) (node (node (lf 1812111379) (lf 134699301765128) (lf 1812111379) (lf 1812111379)) (node (lf 96111964126363120197550110) (lf 972852292208476168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 936859785516154954) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 17594132365324) (lf 1130531059751780372) (lf 17594132365324) (lf 17594132365324)) (node (lf 40136939708425) (lf 891813890684928012) (lf 40136939708425) (lf 40136939708425)) (lf 135805324288199) (lf 112161729380396)) (node (node (lf 1324114369164140578) (lf 134702523777060) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 5436465227) (lf 855768595756695574) (lf 5436465227) (lf 5436465227)) (lf 974931) (lf 9150503889449974857772))) (node (node (node (lf 109960827576452) (lf 116561923440716) (lf 109960827576452) (lf 109960827576452)) (node (lf 3355738132) (lf 1130522266477199422) (lf 3355738132) (lf 3355738132)) (node (lf 66526426865737) (lf 127550328700960) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 10537312389) (lf 1130488178260787212) (lf 10537312389) (lf 10537312389)) (node (lf 4362584096) (lf 6124985642184786214924) (lf 4362584096) (lf 4362584096)) (node (lf 53332690018337) (lf 8781695128555888640080) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 4228112411) (lf 138002668584982) (lf 4228112411) (lf 4228112411)) (node (lf 119311039013063) (lf 7969930265536739541004) (lf 119311039013063) (lf 119311039013063)) (lf 7047274597) (lf 105565599039546)) (node (node (lf 102266125508770) (lf 1130500274633703462) (lf 102266125508770) (lf 102266125508770)) (node (lf 16040714443) (lf 1071950177184858134) (lf 16040714443) (lf 16040714443)) (lf 2056371) (lf 8412553067204515938358))) (node (node (node (lf 918828891648401540) (lf 126458065109076) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287311026) (lf 1130514570432561222) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 136903762026697) (lf 8560054952304818077732) (lf 136903762026697) (lf 136903762026697)) (lf 3293463)) (node (node (lf 14497022100) (lf 1103496267310956556) (lf 14497022100) (lf 14497022100)) (node (lf 6644359235) (lf 855760899175268364) (lf 6644359235) (lf 6644359235)) (lf 6778806339) (lf 136349911810076)) (node (node (lf 2617548835) (lf 1130512368456482842) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1044916484389994516) (lf 1663051) (lf 1663051)) (lf 136355080093896) (lf 1638472)) (node (node (lf 97318390292621) (lf 1130534359494672422) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 127550328700950) (lf 123709085556881) (lf 123709085556881)) (lf 16577781943) (lf 136351656640566)))) (node (node (node (node (lf 106663500726404) (lf 126456320278586) (lf 106663500726404) (lf 106663500726404)) (node (lf 3154468903) (lf 1103490772168654896) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 7969786158045244817434) (lf 14698569875) (lf 14698569875)) (lf 2105533)) (node (node (lf 3288604689) (lf 1130488177992351752) (lf 3288604689) (lf 3288604689)) (node (lf 9224227823600260169882) (lf 1130534362313244752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224362949183415074970) (lf 1044936280431722544) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195179)) (node (node (lf 981871590655615122) (lf 1130507970007253012) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1468229558850871362) (lf 7969741114352389636108) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1099008067021611172) (lf 7822338307344378200092)) (node (node (lf 6778298373) (lf 134704133701664) (lf 6778298373) (lf 6778298373)) (node (lf 43985633050636) (lf 1071938082557165588) (lf 43985633050636) (lf 43985633050636)) (lf 1958094) (lf 136354877866086))) (node (node (node (lf 11074117765) (lf 8043699260418551283784) (lf 11074117765) (lf 11074117765)) (node (lf 450611) (lf 134704134553680) (lf 450611) (lf 450611)) (node (lf 16577667271) (lf 972874282441244704) (lf 16577667271) (lf 16577667271)) (lf 3252619)) (node (node (lf 14161191059) (lf 1103496267042521096) (lf 14161191059) (lf 14161191059)) (node (lf 106115691405495) (lf 972852292208558088) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913153249393756454942) (lf 1071984267011932264) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743)) (node (node (lf 846763051944411276) (lf 134701180551190) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745223) (lf 1044936278015803404) (lf 57730333745223) (lf 57730333745223)) (lf 127008828350631) (lf 126455380754476)) (node (node (lf 12215181474) (lf 137999715696676) (lf 12215181474) (lf 12215181474)) (node (lf 5302214727) (lf 96760244731926) (lf 5302214727) (lf 5302214727)) (lf 64877763379250) (lf 116559775957036))) (node (node (node (lf 9887652997286160605188) (lf 123158993305676) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307680279) (lf 1130534361105285182) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272277) (lf 1071965570347876384) (lf 15101272277) (lf 15101272277)) (lf 3211535)) (node (node (lf 954848892909928580) (lf 1130493675819008012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 141300197695665) (lf 7010429357724455305228) (lf 141300197695665) (lf 141300197695665)) (lf 53332622835744) (lf 3187075)) (node (node (lf 6375858207) (lf 134705744510998) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125705) (lf 8560289126291302236172) (lf 119310502125705) (lf 119310502125705)) (lf 8121032805) (lf 126456320278586)) (node (node (lf 12483649698) (lf 137999849914406) (lf 12483649698) (lf 12483649698)) (node (lf 8781650092566125297862) (lf 972874282441244694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9224480056518695862450) (lf 105565330604086))) (node (node (node (lf 385055) (lf 126458467762266) (lf 385055) (lf 385055)) (node (lf 136902151184567) (lf 1130525565549002822) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101272265) (lf 7969786163542802956324) (lf 15101272265) (lf 15101272265)) (lf 3244315)) (node (node (lf 50029859676187) (lf 1103509461450686476) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161633475) (lf 972854491231731724) (lf 14161633475) (lf 14161633475)) (lf 15504023779) (lf 9150359765465805717532)) (node (node (lf 6644097059) (lf 1130525562596212762) (lf 6644097059) (lf 6644097059)) (node (lf 6107521091) (lf 8560027921910960783380) (lf 6107521091) (lf 6107521091)) (lf 7382777930) (lf 136353133035596)) (node (node (lf 130303739125925) (lf 1130507971483648042) (lf 130303739125925) (lf 130303739125925)) (node (lf 941365585509941392) (lf 1044946171204288534) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121139304) (lf 8412580091001303466042))))) (node (node (node (node (node (lf 548869) (lf 109963645616186) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 1130522265135022122) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1044953867785797654) (lf 6107603027) (lf 6107603027)) (lf 9445854497302812229816)) (node (node (lf 1695889) (lf 9150621013826612281444) (lf 1695889) (lf 1695889)) (node (lf 34638576115739) (lf 1130517869235929162) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 8560226089090658467876) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 10404224882845128286226) (lf 134700106776596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 46734412161093) (lf 7969687071156861091852) (lf 46734412161093) (lf 46734412161093)) (lf 1035953273856082082) (lf 8486322014807327686684)) (node (node (lf 15235063971) (lf 137999715434528) (lf 15235063971) (lf 15235063971)) (node (lf 981897982156300482) (lf 792714902841458708) (lf 981897982156300482) (lf 981897982156300482)) (lf 15906480301) (lf 126458065109076))) (node (node (node (lf 4630585349) (lf 112163071557696) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 1103500667773452336) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547348) (lf 7969903251635556663322) (lf 48384216547348) (lf 48384216547348)) (lf 1941693)) (node (node (lf 14026940557) (lf 1130494775062216712) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 1103509466953613406) (lf 12953559197) (lf 12953559197)) (node (lf 14832853149) (lf 7969930285327948841008) (lf 14832853149) (lf 14832853149)) (lf 3260721)) (node (node (lf 18143888236565) (lf 1130514567077117972) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503777987) (lf 8781415867995595816972) (lf 15503777987) (lf 15503777987)) (lf 61029808365607) (lf 119857237147676)) (node (node (lf 125355869642914) (lf 134705744511008) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472298815690) (lf 7969930269934786052116) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 7449747505) (lf 8043618180232095678508))) (node (node (node (lf 1188989885118226436) (lf 8486529204579442917448) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12282388643) (lf 134705745166440) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153938) (lf 104458168549408) (lf 135254830153938) (lf 135254830153938)) (lf 3211529)) (node (node (lf 1946329107) (lf 1130531058946473992) (lf 1946329107) (lf 1946329107)) (node (lf 105565935583414) (lf 855758700554993672) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101321423) (lf 972891874627551300) (lf 15101321423) (lf 15101321423)) (lf 3244369)) (node (node (lf 990895282651824268) (lf 138000520839190) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535120437257) (lf 1044912086343778316) (lf 44535120437257) (lf 44535120437257)) (lf 9076870068535266394310) (lf 116560447045686)) (node (node (lf 1400875) (lf 1103500666968145956) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 122052099178518) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 125355869110316))) (node (node (node (lf 112710479126669) (lf 126457528238156) (lf 112710479126669) (lf 112710479126669)) (node (lf 531458844581576726) (lf 138002668585028) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 16711950553) (lf 1044953867785797664) (lf 16711950553) (lf 16711950553)) (lf 3178773)) (node (node (lf 1252030385236402194) (lf 134702523580428) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1153027620231119024) (lf 7969660049559096819724) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1153045214564942040) (lf 105563585773596)) (node (node (lf 53330676293663) (lf 1130493676758532122) (lf 53330676293663) (lf 53330676293663)) (node (lf 128107668906121) (lf 7969687075554907602964) (lf 128107668906121) (lf 128107668906121)) (lf 128108608659657) (lf 136352327729216)) (node (node (lf 26941055082509) (lf 1130517866820010022) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223437) (lf 127555697704982) (lf 6510223437) (lf 6510223437)) (lf 8121147495) (lf 9150539923744552026166)))) (node (node (node (node (lf 1161964990027153412) (lf 8265123232001670463546) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 8707709976289488486540) (lf 1130534359763107882) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 84666959003674) (lf 14698586323) (lf 14698586323)) (lf 2105595)) (node (node (lf 1140957193) (lf 1103458883646619656) (lf 1140957193) (lf 1140957193)) (node (lf 32438948806682) (lf 1130531063375659082) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610379350171) (lf 7674638261661448142890) (lf 122610379350171) (lf 122610379350171)) (lf 3162407)) (node (node (lf 102815008792731) (lf 1103475377126588436) (lf 102815008792731) (lf 102815008792731)) (node (lf 46734412128261) (lf 972854491231813644) (lf 46734412128261) (lf 46734412128261)) (lf 57181383442468) (lf 8043618171436002656284)) (node (node (lf 12013887651) (lf 138000520839200) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 936849887495585812) (lf 1679437) (lf 1679437)) (lf 909391) (lf 1785946))) (node (node (node (lf 2483200005) (lf 8265123235300205346880) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681342992) (lf 1103512762401538096) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 972867685371379744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249018049)) (node (node (lf 936845489248239752) (lf 134702523547656) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35738356244527) (lf 5460866824533992112136) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 118759604551748) (lf 14832804045) (lf 14832804045)) (lf 3309887)) (node (node (lf 17594132414484) (lf 1130522263658627092) (lf 17594132414484) (lf 17594132414484)) (node (lf 44535120453701) (lf 8560081960708442816524) (lf 44535120453701) (lf 44535120453701)) (lf 128108608643239) (lf 126454307012636)) (node (node (lf 56628540203047) (lf 1130496975964553252) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097464460) (lf 8560289130689348747284) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7382630448) (lf 8265042159511796252716))) (node (node (node (lf 9731907717) (lf 126457259802696) (lf 9731907717) (lf 9731907717)) (node (lf 3422855189) (lf 1130514569895690302) (lf 3422855189) (lf 3422855189)) (node (lf 1777753) (lf 999903577189629984) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 10537312403) (lf 1130484879725854732) (lf 10537312403) (lf 10537312403)) (node (lf 1581121) (lf 5682263784414951669772) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 8781587038866296668234) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342681)) (node (node (lf 4228128799) (lf 16844881942) (lf 4228128799) (lf 4228128799)) (node (lf 48933703852041) (lf 8781541968785162420236) (lf 48933703852041) (lf 48933703852041)) (lf 9076870068535266164902) (lf 126456051843126)) (node (node (lf 3959808043) (lf 1130534359360454692) (lf 3959808043) (lf 3959808043)) (node (lf 16040730831) (lf 101166075904022) (lf 16040730831) (lf 16040730831)) (lf 2023603) (lf 7527109351664846848054))) (node (node (node (lf 112711552966797) (lf 9150593983432754987092) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 134705744511044) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040025) (lf 765702101170208804) (lf 2040025) (lf 2040025)) (lf 3211543)) (node (node (lf 14564139145) (lf 1103490769752735756) (lf 14564139145) (lf 14564139145)) (node (lf 5033730115) (lf 738667307118805004) (lf 5033730115) (lf 5033730115)) (lf 1859683) (lf 123155772080156)) (node (node (lf 10625756950164884652048) (lf 138001058578458) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1044953874296258696) (lf 891794094777696276) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 136355080093924) (lf 123158724870216)) (node (node (lf 26391299260428) (lf 1103509463195516966) (lf 26391299260428) (lf 26391299260428)) (node (lf 123709085573325) (lf 111055641018390) (lf 123709085573325) (lf 123709085573325)) (lf 2040055) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 9150593969139103825978) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1130507971886301232) (lf 3288719399) (lf 3288719399)) (node (lf 1728707) (lf 6493992588950267789338) (lf 1728707) (lf 1728707)) (lf 2105589)) (node (node (lf 2214731785) (lf 134699301388296) (lf 2214731785) (lf 2214731785)) (node (lf 9224227824150620029082) (lf 1130525566220091472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 8781541985277836836906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309863)) (node (node (lf 120409073901723) (lf 134702523645972) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736546106405347394) (lf 7969732107153134878732) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 9003074085041039229092) (lf 105563585773596)) (node (node (lf 3020202019) (lf 16844881952) (lf 3020202019) (lf 3020202019)) (node (lf 44535388872717) (lf 972858889278619668) (lf 44535388872717) (lf 44535388872717)) (lf 16040902862) (lf 126459138850916))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (node (lf 11879678096) (lf 134703463465030) (lf 11879678096) (lf 11879678096)) (node (lf 14967054547) (lf 1071950177184858144) (lf 14967054547) (lf 14967054547)) (lf 3195139)) (node (node (lf 1812127763) (lf 1103490769484300296) (lf 1812127763) (lf 1812127763)) (node (lf 11732417495893935505438) (lf 7010456377123196321800) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034767) (lf 1044946176573243466) (lf 53332690034767) (lf 53332690034767)) (lf 3162439)) (node (node (lf 86322065875085) (lf 1130534358286712852) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852103) (lf 909828289194442764) (lf 48933703852103) (lf 48933703852103)) (lf 128108608413863) (lf 116559775957036)) (node (node (lf 1324114369164197927) (lf 138001058660388) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 5436465223) (lf 972862187813158934) (lf 5436465223) (lf 5436465223)) (lf 974899) (lf 112161729380396))) (node (node (node (lf 1155085) (lf 119860458373196) (lf 1155085) (lf 1155085)) (node (lf 294932) (lf 1130525565012131902) (lf 294932) (lf 294932)) (node (lf 66526963769417) (lf 130849266237472) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 14295474325) (lf 134699569905676) (lf 14295474325) (lf 14295474325)) (node (lf 4362469408) (lf 6272559594774731063308) (lf 4362469408) (lf 4362469408)) (node (lf 53332689952801) (lf 8560289168072744091736) (lf 53332689952801) (lf 53332689952801)) (lf 3342687)) (node (node (lf 6375596059) (lf 134704670638102) (lf 6375596059) (lf 6375596059)) (node (lf 128107132035271) (lf 8560226075896518934540) (lf 128107132035271) (lf 128107132035271)) (lf 66527500755045) (lf 116560715481146)) (node (node (lf 11544125602) (lf 138001058676774) (lf 11544125602) (lf 11544125602)) (node (lf 14966972615) (lf 855780690384781334) (lf 14966972615) (lf 14966972615)) (lf 1859795) (lf 8486340043499488362550))) (node (node (node (lf 253969) (lf 136353669906516) (lf 253969) (lf 253969)) (node (lf 1107986675685277862) (lf 1103496271203270726) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564368585) (lf 828759099465662500) (lf 14564368585) (lf 14564368585)) (lf 3326231)) (node (node (lf 14497022088) (lf 1130517865075179532) (lf 14497022088) (lf 14497022088)) (node (lf 13624729795) (lf 76970377527308) (lf 13624729795) (lf 13624729795)) (lf 843875) (lf 1277980)) (node (node (lf 2885984291) (lf 1130514567479771162) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 1071938082556870676) (lf 50032947060803) (lf 50032947060803)) (lf 136355080077512) (lf 116561923440716)) (node (node (lf 130304007577771) (lf 1103478677137915946) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 130849266237462) (lf 123709085524113) (lf 123709085524113)) (lf 2023607) (lf 7379562422871689527354)))) (node (node (node (node (lf 1089541) (lf 136351925076026) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1130512369932877872) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 972878684917268506) (lf 1744981) (lf 1744981)) (lf 2007277)) (node (node (lf 5436088337) (lf 137997836353544) (lf 5436088337) (lf 5436088337)) (node (lf 12953559227) (lf 1103503968992739416) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 7969849220534656024624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244331)) (node (node (lf 981886983952629915) (lf 134700107071508) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 13490512067) (lf 6494019602851450667020) (lf 13490512067) (lf 13490512067)) (lf 1892455) (lf 8265060165114212745244)) (node (node (lf 10773348923200854310916) (lf 138002668584992) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130306155323595) (lf 7674737328758622568468) (lf 130306155323595) (lf 130306155323595)) (lf 16040902862) (lf 1884262))) (node (node (node (lf 11074183301) (lf 112163608428616) (lf 11074183301) (lf 11074183301)) (node (lf 483379) (lf 138002669437008) (lf 483379) (lf 483379)) (node (lf 14967005383) (lf 1071953475719790624) (lf 14967005383) (lf 14967005383)) (lf 3260675)) (node (node (lf 12013756563) (lf 1130517864806744072) (lf 12013756563) (lf 12013756563)) (node (lf 106115691405471) (lf 7969732104954111623176) (lf 106115691405471) (lf 106115691405471)) (node (lf 1576312652513787934) (lf 7969930293024530235454) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3293511)) (node (node (lf 990878240020267148) (lf 137999715434518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964745) (lf 1071957875780075532) (lf 48933166964745) (lf 48933166964745)) (lf 135805726941383) (lf 136350985551916)) (node (node (lf 15436406946) (lf 1103490771363348516) (lf 15436406946) (lf 15436406946)) (node (lf 6375989323) (lf 104457765650454) (lf 6375989323) (lf 6375989323)) (lf 2023669) (lf 119858310889516))) (node (node (node (lf 9887797112474236461060) (lf 8486529206778466173004) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 34638307581975) (lf 134703462531140) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 972888576092618784) (lf 14564368585) (lf 14564368585)) (lf 3244303)) (node (node (lf 1252030385236402194) (lf 1130494775330652172) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 869299194305118384) (lf 666609715228344332) (lf 869299194305118384) (lf 869299194305118384)) (lf 53332220182560) (lf 3219847)) (node (node (lf 12819095707) (lf 138004279394326) (lf 12819095707) (lf 12819095707)) (node (lf 128106595147913) (lf 792714901499068436) (lf 128106595147913) (lf 128106595147913)) (lf 7047258185) (lf 136351925076026)) (node (node (lf 1417261) (lf 1103490771497566246) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1071953475719790614) (lf 1712209) (lf 1712209)) (lf 2040053) (lf 109963377180726))) (node (node (node (lf 647199) (lf 136354072559706) (lf 647199) (lf 647199)) (node (lf 16711622839) (lf 1103509465343000646) (lf 16711622839) (lf 16711622839)) (node (lf 16711950553) (lf 8560081973902582349860) (lf 16711950553) (lf 16711950553)) (lf 3277083)) (node (node (lf 50029725442067) (lf 1103512759985618956) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 1044912086343401484) (lf 15235375299) (lf 15235375299)) (lf 15369789635) (lf 94568469331996)) (node (node (lf 3615787041520735256611) (lf 1103509462390210586) (lf 3615787041520735256611) (lf 3615787041520735256611)) (node (lf 12175256455500821782594) (lf 6494019607249497178132) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 7382777898) (lf 1671244)) (node (node (lf 103915460059277) (lf 138000118349866) (lf 103915460059277) (lf 103915460059277)) (node (lf 1008921229322190992) (lf 1071967769371164694) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8121139288) (lf 8486367067296275890234))))) (node (node (node (node (node (lf 286739) (lf 112162668904506) (lf 286739) (lf 286739)) (node (lf 6936768500368374268044) (lf 1130525563669954602) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 1071975465952673814) (lf 5704933443) (lf 5704933443)) (lf 9187586568371679461560)) (node (node (lf 1695903) (lf 126459138850916) (lf 1695903) (lf 1695903)) (node (lf 34638576050203) (lf 1130522267282505802) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083914) (lf 828759099868315690) (lf 51683154083914) (lf 51683154083914)) (lf 3277089)) (node (node (lf 10404368998033204142098) (lf 137998641659924) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 55530505183301) (lf 792710503452639244) (lf 55530505183301) (lf 55530505183301)) (lf 1876069) (lf 100066027552796)) (node (node (lf 11476983971) (lf 137999849668640) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532354) (lf 7969786154746709934100) (lf 113263389532354) (lf 113263389532354)) (lf 130307430383788) (lf 136353669906516))) (node (node (node (lf 1409392645) (lf 8265096213702441074752) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 1130525564072607792) (lf 1450033) (lf 1450033)) (node (lf 46734747664404) (lf 8781623041275036631066) (lf 46734747664404) (lf 46734747664404)) (lf 1810621)) (node (node (lf 11879456905) (lf 1130496974085505032) (lf 11879456905) (lf 11879456905)) (node (lf 12684992669) (lf 1130534363252768862) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 8781623053369664536624) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 18143888236557) (lf 1103496267847827476) (lf 18143888236557) (lf 18143888236557)) (node (lf 15503843527) (lf 7010555458514021908492) (lf 15503843527) (lf 15503843527)) (lf 65428391780391) (lf 8412724189696705167388)) (node (node (lf 1026915284114751620) (lf 138004682096672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990906280989769868) (lf 8781587009179482718228) (lf 990906280989769868) (lf 990906280989769868)) (lf 7047094321) (lf 102266124582956))) (node (node (node (lf 1188989885118226436) (lf 9150611991234194735176) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12282388627) (lf 138004682702958) (lf 12282388627) (lf 12282388627)) (node (lf 135254427451590) (lf 891817184522125344) (lf 135254427451590) (lf 135254427451590)) (lf 3227913)) (node (node (lf 5704425491) (lf 1103512759717183496) (lf 5704425491) (lf 5704425491)) (node (lf 105565935583390) (lf 972852292208853000) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321375) (lf 1071971067906097220) (lf 15101321375) (lf 15101321375)) (lf 3260753)) (node (node (lf 1302559) (lf 16443179030) (lf 1302559) (lf 1302559)) (node (lf 57730333745221) (lf 1071933684510654476) (lf 57730333745221) (lf 57730333745221)) (lf 9076870068535266394278) (lf 119858981978166)) (node (node (lf 3154485291) (lf 1130525563267301412) (lf 3154485291) (lf 3154485291)) (node (lf 14027448523) (lf 127550328406038) (lf 14027448523) (lf 14027448523)) (lf 2056439) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 136353133035596) (lf 95118293049477) (lf 95118293049477)) (node (lf 531454995955236886) (lf 134704670638148) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1843417) (lf 1071975465952673824) (lf 1843417) (lf 1843417)) (lf 3195157)) (node (node (lf 12416360585) (lf 138001058463756) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620096901296) (lf 8191020978444014092300) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 1153045214564942032) (lf 109961632350236)) (node (node (lf 53330676293661) (lf 1130494776270176282) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874766045382) (lf 8781343814799604269076) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 136904835915977) (lf 1572928)) (node (node (lf 26391299309604) (lf 1103500667102363686) (lf 26391299309604) (lf 26391299309604)) (node (lf 6510223433) (lf 130854232637462) (lf 6510223433) (lf 6510223433)) (lf 8121147447) (lf 116560447045686)))) (node (node (node (node (lf 1204357) (lf 9150566947541339553850) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 134702523875376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 972862187813208090) (lf 14295916739) (lf 14295916739)) (lf 2056429)) (node (node (lf 2214731789) (lf 1130480481410842632) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276699) (lf 1130534361910591562) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 7969786166841337839658) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 102814874558611) (lf 1130496974890811412) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926681079912863791333380) (lf 1044912086343483404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 55531914428452) (lf 102265050841116)) (node (node (lf 15235113123) (lf 16443179040) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1044936278552674324) (lf 44535388921925) (lf 44535388921925)) (lf 909359) (lf 125359358771296))) (node (node (node (lf 4630683653) (lf 119859653066816) (lf 4630683653) (lf 4630683653)) (node (lf 106114751766673) (lf 1130534360165761072) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109332) (lf 1044925280483049504) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 17248821441)) (node (node (lf 1204243) (lf 138001058430984) (lf 1204243) (lf 1204243)) (node (lf 35738356211759) (lf 7010393326728413020168) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 127555697705028) (lf 14832803997) (lf 14832803997)) (lf 3350935)) (node (node (lf 17594132414476) (lf 1130525562193559572) (lf 17594132414476) (lf 17594132414476)) (node (lf 48933166964805) (lf 8781442889593360089100) (lf 48933166964805) (lf 48933166964805)) (lf 131407277777095) (lf 136349911810076)) (node (node (lf 1324087980348203042) (lf 1103478676735262756) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1062970472298815628) (lf 8781695095570539806740) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 6979977264) (lf 9150485875051465343020))) (node (node (node (lf 13490004101) (lf 136352864600136) (lf 13490004101) (lf 13490004101)) (node (lf 409636) (lf 1130517868430622782) (lf 409636) (lf 409636)) (node (lf 53332287332425) (lf 118753161936928) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 14295408787) (lf 137998104707084) (lf 14295408787) (lf 14295408787)) (node (lf 35738356162593) (lf 666609712812425228) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 8560262142076933308496) (lf 1843297) (lf 1843297)) (lf 3162463)) (node (node (lf 6375612447) (lf 138001997414422) (lf 6375612447) (lf 6375612447)) (node (lf 57729796874249) (lf 7674755338759085572108) (lf 57729796874249) (lf 57729796874249)) (lf 9076870067985174806694) (lf 136351656640566)) (node (node (lf 10994520702001000833058) (lf 1130496976098770982) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13893198023) (lf 1044925280483049494) (lf 13893198023) (lf 13893198023)) (lf 2056419) (lf 8043618185729653817398))) (node (node (node (lf 774704907479523460) (lf 123159530176596) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 105015642841255) (lf 134706147213380) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709622493385) (lf 7674611236765148987428) (lf 123709622493385) (lf 123709622493385)) (lf 3227927)) (node (node (lf 12349243528) (lf 1130512367516958732) (lf 12349243528) (lf 12349243528)) (node (lf 5033746499) (lf 765688905285681164) (lf 5033746499) (lf 5033746499)) (lf 6913040483) (lf 125354795368476)) (node (node (lf 10625756967207516225552) (lf 1130507970409906202) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8560262142083443769480) (lf 936830091722489876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 128108541542600) (lf 125357748158536)) (node (node (lf 97318390292645) (lf 1130531060959739942) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573321) (lf 114354578554902) (lf 123709085573321) (lf 123709085573321)) (lf 16712130743) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 134701986119728) (lf 4228259887) (lf 4228259887)) (node (lf 1728659) (lf 7969741122048971030554) (lf 1728659) (lf 1728659)) (lf 2105581)) (node (node (lf 3288473609) (lf 137997836271624) (lf 3288473609) (lf 3288473609)) (node (lf 9224227824150619963546) (lf 1103509466014089296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 7674755355251759988778) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326247)) (node (node (lf 120409073868947) (lf 138001058529300) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468229558448218178) (lf 8560027917512914272268) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 1099005867797004452) (lf 7527172387765978988572)) (node (node (lf 6778298403) (lf 138001997414432) (lf 6778298403) (lf 6778298403)) (node (lf 43985633099844) (lf 999880487445495828) (lf 43985633099844) (lf 43985633099844)) (lf 1958118) (lf 136354743648356))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (node (lf 12886352016) (lf 138001998348358) (lf 12886352016) (lf 12886352016)) (node (lf 14564352199) (lf 855780690384781344) (lf 14564352199) (lf 14564352199)) (lf 3219847)) (node (node (lf 10403094675) (lf 1130512367248523272) (lf 10403094675) (lf 10403094675)) (node (lf 11732417495893667069982) (lf 7969687068957837836296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034719) (lf 972891881070067792) (lf 53332690034719) (lf 53332690034719)) (lf 3211591)) (node (node (lf 121506572230805) (lf 137999044263958) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874311) (lf 936849886958714892) (lf 57729796874311) (lf 57729796874311)) (lf 131407143526599) (lf 123156845821996)) (node (node (lf 10847144912193109418018) (lf 1130507971080994852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6376005711) (lf 999883785980035094) (lf 6376005711) (lf 6376005711)) (lf 811059) (lf 8265096202707324796972))) (node (node (node (lf 24740152582149) (lf 8412724216084984234060) (lf 24740152582149) (lf 24740152582149)) (node (lf 1499191) (lf 1103509464806129726) (lf 1499191) (lf 1499191)) (node (lf 1549291054346960968) (lf 936857579513495584) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3326221)) (node (node (lf 14295408773) (lf 137998104789004) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 6493920523659648335884) (lf 106115691389105) (lf 106115691389105)) (lf 53332287299617) (lf 3285391)) (node (node (lf 4228112407) (lf 138003205521430) (lf 4228112407) (lf 4228112407)) (node (lf 114912455614601) (lf 8781587004781436207116) (lf 114912455614601) (lf 114912455614601)) (lf 8121032807) (lf 119859250413626)) (node (node (lf 12483657899) (lf 1130507971215212582) (lf 12483657899) (lf 12483657899)) (node (lf 16040714439) (lf 96761587040278) (lf 16040714439) (lf 16040714439)) (lf 1859763) (lf 102266795671606))) (node (node (node (lf 385041) (lf 123159932829786) (lf 385041) (lf 385041)) (node (lf 1107989974220161190) (lf 1130517868967493702) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885013) (lf 792723698934480932) (lf 16711885013) (lf 16711885013)) (lf 3162395)) (node (node (lf 118759605043336) (lf 1103500665357533196) (lf 118759605043336) (lf 118759605043336)) (node (lf 14161600707) (lf 909804095509020684) (lf 14161600707) (lf 14161600707)) (lf 811075) (lf 8043555121041219354652)) (node (node (lf 2886000675) (lf 1130517866014703642) (lf 2886000675) (lf 2886000675)) (node (lf 6107537483) (lf 828752501322055700) (lf 6107537483) (lf 6107537483)) (lf 7449894987) (lf 123158993305676)) (node (node (lf 103915460059301) (lf 1130500274902138922) (lf 103915460059301) (lf 103915460059301)) (node (lf 1008921229322191048) (lf 972886377069330454) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2039929) (lf 8043645209526441345082)))) (node (node (node (node (lf 872488965) (lf 7822338327135587500096) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 1130514568956166192) (lf 7449468971) (lf 7449468971)) (node (lf 48933972369429) (lf 1044936278955327514) (lf 48933972369429) (lf 48933972369429)) (lf 2007261)) (node (node (lf 5436219409) (lf 1103472077786349576) (lf 5436219409) (lf 5436219409)) (node (lf 12685107373) (lf 1103509466550960216) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 936845484885573680) (lf 15101305051) (lf 15101305051)) (lf 3260715)) (node (node (lf 981886983818403986) (lf 137998641954836) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 13893181639) (lf 828755799320117260) (lf 13893181639) (lf 13893181639)) (lf 61029942616135) (lf 9150503880653881835548)) (node (node (lf 125905692565667) (lf 134704670638112) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912724082829) (lf 8781541973183208931348) (lf 114912724082829) (lf 114912724082829)) (lf 16040902862) (lf 2031736))) (node (node (node (lf 738671712145571973) (lf 116561655005256) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 417811) (lf 134704671424600) (lf 417811) (lf 417811)) (node (lf 16577716423) (lf 12348588064) (lf 16577716423) (lf 16577716423)) (lf 3318163)) (node (node (lf 14161240211) (lf 1103500665089097736) (lf 14161240211) (lf 14161240211)) (node (lf 106115691372703) (lf 7969759126551875895304) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 8191291221909447508030) (lf 15101321435) (lf 15101321435)) (lf 3342663)) (node (node (lf 990895282651873428) (lf 137999849668630) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259986953) (lf 7969849200743446724620) (lf 57729259986953) (lf 57729259986953)) (lf 135805726941351) (lf 1409068)) (node (node (lf 126456052375714) (lf 1130512369127571492) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731147) (lf 108856349032470) (lf 7449731147) (lf 7449731147)) (lf 2056437) (lf 9150593961442522431532))) (node (node (node (lf 9887797121270329483268) (lf 9150611993433217990732) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 65425170161703) (lf 138001997414468) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 972891874627551264) (lf 16711885013) (lf 16711885013)) (lf 3260687)) (node (node (lf 152834129715218) (lf 1130496974353940492) (lf 152834129715218) (lf 152834129715218)) (node (lf 9445602264933595545776) (lf 7305577262904345001996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025179345) (lf 94568469331996)) (node (node (lf 14966579355) (lf 138004682096662) (lf 14966579355) (lf 14966579355)) (node (lf 128107668971721) (lf 972858889278242836) (lf 128107668971721) (lf 128107668971721)) (lf 66527500738633) (lf 1523770)) (node (node (lf 26941055131685) (lf 1130512369261789222) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 108863999754262) (lf 53331750412361) (lf 53331750412361)) (lf 2007269) (lf 8486421108292781178934))) (node (node (node (lf 647215) (lf 125359358771296) (lf 647215) (lf 647215)) (node (lf 16711688377) (lf 1130531063107223622) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 7969849213937586257956) (lf 16711885001) (lf 16711885001)) (lf 3326235)) (node (node (lf 50031738724379) (lf 1130534357749841932) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064261315) (lf 1071933684510277644) (lf 1017928978064261315) (lf 1017928978064261315)) (lf 15369789603) (lf 6863008536317934354460)) (node (node (lf 11208532131) (lf 1130531060154433562) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 7969759133148945661972) (lf 120410416455883) (lf 120410416455883)) (lf 6577274922) (lf 119860995244116)) (node (node (lf 103915728511141) (lf 1130512369530224682) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322158224) (lf 972891874627551254) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8121024600) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p28581 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197269ac6130c1a182c69a4dc1810219746dfc63b0cde0392353c63f0d4d36f62d289769b6705440aa89589b5b001418a4d3b8c2618343058d3b1b5936be36d866a9a7734ec5238637028e05840ae8daf043e36cc4d8893d12ca26144e38dbb81360f146bc4db38c6e291c69d8daf043e05740b081470106184c30782091b6626344b58945144e0f146dc88ab006601cc6bc809d14460e7c2bc8a1e9b73008c04a8db7808602046a4cd490c8536ce31b8a471a7636bc0438db11b6536d652183c5010136ce30485a5147a15e46ab8a389b6309ac0dd4daf837609ac4fc467d8dae19f26d6c2c7059609ac1734dab80321824043838b1b1715e44a84d3b8c26183c52382090c6e34ec135873f1ada27e24ddc9bb11420ccc4df4d6d8c16072c3af4d3b802a35bc00c80110c26183c52382090c1618241628d3b05960b340378087028e0584091838b1ada25144a0893912b224f410c8d8a9adb35b42bc821f143e27044cc8a891b17077c04d83c51a9535b64c489f712d2281c500809b043202d41e28d8a948f182c6b546378c26183c3058d6d0c6e073452382091ad7061c0ed4a47839a351c5234d5d8a3a0c6a6a9c2cd02d5351e30582d704d60b120e6cd530399345e12b82cd1a2d07364f98d6d039a351c51781f3141a086c31b89cd02e6182c6d4815d12be260405a8d6b1aba0b126b5c2571ad536a630585d30b8e0b2c1638da785ae09d26a3c637139a27cc0b98d6d03ba351c6d2809b134d351e6a383b11a8202240b08aa69b4b085430580811a961974166863b058a1a4412b81ae8c6f07346b681f90402283451782130c6e051c0b0815d154e257c4c089a71a82026c6bc4da3859a095c1624d639ac61a326d0c15101b9367e2b281a89b3718cc33580de9a2f08b468b81ae9aa31b6c3464637839a35b410086130c1a182c16582c704f20b9a0e6c8ff134e023c6cd8a0d1b3e36840b0815d154e257c4c08127016a35046a88d830102086c4f981bb04ae037433686370cf207340824da19ada36643058da09b3f35b46cc860b1b3e36866ae82c69b3f23fc6b689a7002a35bc4c081271b362834309860f041e05fc4f9821b0032023c6a88609010e05841c58aa712be2a3c6a080b51b17120c6c54d9d8dba19e26cdc8ff1ada36644d3808f1aa20774305860903de076c4e68015003200a46b78981024e016c32786330cee366c163808702c20e2c553895f151e02d424181069b3735b46ae8d998c26183c3058d989a8f35b4309860f0c16020c163822f1a8e36661068d978422364e0c081da9a8f35b43058083058e08bc51782cd1a760774309860d014a2a6c4d382e71aa209ac4f982151a8d33ee1c6860910be0e7c5418a7115360ed4175832d1b262a9c1e884cd099e33ea6cac6db0d69364e1da81551b2302046c7c65d0c761ae41894d8d8dba196a6c5c1070cf218dc6c4c65b010135b66b68a469b0f18cc6c2c68102d9360e05a8d749b03182c1638089059a0ec46bfc16b010235243404d7d8c16182408e4d6d8c1635b451782d7058e020c1184d718c66190c0214d6d9ab6283439f81df139a078447f803b0426182c30489a71aa235c44648d6d024601bc0418d3b023a095c135898112be27cc05a8d7b82ee35aa6b6c09b1aa2084c6b6816102ba2a9c4af89811a8235e605a8d77810235d632e8d738c7619bc06f4d6d8c160b1c1668d6c9ae300ec30986110142068c037801501ce04fc6b7c15d1a5935b604d8d5102d61a1431d8647008600945384d6b81ba06bc6b4c6710dae1a4a6b3c0dd008635963358d638db6190a6b0c6830ccf1b743334d5f86ae11026aec2d7148d356e30581d69ab3027454d4d57873e0e226aac63f0d2906ae34a80810c7e19820d2c1a5002206aa6a9c9a71aa3052c4af4d4f80f635360bb81ae9a9708b404086a11a931b6c32c4d478c12027c11686a10c66196404083b3076a34fa6a2c123024a049c49a88ff1a8700e40374d418c120f041de8d3f9506217c5474d3d9a6e273269dc60b1a73020c1654d3782fe06ea69ac2e7058d34ce30785cf0b7e00dc28c4d318142014a697c6110ba216fc2154d2d8c1618240904d2b8ba2171c2234d298bc212b42154d278bc2117c3024d258312062c2ed4d238bde1774316827b0c0934860c2801a9a3f17842058461095e035421642978c160a5414b824903a934762588d1b80ca0502200c4ad0b020e921fbc3f7010a100268cc5df0a26188c21541838306060468a4cf99a2a06040ea486385ea33e242fc3cf05ea0e2a42ec85d0aa6156c431485d90be155c42e4d178d1a1b6c35042998c160a7c14c4d158c160a62689c083010a1332688c5ed0c0d343e2f883289a1b1aec685c6d70ce114ce194852b0a66176a0c2c183030a176a221c5f108860f3c1944d098bda1802683c3d9011134162e485d50889340e2f586068d9f1b6c3674d0189520eba67fc36300a533f6053805299f70c4c1f486b50db61b0a67cc3cf0709112622485cb088533de306861109d533d645c8483118133c61e48cf099e70f241ab832899e30d5c1ff4cef896218a2676c377090d33ae0c381d299d31614254862899cf0ddc2454ce58a8233621f7c3ef07ea0222671c0bf023533862f385fc8823103c208801a99bf16342c7808099bb08ac2d74cdb84820aac1444cd9830e070a66bc22b03cd) (q (ReplayFast.packedGroup 6 0xadc761c2cd046d3a9e0438dd78a62167a6bdc15f02ba051c7538d7b1272252c4ac809504423ac4040865d0db21a443058d4d035e375c4a04d7b808235ec7618ec9812a38044c64ec39d4e051c7618ec58442359a751c60b1a9a06bc6eb89889acf36ec3698695035e001c0018d669af73a9c0af81470c163b0c1108d7b1d4636ec36986951a9a06bc6eb8a069b77192c3398dba9af73b0c1108ea7028e025404688d71c8e07cc4838989016235ea751cec304423a9c0a380871d8a1b5c32f86931d4606d2763c3c51a813b167538eba9b87370c0da4ec39d4e05740a38e4913260254760cdf300853afe30487ea9d7b266442f89969d7719c40a380e29d6b166c4d34eaf828e182430580dd02d602bc7574ea79d4e3ad4467801f02be2564758815d1296088449c80951d73051c6db4d719ae2196275bc2cd03ba08c275ac15f12b23ac40ae894b044224e404a81470102196436d86431c8e37f44804eb383e6233a758c609077a0f044a8885f129d3a9e0ae86090c1609747248993012a010c32186450db61b7432c866b0ca23a9c10a821b142a27ec6ad81f303b60774474801500b63abe091811e9d4f05740a38ea71d5b246c755c0b101bd3aa61de80809d4f05744c9809502be29540a380870c12182c05b811f024602041de83b7078238745264ea5942a09744a24d53828e020c309860f041e26146a982309c97182c7254d939b9219ea6c6c00d0102363431a49b18c1626c46c989f69d47020428e83c50b3e3502750cea113013a2e0c08e8a9d430a1c50646b38db21aca74fc18104191afe35786be9d3b0b5c11b41f38c1607cc0eb4e9b8762383474cc59b13e53a5e6f680809d2b00ec0fc8e938302068a748c095130d3a3e058893e9d1b048c093820111cd3a2e30581ef03b13a26091816a9d0f05fc6d84e85850e0412741ce150ca53a0605a80dc9cff0a1c0e74e7d8c1605741634e7b8c261844304860b0462020c051811d1a5a02dc0a24e658c261844304860b001e00f401d8e6487bf0f7c26c4d6f841e028c11b40ef8ba6171c0778d6f04e538de71b859e9cf302540a5816b01ba39de6e486849ceb020c11b4e73804a25c26f9c6430db619ac0714201814608046f94e71866625c2737c0ed088939b610082349cd705ac6b986849cd3171c2e8844a9a9302046a480449ccf003c0198e65828a047a731c5c70ba21112730c6130c1a039c1704e5f8b36257a72ec60b05ae0b1234ecd730d39396e304860b024204743098611002a003c05b81a30402051272cc6610101395e11e82509cab076c4fd4e538c1635340d78dd712d1394616b896c9c9f375428e85949c9b29341df8a5a9c9705741654e478c12182c7234e498c12182c00f802111d2246c723c0b7026a047a722c3cd0b35390e4b4857912e9390620285ba99eb33d444d4e3f889638f61ec859a9c770f340444e39842608544e74e0b87820ef47054e378a82112a6b7c0b71add38d60bf81a29a87020c6a14e339c6638d4466812511a538d60958127120538ce48389630252235a717c60b1c5d38c6043859a9c5f0b2c13c82c69c5b26640a589509c5708f41274dff9bfe24dc0a489389c5326240a589408d331b6c34c4e2787860efc1dc83b11c06379c4788a851c4b0d5c698c0331a61388e00f80429c431824500885f13fd36960bb8d6d1b49387e30581d703b607740b88da49c3b18241c48e03071a007c02e4e1b8db21a4270cc0dd1281385e2d2899c9c2b1b64323463b8dee384449f863b0296261a708c09b130d18ee37b893f0c6e383410c80810cba18ec3378e109c27095c6e04e119c0a037a707c57913c1383630483bf0786382e4f0885f13bd381605780b51c09382604f80809c0f14842948a7e9c0b35bc4b34e038c12217c1c488ef073e29da700c09b012e22726ffc14b02a2258a6fec021008537ee4f0852914e537e636e86509bef095c6a64df58c12259c4ba852910be25ca6f9c03b00dd37c636e869a9b87370c3484def8292049c040805d1bdb196436d864e9bd700cc037481b8c16206a6f4c6130c2200cc01a81428c67007c31f80470362190c00586330d6a0c526abc3c71aad379e1df83c314e5190635f80810c82198a31fc68d0d2a18cc31f86430d7a36b26f2c65d0101378e2d28a029bc3020432c865d0c6618ec32186b91b5b36b40234ddf81020c5432e8ddd8db21ae26edc6950da61af26ecc2190b4a279453b8dd507861a5431f86bd0631375e0b881da9bab05dc0d84dd38a52373a6abc6091aad3746309860d0c16174c2e3827505ce0b126e7c2ef063536d600a81da9a6b18241df83c31423287c42f8a1c8def18dc69a86f70c2618343058a1105ce0b141638257028e05840ae8db49b9b25cc42f89749b8f02d46e04dbb8086000406e4dab806e33fa508c6371a6a1bdc5084d3b878e022237bcd991ab6184c308860b0c1209ac16581bb010e051c0b0815d003205fc0a0838b1a7636ac4c6896b11c626c44fb8a27143e049c24181e30ded36ae6d58579043226644ba8dbb151136ae30986110282182446f89ad12d226245008a0703ca049c24186f69a77356c6d589409a6b34ec0bf8db10c6e184c306860b1a6a051c0b0815d05ce0b1412b8dc69b9737140404dc98db219ba6e3ca111b6b08644a4899112da02d404d80dd1b6a37163378dc38db2) (ReplayFast.packedGroup 6 0x3aec6a08ec512de285405a8e811cf219ac09181270db63a3c4748643008a080401189b69d8b3aec0a382b1012a3b1275dc2b10386071c04a814712ce275c05a8e811d7639e433788dd0246049436c890b0d52350c76489cf043a3a4614382b28563070c0e38095028e3a444b389d7016a3aec46e82b1024604944858d4303ba3b244e7821d050e3b3410089ab0d3b05d434e81ce9d9b070c4b389d7139e0a1c309860d0c160b8c3ff4ec983ba07cc0fc89d31356085c351c023045a010c70a86a285633aec46e81c312ce071c04a81470c1605ac735868705620a1c36b89cf0d4a075c0f981dd045a274a75dc1c312ce071c04a81470c16049c0b58e6b0d0e0a1c36b89cf0caa075c0ee8e9b803e016a735c0b51cc935ee0918e6a838f182c16681c704ae0b146bd8e9184ba3a3c0e1896f016a02540a38e91008a366e6cd86429d2300945244e558c1605c40bb8e549d1f070c0b18e8f14a610e4525833314913a3e1a48a489af70b3430581c704ae0b140e1814712ce275c05a82ab13aa35ec0918e65820a35ce6b9867a9af7070c4b380830c221834305870f024a049c0b3890b11ba205c01c80eb00e227a427583f113b60d2440241c7859a02540e18147038e06cc4b38e810cd619c436d86d70c86197c74d80811af638de4d58dad8046010a6bdc0950106010c00e801f11ba080403789d303f238e24e3c01f138d06ce0e18147010635040d9823712d506ce0a38d4103660254740866b0db6190c73a8e2311c5350604a82151acd271e093805a9363283474589cc855f051c04389b102ee086c04081b71a6a14742cf8a2e838f071c3098611038605040d9c147055e3a0433586db0c8619c436b8693012a051c0438d670086085410d82230006008c4d881b303e614742cf8a0c855f02540e181471ace085410d896b03e625a20e3c6130c22070c0a08123012a051c3048967016a3a0433586710cde1b6c36b86d90c86197c33d8105020e071c4f0885f1aae277c4f289db06720ab60128044838f051c24189eb02c2275c15683790101070e0a386090c1605740af8d7b1b5a070c0e38e9113ae27ac4c38edb1d9a273c6ad81db03ba005408f8123055e0b3c4e98ebb03e61b5c46e865500b50abe76d8e9102d639e43438e8f0dae242c32a8e4700b623720e3c087055e3504523815f02ba051c0e389fb131202544e38a47010e171c2e882251c6e28320e3ce65038636b40ae8147038e000472480dd043a372a0e3ce65038636b40ae8147010e182430581c7023e005400b80af0716037433886d70cbe1aec040821d043e06f45268a5b0a3a15046e78a4a9ccb023473241c78082071c764815d038e3abc0a389c7938e0202757c21d042628520e3c15f02ba051c04385c70ba2071c73289c70102087410f8e3714b5271e0e18dad028e271c32e4e65810e025404c899d11ae355c6a9ced51331071e0918a47028e01540468eaf03ba071c0f180810cb21b6c3408d5302fe39940d14eaf811a070c6d6814700b6194c4e3c6d90cde038a157ca47038636b40af815d028e020c304860b14aa268c5038095043a0abc04086590cba1b6c36c864f0d0219bc75780dd059a0b3c05780010162289c08f892f0462048c72381dd00b623e2157c15f010e182469e8a8910be29ec1e1859b154d070e6bd815f02ba051c043860904ae0abc4f58a551346291c04a8a07043a34dc4e380231b72010c32186db0d6a34f4544885f071629ec00c82e9038629ac28e8333062d34f604383bb077e29ec55386518a82167a157cd7b02ba051c304860b1a7a3a444eb89871c163b6c76689cf1ab6076c0ee8015023e048c15786dd0ca2016c46e81f313a60b3c10b8d4a855f196c3418081055e05aa766cd7b1c1605744eb8e91028e021c10e80810cba1b6435c8ecd13c215e474c4edb803e008446e8e4712153b660128ed386960112766cd7b1c16021c304885f0716277c17483130666276a705c6091c1534f60438d3d1a830f142cd8d409a7b057469e86b50db6190c76980231d9a3b644c94ecd9da6008c69e86b50db6190c5238ecd13123b6604a80429daf08945064ecd9da634f435c86d90cba051c043821d010202547668ed58af23ad2769cd3d0d721b6432e825702ba051c69b8ed5136e261410e8095010134f612b8d3d1da634dc4ddc087008218244e0885f071626fc17489bb06253b565238d3713593b4e69e8ecc9abb021c3048a4d10be0e2c525801905d235740e14ecd948e095c0ae8147010e18240dd8019071626645268ecd140134f6523825702ba051c69e857913f626241128d371da336e44d64d3d84ae3b44769851d1b9e34f42a08d37137d34f612b8d3c9da7021c0e1859f02fe2732768ca4702ba051c0438ed10b3e291c28e8dcf0a82292c4cb8ecd13fd3b4652d89a7141a3b3610e8db89b5b35ec0af815d028e24fc49c894b12b2291c04a8eb11282087404086590cba1b6c36c86430d723b3412b8ed112a215e46d6895e9da3021c304885f0716253c00c82e90386253428e833306293b3e28e81bc9b5b021c2cf85411d4e14744a7895d067e36b2766c15f12b23ac40ae894b1af624fc5238941043a24e404a81470102197c36b86ab1d9a251416782b69d9b057c4ac8eb102ba252c6bd893f148e250410e8939012a051c040865f0dae1aac765c1470106))) (q (q (ReplayFast.packedGroup 6 0x18ee0ba863a930b049c4c4898502ea078c0e74e5389aa205a475c1b3148e38c47468a4304c2051c041803911be3acc4754e1d8366291c7468147010605fc75e49fd8366291c52181471c623a34040865d0db219bc32c86db0d0238744c48e991d1e196436d864304c206cc5238123040226b40118e5313f938767188e1d1d6206cc5238a43028e3a34040865b0dba1a6c1438ec5039e077475d4ec59c62387475882870366291c52181471d1a020432f86d70d5609840418171148e3a3475ec1bb04ae3b0c1594ebb84c23ade04182349d6b06cc5238a43028e38c474680810cbe1b5c355865d0db21ae41308083062a14740e0823104ae0b341594eb38102197c36b86ab0cba1b6435c865b0dba1a6c19982eb062a14740de81c102e2095c0e78eb705653ac60d98a4703863a8e72189809d1f070c0d98a4712d2051c7474e998366291c4c481c312d2051c46f81271d1f25047408e6b055605aa392c60909061c92746c21d1dad38765218e310366291c0a380870c120e241c58d57071a387450689fd044a39740404e1d80323872738c4b31cbf0c447344e5d8cba1b6435c82e900320ccc76783149c3b290c0a3821d0102196436d86431c3a39744ca4e1d843a290c0e18e1d129a233c49b80251bdd38760e181b31486051c10e80810cba1b6433786590db6190c70e89711cbb0094729c333008938767408e0584ae06ea521ce31062206cc52381c3028e0f0c1da8d831302283431b8a9b1aae296c47f8287134e257c0938e6a9457351c52142618366070c0a3808704c225ac7028a1502c21bdc4a28a270b3e3a9c32880b50a3a28ac50e833f0782037c709cd0d0631381613080871c0a34d42cd8a2e8e13049c3844e0b850e00241bd810a9c0b06cc523826113ee08740a380810cba1b6433781c304c225ac0d98a4713ee0a1c0a386130c1e26344a280b501ba39ac12b8123024a049c48988e31a6e08246a14261810e166c1304979867e3782354c2870ffd098635489a7038606cc35486f7148e271c4bc8147010e18244c485790b22020432e86d90d7209844ba885f071625cc6e6c2e91ce20c4a130c2870d5206cc0a380810cbe1b5c35582b904ae291c309860f0c1634dc4c2820903be1e9a12dc26104b616ea6aec85f151125e6523897912de296c4fd8a55129602d42bc81470c8e020432e86d90d72384c6ae46a98366291c04386090b361bdc4e386a9059e296c4fd85a314b2373400c838b1bcf15e45264dcd8366070c4b78147037a06ec29a82571496252c1e18dc68d5306cc043859b0dee183430982e31b4a291c4e381c30c1e182c6f38dcd130228343d1820902fe06cc52381c31d4226040a381bb04ae0acc4af86a9016a36fa6e6c1471b99379e0a38a5b1b9b16346a54da584561d9a6c1cde715060eec5474cdf8cb202023d1c2cf050e1e8a4e3ceaf042e27ea4dac96912bb05dc0d549038c120ef41e08dcc8c8f18241de83c1149a217c52545938b26088c11289d68b2727cc1108a5a856f0b3c41742b18c86240a0d9c2b10366051c305893f12b2191c75882b71282076c00c8e3112be088c2c981ab012e023475989448b27021c2e385d10a3a14a4290894f12ba0ca41ac8444835706ac0d842b78366021c72f81b3127e086c15889591d62362c0a380870c12217c1c5894f05d214a44a68333062a1ae436c865d0102025449c42b1836624fc32381611296088449c8095028e021c30482b7036214742c9859f128a257c294894f10be25441df80810cb21b6c32782b10d4315e44a045938c8e051c718895f0b2626d2323c60b02e205dc0ed8940856f06cc49c8095028e021c34a86d30cc2337c72f42b1838624dc49c80950c16075c0f981dd138e233a0d9c1b30562191c15b86a08b2318241df83c31d790ade110825d0b2208840e181471ca61a4436c86a9056d286614387d68d4306cc3508992936b088c04b89918102197436c86910b1606c2350c1b312f2268c15881c312c61a840a3808713220b5c4c680971d6a26341e28e1f1b4a2622323c1b30386191c4b1497982c2264a323c1b30c8e0b34350899292070ca419580468d430ac40d980870c160b1412b859104463ad2323c2b10366070c4b1825d0442164231dc1dd039d164605a814701ca19c436b86931d450ac60d98986855f18243058ebf055620420e3c609105d06ce0e382b103660abc2c882571cba27522c8c2af038e0ac40d9816113d6382c70281c312ce02540a380871d0239e433881270dae237432f81f30102273c10f8e98855f0ac40e381b3010e274c2cd863a836702540d986850db2191c3378043028e000406f41b3855e02540a3816b024606cc33586710db61b5c32186a10cbe1a4c021801d0006007c0128a19028e021c0418215045a02040d881dd0b2201bc2cd88fe8367051c04a816f0c1a182c0d98257058a184c15782e702c2070c4da897b09a625e406f80b101d6240a4dac14711cf02d406f42af8366095c0b080950386051c72e896d148602d415789b51b3636b2157c1c312da02540a380871d163a344fc816b1b06086c34380810dae0edc1de83c10caa387451c41b38386051c6a082af12d625b416b81b2855f051c6a08095016a3a0473c866b0ce2048c09386db0dae06cc321865f0d2636b415782d711ce08044da42b1838e02540e181470562) (ReplayFast.packedGroup 6 0x120c15883c904c229ca6b8c4831ae2025c0468a1f03e623c2158c483150a02646bc8a8f1d8e0554081860b1b460ac4500821f0102197436c866f1d1e293416582571cb93a3e1438e529d0b169450f4e53950a1844306860b09ce394c4cc42b18c16291c0ed89e1003205c40c0822313820204011865903561b6c28e82b11bf5368e2418a85013235e45478ec702aa040c305808507b60c446b88a01043e020432e865f0db21b5c34886ab1d0a368c16582571a9a27841358a389d0b120c547821f150a055414382b5059a169411b8a1e9ae335e42418a8f1d8e05543058a4703b627840c08223138202040118d709d03025c1dd89789ce30ecc1778e6b86720c5272ece8104013876040865d0db21ae418a8d8b8a3a165a6bcc59b1ae7171c2e883d70895357650f8a010552184c306860f0c1602944cc82e311e208343d1c1e10f45350e19c8318935b0024189492182e2002c0bb83151d9e2782475c3d30b35204630581db003218241e9838a8d3b23e46ab8a948b2323fc6ab8a9a84c339c454441b3940e237c50184831aae2802081c103012a023446b8099133a355c4cc81b3148e262471881c38af2269a081c1b30386021c30488eb020625cc42f86511d61040e08188eb0366051c0438609135a058448f8e3104c2164442f869d102219e436e865b1a860202408c107021202d4143894a8d3b021c0d988eb02c2247c5238147139a1a7404042619c6226b40b0810311d6021c304860b02463574130863b10be2044726463b9506265c6c183b9024e380a130c1231aba38c404381b311d626b40b0891f020609840a380830c12020432d86dd0cf21a6c490863b10be362c05a810b050e379a31dca4b050e18ea6aece31010e06cc47589ad02c2247c52389cd1af126b60d98a47135a38c404388eb123e18dc10f82611a8b351c4fc49ad9c6206cc13088eb1aba070c0b18d470c6e18246a28d7310be26b405a8d8a9ae723ac51b4d458366291c4fc49858c12182c408c287102124864d38a5b1a8a0a1c0ee810b000e073a331c663010108064ac848312a1040e47581b3028e021c304898502c2080448f81031242164442f86511a8739341438e6b13fb257c1df89508b23058447581b3148e051c4a78591016a35ca490ca4713fe19444e6491f923e087410f8a4b0ca2296a48fca4713f627fc3288e8c820708044c2816111d606cc5238147010e1824040865b0dba19e42c8885f0ca21a740818105016a362c4af4103930a080434e865d0db219bc0b0814702060a1c4fe469d8cba1b6433786590db61a040b081b3148e247c4fd4591929e27fc52580b51d0908064908e31040216444d342018366291c47589cd00fe03f407f812304c2051c0438125024e38741dc83bf1c06254449288f10402350c4e081dd0d3938761bc8d3e94871b6431c49cd9c420efc5064921930a05840d98a47139a24847468a42924326140b089cd01fe048c4758261028e1824040865b0cba1b7436c869b0cde35e431d885f1242269c2bc8998924303f407f812304c206cc5238147024a049c06f8901119e080475d463b8246265c0928127124223bc1008d430c7626fa6bcc1b3148e051c040865d0db219bc32c86db0d0209844fd89891d32080476849cd824623ac13081b3148e051c0438651132e27fc5258127043a23bc1008db9137d261647581c30366291c0a3860b137635740b18e5d0c6e087c04086590cba1b6c36c86810cde26146bc8959139a268a6bcc1b3148e23ac4dd81c302c6397431b821f1aba051c30484831c3a217c6bc89509c3b23ac0a38d79129d26160e181b3148e23ac4dd81631cba18dc30489851c3a29ea4c2c0ff0246070c0d98a4704c223ac6ae81471376058c72e8637043e020432e86d90cde1ae432d86dd0d3618242418e8f10be26640928127124a23c410089851a853a3e07e814701be253a72ec2610366070c0b18d4711d6021c3288a369abb021c304859b1d8e29ec69e8d5c9c3b217c2bc8a889a7f182469f4da38c12292c52a885f090629324ddce210906281a475c8eb1c6206cc5238e5f02c227ec52d89bb1bcd290e4fd821f14b527f606f894a939b05ac6d18e80937706cc5238a43028e23ac7188a5b13f6087c04080870c120e2c72e8a48935b051c040865d0db219bc06f8948930b07740e78175139a15e44dd48eb836638c45238a43028e3a3404088eb148638c40d981c3010e1824758838b1cba25c2475c1b3148e290c0a38e311d1a020432e86d90cde196436d868111d6261448f44bb89aa12ea4c2c8eb0366291c52181471c623a34040865b0dba1a6c33c826101060a1c0828007039e077411a491f9d1e2622487c38d071123ae0d98a471486051c7188e8d0102196c36e867904c2020c75e88eb121e0a1c759810b0166247a487c989024a243a475cebd024627f40d98a471486051c7188e8d0102197c36b86ab0cb61b7434d867904c2020c4d682871c3a042c4c28009000e23ac0e781dd00de3ad419c88f4935b048c4fe81b3148e290c0a38e311d1a020432c86db0c86098450189890672049c46f8201135a3b1601180449d7b06cc5238e311d1a290c0a380810cb61b7434d80ff04c2197436c865f0dae1aac70e898501fa048c3378ebd1d8a037c49c4ec5824a037c4804ebd8366291c0a380df1d772504467893d1a86)) (q (ReplayFast.packedGroup 6 0x1ae419c89f985de0c4a4e6c2b104b203f41e881030c16273452682c705ae28e24e6c25907b20ac4403c57914b503f612c83d9056203f44038a470dee27ea403c25907b20f2c07e82b114b60f441ea83b10b9e171c2a78525100e040446dc81b0a5216944e948078e12236c74247098432088c4e945259bc627da07ec2b101fa291c6a289fa81fb0ac412c83d914b60f441ea83cb0762173c2e3854f0a4a273433080fd03e6273c1118dd31c52190207ec0fd0292235a330c6110c1e01541c883ab0c16201a292c2b10762040c305810101fe198429280fd03e627ec16382d713f103f6158825907b2296c1e883b111be03f446e4661856209641ec8a5b07a20ec450089e101fb088c07e4525803e0bbc1c8805d0ca61b6435c852485e30f2c1ea8a7685630ac404a808d0132235c04b898d0c760bc46a98d5713390bc612c83d105e118ee4c481f311ad164650681f311fd0bc61588099011a025c12c83cb056a2a1451188f503e615e450142b185620a1c17886610b2209641e8859b0c120f4442f837301f2184c308860b1a7e0ee470180550c76050438745918cc2096417882b1050e08741e183b50b220f442cd45918c1209641e88103099a0e2407c86130c22182c5388cfb0b222a6c19983f1134e050438446618c12096408182f107a21334267838b05d20e241c6885f056208740a980810cb2197436d86d90c9e1b0c35c866114be00944908a1d14d2380c0f0805e94d30d141f449218c120e243078e990112028c68046618a4a0c4c19e833314d2137c53242f182a60964081860905e20ec426684cf0cc224845398951016a037c33586db0d0226640b782cf14d535e612e87d692430de4178466186220eec1da86611b050bc6158821d02a6020432e86d90cde0bc42bc88e712a10bc617882b1043a054c040865d0db219bc12c890f0b36239c4af428582a60a12487c3d507b22a0a178c2b1043a054c040865d0db21ae412c84b3020618244878579124213346b382f10625359e19e8339150e137c54242f185e2121a490c2b1043a054c040865b0dba1a6c48785790cba1b6435c828704b20f2c54283391242073c0ee8e85010a08d24e6cdfb1035243e12c890f1c7a2a3a487c2b1043a054c040865d0db21ae432d86dd0cf2096470585250206182415a84cd06260c6c19e851d0b3e2a6c26f8aa2856b0f2c1ec8a9a8563054c12c86090c160ad41e8838b00320ac40ed83731c420f0c4758a0c856318241e8838b0032182c0ed860907a20e2c17483731c420ac435c86d90cba02044758e8c856b054c12c81031c7a243c15a83c31b060efc4e68a4713fa383412e89991a8229ae2938a1e856b243c11281530102197436c866f056a291c47389408563040c30484cd06260cf419c82b08a4b0ce418942b5921e08940a980810cba1b6433782b514d6149414289508a4b054c11280810cba1b643378a6b090a1492535c8e7127d149611280810c16076c0b88524945710e427545258cba1b643488225036206bc11d8524940b002c18d48db81020dd446d49bf93d2137c4f248db8cb21b6c321860b03b6060471b437585de020432e86d90d723aea07ec08104b2040c3058e8b03e6075c0ed81dd02e203f4293837514e5149e30886090c1a0f542668089087202ac27543758cb61b7431a86590db6193c4df88ef00460dd207ec0810cb61b7431a86590db6193c46d80230a4e278446e82ef01f9236e32d86dd0c6a196436d864f1382236c177801f01fb03f402d42b5844a054c15a89ce921f096471e8a8f06f2283452389f30552164c0a9828512bd1a7612e8d668cc3391454242b9842e08844e942b5850a2502158ca0309be2812142c0b504c309746e042598c1235e4130825910be29ec14282b9056a29546d98aa70562087c1e181770a4f14a40d542b58572054c14382b48573023404c869c856b2a9c10f860910be29ec1e180810cb21b6c32782b5144e169454a8d57078e243c47c42b58c12217c2938aa714f60f0c10f80810cba1b6435c86610cbe1b5c35581031d322a5415a8e6b0a3a070412b82b8856b1824174838b010a0ad2330caa714f60f0c4f585778a520c62142cd7904c22a9c304825910be29ec1e18a07148e27ac11185290cc20a1452a81530aed19866d182588aef149c304885f1bc229ea293c60910be29ec1998a6a84b3098412c8095134509666bc8261154e2a241df825914aa0a1412f42b193d628ac37b42858206182c52389eb03b60b2c111817104ae06bc34a86d30cc202040a489a284b335e41308aa704b2291c12fc579140d096613089eb1af22a9c1df8153044a020432f86d70d56121414282b904be09642bb85ba850b054c11282850562149629385250b753aee294831a86eb35c402d837501fb03f4006490f83c2243a75ac58b1a85243e4878d709d673a644ce4a3794960b1c16b8a369cbb040c30589d71cba0b1a758c0a3075d3a661e38e8f81560222130c60904c2217c7344e5d85ae275252dc63714b50ad65238e8d1d860ad26d1c1030116025c0468099036602241e38a2303e623d26b8c01f00bd35762c5872c8563020432e86d90d2206ac0da817b04be16ea130c2b11af2120c5478ec702aa040c3058d711402087c1308d5d149a0b2c12b8da30102197436c866f1cb9368e04a89989abb02240558d5c84c3) (ReplayFast.packedGroup 6 0xf2c15a83d112ee2a140908579002a076c5014261876235cc08186090c160264319890f1b8e09845238e8d1a8e048400a80af016e06f41ed885f129e02046dfc1bb0cba095c6df43db948e3a346e3809907ba0ec41ed85351ba2020432c86db0c8637b42bc85a1151937b604c8935155600841a780449ba328342d08a0a84c318cc4878dc71ae6164c130490f8206243c29383d11ba215e4539426181320ec408186090c16351c0908015015e076c6e1885f13be09844a74dc38762370c040865d0db219bc6e2857913c238e44a84dc592be38e44f94dc38762273c4a0825d0102371470c4d4781320ec407d86090c1625cc4c0885f1c8625d474581f303ae259446981dd0102008c1c88ded00bd18ce6b981030c12182c3198121002a02dc0ed8e8d1a8e06f428e8e5f07a238dc19c80990762370c49280211a91351e30586090206048400a81db015e174c2e382771cbe0f446a38e3782ae257c35089509a8f3a3404c83b11c6e3884040865d0db219bc6a3852912be38e612e80dc9c6f0c442e385cf0a9e02641d88dc313c238be70789509c43283429489ce9c1f09743f8463381320ec407d8981044a18cc5238e4307a2371c040865d0db21ae475a463381f62604112833901320ec44b385290c66390c1e88e0e8c6703ec0f9863311a5383e07d898112ce14a411280990762371c706c0810cba1b6435c8d429ae735cc2cd4e038442273a6f1cd7d024202dc6f180889bcf025404c899c9bc7028c0a24dd99b2a190a6dac0fb02061824305896f1b6a27ea6e8c0fb02061824305897313fe36d66da81209b8f055c0ad89589b8719047384db39bce296a6d4cd9d0d6d368e0448d7387b235ca6b3c2cf0fed071e15781c69aa70b3c0e34d4d8c2618243068a5b05c60adc4d34d359a6a28ba6a3ce0f13e52846143825d0f9d1c263048a10839b164c38481cc8a4b14945064d459c72086c4e946b5808e190c36d86b5062534fe52783c9149529ae5358a9b07922a0a67dca03079227fa535c3cd07ae29da532ce7702dd297e0a98151129528f60a9815514a928761ee86110c1a1354273860910ed26fe26a88769243370c040491f84363532474c3b10b3518ee09387248707020432c86db0c86011c00181aa81f703ec304878c8563273c0f988dc84b323a40f989fa81f7040c12c80fb0116025404c899d01fb0f2c04440fb84b218ec48f80fb1c7a1bda07dc91f0c76291c07d80fd056218245258a1510be19444e38e4d0705247e31d89bf01f6182412c810301fa1334020891f1a8e248426f80f4924318443068a2b14ed247e07e80fb0c76166c081860904b2133449082b11c9a247a31dc63b143a37440818e2e943b18ec46dc1031b5118ee31d858901f60ac43048a4b11b6217c726463b856218ec52d49cd8b36296a4dfc2b101fa09643048103099a03ec4df859b14b60ee452383dd0c22183430589cd0596095c53284eb087227fc4a7821f1b8d273615880fd01f626fc2cd8a5b0772247e48f8382937f0f7407d860904b2040c07e84cd05621844306863b14b60ee446d8da91456287246dc59307070ac44a58101816a05446bb40fb84b2182408180fd099a0ac407d83830202166c52d86f70786285446d899304320cf40a4881b8102196432e86db0db2190c35c875b808a00141894101870603ec18880fd056209642e785c70c1618ec52d854f0786206c38486b90db2197404081490202261c294875a91b7293c26f8a528c7703f42cd438381f603f415883830b3629ac52d438386720ed407d860904b2040c07e84cd099e0ac42cd8a5b0e1218ec080808114be0e0a31dc5c70622173c2a788da81f70c443048259020603f426682b10b8e174407d89210c76166c52d8d83139a087c5328081147a26fc5424a6581f237fa51ec2ef0206197436c86b906260ccc04480ab14c927365238609099a171c2e88a03137f137c223463b81f6040c304825901fa13344908a470562182c1da859b14b627345268a010596087c4cc82570292371c4a842f188c613aa07dc0fd05620964081859b14b60f0c17889bf10361ae436c865d0102052407d8eb3133103ee15880fd0b36296c1e1810305e226fc12c881b0d721b6432e808101f6052435a86db0c9e0dcc6a9863b003e0ddc02e481b87860c443048103099a206c17482ef146e37ec6b38318946f18241c549bf84463a3c4f2481b8786182408184cd06260c6c19e8529137d0bc615880fd0b36296c1e1860904b2040c26684cf067227341c182f10a5228dc10f80810292261a178c0fd04b2182408184cd099e0ac4188859b14b60ce44e683830786171c2e7854f05e2206a51bc3110c12182c6fd85290716273c00c81da87070f0c18886090cb2197436d86d90d861ae41f4831306320e3417483831bf5273619c82b101fa166c52d83c30c12096408184cd099e0bbc18986b50db61b0c1bb83e885e3040404082231cb903f6158825907aa0f6452d80fd05e2273450ec5a514392736081860b056209641ea8a3701fb0ac412c83d914b60f541e585cf0b8e03f452789cd0dee27942a785290f392736081860b056209641e580fd149e0b1c16b8a3c81fb0ac412c83d914b6273407e8a6b8dee169450a40fd84b20f641e589cd0562296c07e833907a20f542bc8a1f1bf63762534c9991cf2254252fc65d0db2)))) (q (q (ReplayFast.packedGroup 6 0xb2c166825701de01d46ff858d07a218ca03ac0ef00ea1a340fc40ef83f203bc03ac1f90206182430582af00ea048400b838b07a20b1c16582cd04ae163203ac665039a01d403d81f901f6040c305896712d618dc15a89688c6f199407d89670c120abc42f897306e6073403e807500f607e42e785c711d618dc2a78df51ada1cec6ea8d990c7e355c19c8976855f040c304860b055e048400a81db055e07e43358637039a38a42bc8e2c8cd707e4081860b058e0b2c16682571c7a1636304860b020604840578d7d024607342c68e7902b2268a2c6c939029e2562157c665039a01d403d81f901f6040c305896712d60abc15acd5b03b6077416382cb02e2345a157c0fb12ea07340fc81030c160ad44b482cb04ae353c34a859b0b2e1b4c1e683d70a3a1af44bb8e7112e507360fc858d055e0734335868d91d61bda335c1f90b1a0abc0e681030c160b2c12b82c7059a291c304866b1afa04843848633024602bc1e98a6b043e18da335c1030b1a07e4157866b03990abe081809501323acc48741cd8b1a040c304860b0cca0abc090801707160ec41e981cd0d190abe2c686650c12217c0fc80fb12ce25cc4b58215055e18dc1e185291c3e26d22c6c1f90b1a03be081860b059609ac523860b1022040c0fc82cb008203ba408cd7305691c26304860b0206048405780151afa048c0fc8633010a0ec46c080811b7e24e2335c60b059609ac07d896c8b1b07e42e985c70b1a19ac4878e7d1b4e392a335c09501f6258a2c6c1f9020618242e985c70c16163416382cb059a095c3358d7d024209d40918015015e0b5c0ed8d4514d519ae30581f902060b1c07d8967042a39444b5458d8cd607e4384858d0c6d1c26474866b8cd61a36304860b020604840578d7d024607e416382cb059a095c04086590cba1b6c36c86810cde05ac06e89388cd719940fc82a901f625ac4ba89670cd60ec41df89cc8cd703ec0fc81030c16020470f865d12d21b643488df70595199646d81f884c30ec41dd8651149507e60fc894b04c2052c4c9426184c207e407d894b12de18243058103024202dc48d890f1bfa190c36d866b06eb02bc06f41f984c207e41ba8a470a4e23ac4e3860910be03ec08185c70c161744346866512e51a36304885f0206171c30585d10cca03ec4b58981012e0f0c040865d0db21ae43468dcd146d1a3607d898112d60f1c6de4375938e098415c860903f2217c1b983750e12277c04b8aa286eb09840fc860910be040c2e3860b0ba20dd4332c121002e0e2c1e8844a86eb0ae4157837301f626044b589671bea0f0c04b897106660e0a157c60910be03ec08183d3102228dc00b8d2d12e225ac4b9896712d200941998097008e190c36d868d1c9d07e66b981f9148e38dc6b981f9148e0ad4304860b0206048405b80af04c2243c746837500820abc53989511aea0204763866515110abe6b981f9148e0ad4304860b0206048405b80af04c2243c7468041055e02046c183bd077e2a9c332c43901e10abe5238db483f3271c1308d730b26243c5388d730b2609841ba8cfb0ba6171c13b866503f234d41df83791a9907e66ad86090c16040c09080af121e020432c865d0db61b64321866f1b8a26440fc8edb008507e6040865d0db21a4432c86db0c9e07746a5858b055e06ac0da8377000605cc12e805f127a07e44674991928a38e44e946658c12182c0818121016e02bc6be812314d219944c84cfb81f626044b58975077e351c04b80810cb21b6c321809701f639cc02143759ae609841ba8a47121e38dc7468cfa9b870b3c0b54cfb856a18243058103024202bc1888d8319f602046dac65d0db219bc06f86a18d42257a67dcd7712a128be50f89f70af228ba1bac9c704c235cc2c983750c12182c0818121015e00542e3890f062217446da8e5f19f613326dac60b03b6370a1bac3111b0603ec4c0897512ce0dd46a3c14d12c50dd607d896b012e0dd2551c69d129d29c64f0869d12a1271e0ab814d1271243e04a80971319149e75789c713ed098607d81030c12182c6b9826112de252c52d81211c92005c293821f0af2293442f838b14960ec41e383d11bce293c52a833902b23522293cdb504c335cc08186110c12183c1308527148e18cc48782b507ba0e2475880888a4f098407d81030c12182c6a3852710be0e2c4b980170241149e6a38d730b26098408186330a4d29862108a608ccb257c49a8a8302ae008421c8dc5154619ac36d8665019610845384a698c12182c0818121015e0efc2bc89cf1282097406e86710dae197c0408095131126466e386090c16040c09080af154e371476386710dae197c53480808a4f03ec08189731302259c4ba82b5077e3a2c0f9852712ca234c6e38173011a26426a3c2610c12040c72f84cd0622171c2e88cfb88ce111a534c095134d18ce30986110c12182c6f142b581f63a8a130cd7304c20ad46e38633148e3a346b98a47121e18243058103024200540578d7d02460ec40dd825714d23a646f38dc112a529a60428237059a29ac67d857914d133ee4af8e79134d29ae4a08e791311243e07d810312ee260474c8e428c6703ec13082b51b8e35cc08186090c16164c72f8a6b07b6048400a80af03b633ec2bc863310be3a6453b46339b86379c1e48a7287b725dc1e48972856b03ec08186090c16) (q (ReplayFast.packedGroup 6 0x27c1d980810cbe1b5c355815300ea22741678e9104ba225a02bc60b00ae051c12c896f12ea259c1108e311d46260474581f303ae0efc4b288d303ba00a4157837b011e258a157c39312e1096602b814700ea173c2e3860b055e0ac445889d71caa1c242c98a5b1c9a16344fd825903b600644e6854714b233cc2908a4f012606aa2c6c2b10e1236ca1edc3a500e50ac615780750ba6173c2e3860b0e120ac445c89e1151e09dc4a8825d07b628040ed8019139a151c5468cf30b422a121edc60b14310ac63848593055e184c30885d30b9e171c305827707b63a2c0f981db0282006415887cd00ea1824452889711922274450888f04ba0efc0148127011e37bc1bb87028563182c02b83db03b600640eb81dd0c2618440f981411d1607142e985c704ee1c241578147010e16fc2e7860d0c1e16341d589cd0a8e1454194835b0c021bfc4ff87010e0a09744f2866105611c0630986110282357407f8e331cc2071a37fca9b11fe2aac1c8885c87b7015c2e985c704ee1c242c982af010619ac1ed83570d2a174c2e382770c2618440a08701050e15e430589f3134e23fc4af825d024e1bfa380c9cf11be25044c4825d024e1c1a1edc701050e15e4307861113e6257c12e83a507b51f364e6854719e51c8603a86130c2233d4460889d130a229c0f981410c7718ec44747099c62015a380ca031312273c4a083b3013a0a12332c6130c22183c30583ab02821c0414383db0e0a09744f289870cca2372382c60b1272254c33288ce8e03280c4c489cf11be25041c8812704ba1c02332c12707221c2a31bc60d0c22139c03a86090c1633d446088bd113a135440643db8c12182c3e783770f990abe02b80870b36360c1578a4d13ae296c5258e5505de14a44a580b50af227ec12c8e8b136e00a449e42af8b8e015c043859b0b9e153c2e9872107b6015c043859b0b26171c2e7854f1b06051c04186130c22174c30582770fbe18dc0e28e8b03e6075c0ed814103ba05c4157870513be24fc4c382b113560bbc05a81270052023c006866500b51c1612e894f1272233c294808f03550abe03a87050e12277c452851f055e27ba384c7050e120abc70347058c12182c3ea87e901fe1c12384c075116e223c44e8529024e1c1231bc6370e1215e44e747df8b8e173c2a780750c261844304860b119227cc4af8a83055e097455585230faa1fa475080ff03e6050438243db8b8e015c043859b0b9e153c2e983db0e4327845478dfb04ee38ba1edc057010e166c2c985c7028e174c13b83db00aa07cc39086370e1215e415846378af218da335c0750cd6229a390cd8313e6257c54d89a704ba02d42c8c09d1b810f6e2e385cf0a9e360c30986110c1e0eac0a083db0b22279446e89870722049c39045918c1e18441d5896d11de1f7a1edc60b13e6257c54d88ff07b609741c882870f990f6e54d85911362269c1c88093005237ba02bc0750c22183c305805703e6076c0088d7311b625d444d89671302234c0538089126e0c444c889cd13760f6c1d5897f07221484432493791b635cc4c0896712de174c2e785c70a9e25cc29482771c1e24da46dcd730c16015c0ed807511b622c452d80a7011226d418889cd1a7e168452c49b580ae071446d82591d1626dc01489d71ae6393452d8a4d0c16076c0b88a4b05de14a44a580b5127b003431a86dd0d6e373a46dcd730c16015c0eb81dd03e63a2c0a988db132224f44da49ff8b161f7a4e6c0a70022271e1ae80529377029c1908052936b01d42c688b8932302ac1e48088927b015c30581db11b600440538089063e014a2c6c07511920efc2c648db9ae6164c02b81f30ba6171c6c182771cd2243c46d89e112a22a1447880930509236e307861103e60eac745860b03ae07740ed85c70b9e153c6c18171038a236c49e896d056227944d58391012600a46f7898692db183c30883ab04ba254c467894f072214a4432493d83e607143ef88ef056224f44f247df8c121f7c3f448ef8a5229dc477893d87221f823efc3770fbd236e4af8a9b0b2226c454180b511b5243e05580fc91b70bbc01483910126017c00686659486194a2c6c075114a22f4450888f044200a41c8809306f73a5c02f405780ae0dec52f8ea286f70dec4b78e3d1b8d0dee71e8a3c80af163475186651b66174c2e382770c160a1c02b89e11af2254202bc5d30b8e09dc07d866b014e015c408825d0af2257a072c483040209744f54057850e182430587cf06f21a842bc837b016a27cc0bb828501ca19c433786d70db218f434f867b001a073c082801d00ae0774091806f11fd20462bc89f28e130974350466b80ea15e446446658b1a3a8c2e985c704ee03ec03a88a713f628044e78941141a029c12e83bf0c6e0c4433282850cd60d5c4c4808f11be1a5601980528cd718241ea843919ee1332332c60913761faa31bc5cf0b8e27fc2a78e210fe1163603a858d0c6e226a2c6ce450c22182430686650b1a0f5c3358a2b099919ae335868d814e0222335c5d30b8e09dc03a86090c16229444b88b119ea2842332c075114e18de0538da28c670f5c044458d8b8e174471f42b589062612157c3630ade34cc02941f9950a02744cc41cd949e02744c9410380ea227404e88bc81f703ec10e821b13ad03ee70189fa81df120c25d40758c16040c0fc81cd058e) (ReplayFast.packedGroup 6 0x262416782b78c2618440a0858d11bd0ad61d983bf15350a1602b80e50c1a184c17181c3148e0a1429282870c760ad430885bf0b9e171c307865100a60adc235835d0c020e942898323037a05fc10480730af21bfa328c6110c12183404180850d350ade2e385d100a611ac22342b58cc20ad41438a2713460b3c15b42859c8a0a1231dc6110c12183c3058035006637a471983ad0e1a0ddc385428580ae0394306861305c6070c0a98a470a4e166c042808707b21c1433087a500661c0432d865d0dba1b6433c86b91c16165c0ec851d0a620a141958052850b0a1418a8a770b4e29fa0e1ca470e0638f433540e581ca01d445c81c300ad18de6ac89a68977014c1b0844681cb015c07284bb0387029c52386130b8e183430785d1046e08d417081c3041e00cc029827901da07042cac323088d12ee523866a81cb38f40724485890a267404988d6890b027404788f4850b0eec1d98a7684bf01d44538103117a22dc462821d07660bbc19b8dde81cb015c52380e5149a27ec52a8483100e29544c98e45143a293a072c057148e01d407288b915122804053828704be394c11b8057148e28044cc80751172184c308860d0c1e0b8414281c311e2050410789c1024e078c37e425f8b8e17440ec844a81cb015c0728721014e08dc0538a470c26183430782e10386097c142820f04690a1605385cf0b8e00cc029827906c60d5c2a281c084bf097c54a82b51405097e142825f154d0a16306861109ce182424182b5137e2622072c057148e391407280a7046e0764309860d05c2171c2e880ed088107661eb8650838709e469b40e580ea229c143863680af03944b3897500ae25bc15c896b0c26183430582e312c60534167809b03860a147518981077e352c0ee858b03b205c40d5428592de0a141bc8d52850b026c0a680810cba1b6435c82851c8a25da142c3d90b4e16544bf851d0a5e373c4b941c380ae03944b782b912d6258c04d814d12f6240c04086590db61a0416780751136070c7228ea3130212142d1897e838725ec4b1809b12ee13540b740e581ca015c52681c30976296c03a88b1050a15e424289fa8977296c50a85a314b1121605486130c1e182c1b18dab00a60044019821103b10a1652d8a150b4a293a0e1c9d71c7a070a12cc03700a5070e72289930292285404d821514aa0ef4040865f0dae1b4424184bb149d039602b86130ba6171c30682e301ca278450f8999059e09dc4a8825d0fb50396306861300ae0b8c07285d30b8e182c12c84b304ee070c0eb87cf050a261c49c825d0ea10a160ee85d30b8e09dc0e382b902a60a14167809b06f2352a142c5d30b8e09dc0e384850c16274c7528ced0fae071c07f870700da1f820e1c5d30b8e09dc306861305c60ae4517828503862622142c1c702a60b3c04d83790d42020432f86d70d5618ec2bc8285139d18ee0a989f3141a097474842598c1a184c02b82e304b21e8a15bc6090c161fdc2418579154d0ac605a8e3884b31834309805705c6039412c82b70c760ac43e689ea8c77183430982e30ba6171c38889a285630284019860d0c260b8c31d815301360ae41df80810cba1b6435c860d0c260b8c3e6872503660ac2392c3bf1ba629ea31dcaa70906354a15bc0750c12227467a82b684b3183430982e30c2205043ef86130c22050431d89a309061c9412c80e71c651f7e16787cd0b1a23e2158c60d0c260b8c30884e70562385c4d342b1859e0ac43e685a515290ac63048a9b05622a9a31dc075113a18ec46047d5836634aa3e7c6130c1e182c6cb81d68f9b174c2e387108b1b049c38a41098af2229a072c1090c16075c0ee80570572054c0728a1f13320b3c04d88e91a95039602b81091c62183c309860b03ae076c0c0821102e2077415c815300ea23a407283d9011202843e688aa81cb183430982e30572054c30886090f4a1f340508089079a139c07289e5130e16344f540e582a60ae4380865d0db21a44306861305c6174c2e38277038e03940d747cd80ea227470082cf1a951e9603a86110c121834455898d144e02842418089079a139c4df8a22821338c408441b386ae014a084c057021228041438a1f0c2618341718999059e182c3ff4109821238f40d947098cbe02020d9c60d0c26015c17182b902a61c140d987a30e12120c4d182cf01360de4040865f0dae1aac0728e908e13183430982e30ba6171c38447a38ba6171c513871189061c2613b81c683670154306861305c60f744fb89890366354a382c6130c22183c305820d02821c1414387090e22120c4d187a311f11c46304860b0fee1e9416781e111ad1c26304860b131a238c513812709061c32382c60913ee237c4c48a07024e0b3c24187108e0701d4304860b114e22ac44e8cf5050e359a084c109139e0a1c02b89d30c261844304860d0c160b8c4c382cf0fee120c38189ea855f0ecc70442598c26174c2e3860d04e20b7c0e3410980ae096415c86130c22182430682e3055e0424381c3d90d371334100c46709d5042605081530cc20a1c0bb87010cb61b7433c869b039e07746f581230212041405a82008e031994511899d152a026c75446658766020404f809d13191986306861109ce18244fb8989140e280c2c6c2cf0563120c26a882c855f174c2e382770cc9096615c815300ea229445e88a71156))) (q (q (ReplayFast.packedGroup 6 0x57c12f8d768103015c4a5899301ca285404d8a4d00ea22c415b814b148e149c30986111afa048c0a281c70142293c029835706560ad45248a4b01020bb46c741c381ca015c03a85c70ba207cc45c8a1f1332039c04d82cf01da070c4a8892501622664716826083e703940848a470a4e183430982e300ae07e407380ed03e6057c731425f877a34f20f9c05701ca183430982e3148e149c0fc81f302ae0adc30886090c1635f40908145015e0284029832b056a0abc06f86710dae197c35d825f06ae26544cb82ed06250ad61d88088855f015c6be812301ca183430982e3148e149c0fc81f302ae0abc04d82cf1afd0abe02b86130c2235f40a280a10c12182c09080af002a03945238527145e02240dd83cd04ae164451141f381ca291c293805703e60eec4fe81d9129d07e603a88ab1c02225c44e8157059e07e444980b1055e057c46083bd1aed0abe03a889704c335ec6be41f980ea229c45586130c1e391c447820d03c21ea2084c0e500ae01d4084894b116229344eb8993142a052c15b80e70136085448d80b101da07e46be815f14aa191c6bb41f98c221744529899313ae085403a88b10296184c2e38123028a028402981c7056a293a0e3c09b055e135c6c386588213174c2e382770c1a184c07282e300ea18442df85d1021222e44f08a1f13322544073825d059e2494076842d150e29843ec410980ae174c2e382770c1a184c07282e3038e0ae41bc810901da07cc0ab81f90106022c130808083f3015c07285d30b8e09dc306861305c6071c1bc810901ce03b415b83770b7e014c19581f906c6180414041f9857207cc0ab825f0cb2197436d86d90d8619bc130815f06ea048c0fc80b1122624a4496892f09a20fa404d890686eb055c304860b06ea047a130c6090c1635f40908123015e07e212fc6650102288c04d899c83f3055c32c865d0db61b64340866f01ba09744e989871c22370a0f9c939128a053404d82cf0102196436d868102de05ac4ab84d3024625640af8d7c8213071c1bc82b900ea182430588a51156380444b889d04ba055c16780810cb2197436d86d90d0219bc0778893016e3a2408f40ef81620372072c0e500ae03bc5268a3100ea22c40538a4713f607340dd8579002a296c7188d2c81df039452380570c26174c2e3860d0c1e03bc17082731cf634dc6b740ef81ca015c2e385d1021206ec00a8d2d02be39bc077410981de029c0e640ef81ca015c03a88b901de042446441cd84f208da084c075148e0422077c075113a053452386090c16076472280ef04be14742cf81bd010e005409040fb80ea22ba072c05701ca293403a88b10c261844304860b01f607cc0ed8015023e05140738a3081f7264c4a5814b01f627ec2bc8a5b1c8a293c0e683b30102197436c866f1462052c03a88b101ce3ab2081c261038d039602b85d30b8e09dc07280a70c261844304860b020607cc0ed8015023e051473082368207015c2e985c704ee040c2c986130c1a07e417080e507b7029c11b42b7806a0ada0fcc0e5014e039c07681f90faa0ade30986110c12182c73342b586ae111a0fcc0e501da039c05385bf0b8e18342e88485056a00cc0fc82810c02271c22341f981ce09fc0fc42b58c2618440a283db1af907e602a803309760ad44f08e2d140207e45478a8d02ee389c29081aa856b1a8415a81570b1a15e449a863701620ada2c6c157139e26245068a031416097404e8521124112ee05385bf0b9e171c30789c70a9e14642b6448581ca039c0538e5b1cda0f6e0a386130c2218243058485028a047c05782b713c226644a8892511e209740958706856f1a8415a80810cba1b6433780dd04ba20444e741039c8a015c2e985c704ee039430986110c12183c305810303e6076c1d58015023e051473080e7038e28e4130c37712920adc3f0410380ae174c2e3827701ca029c309860d0c1e040c13082e10462083c723803301e611ac02942b784ba2752130c0e5014e08dc07280ed01ce3914166826113c238b44cc81f912a22a144928a8704ba02c426b828594ca0372130c0e5014e3914308860f04c200cc1ed80ed01ce39142cd80871afa01b414282b706ee3afc12e89e5071e276a15bc60d0c2213ac2df85d1085a1f8412e89e5121627a44ed842110a2135c4c342858c1a184427585bf0ba210b44a989391202255c4a684d708420e3c42842618c22039407680e70c26171c2e881451afa070e0af84448207015c7188e5a81cb01d430488a51172227444b8221029a097407288c9077e15e44538d5b1d1607cc0ee88a1111e023c014837b06ee1faa072c0750c16391445e81030766020432e86d90d22362c0db817102ee076c453405781ca25d402b8a471d4607644b982ef077625bc4b4821d1c8a03bc4bb897f066e258c0a6809d1c3903be298859681cb015c52380e5038629344fd88071c8a09844c98149142a026c52385270102197c36b86d1149e166c1ec80ef14a9070e306861301ca0b8c02b8a470c16070c50f899914020b3c35441c38c1a184c07282e300ae070c14280a9056e0a1c31d81b300ae0394306861305c6070c14282b703860a1c31d80a90b8e174425d452582fe06a20d3c17f034d0ade054860d0c260b8c52389f713120b3c29283570d2a0adc4c44525948e02a42e385d10a4a00cc25d452593ee) (ReplayFast.packedGroup 6 0x76c0ea8243053e0a52072c09302aa04a4241867701ca27024f0c2eb065e0c4a4efc17313b7088c0d849d7862a01fc0d849d587ae0ca24e9c535127907d60fa8234939f02142cf49c1816604a40834491892204824dfcd25037526ee1508cee936f120c08549b582b239624d8c41505fa176a474c29d11d126ae20585f50bb5269e18489a389e2142a4ccc5b30849139e25584e6932716d42fd498d8c4a188c0a0813f007201ca4bac4fb12e926262fa8440930f162c27a857a930b18b4130498189f625fe191854a92f718b417249778186094a4bac565093925ce2f484f50b7525c60f28b1e92df13bc2dd496d92da2be41c78af492db0e441c98bee92d70fc4275496988d611124b3c0c312ad2596237837892c708ec128495f8be21652457c4a7115d2566278850c88b7116c275495788a2226a4a9c4050849254613f894c8fb30eec3ec494989f6176a4a2c949128a2da40948b0892932524605494f8826126a4a6c5ed0571252e2f6846d0c5a0ae24a4cb6302562c024a2c125024e2b6a4a0c12916191dd60c381bc85133b646b280dc83971e0c3ba83070ed5063e0e58288831b06340c785da927f176c0c78d14927b05fc0de493981560ff2447c3870716128c4474937877a181a49ac22102b63792497c4d1097924b60ae82910231074e0f7818103a524a6202848885f3105421f82f90bb5143e278850e924b0e441c78adc923708ac1684913876a0ce4385c70b06311ae635c8b57077e2d3a35cc3b30d71195633e865500b9242e2028cec80b73a0c02d4907804a008456e4903816202d4566490185da163432248ff82a2399247cc3c30a3e0c5247ac085037a004402948bd879e22f2478c14b1b96038a161c15d05220b0a477c29103a523a615d82430525239e258806d0289238e17386a98d5213aa46fc4ef0a19237623e88db8956139246bc4a706f1234e05b8118919f15a413048c9914e0de2462c40d06f1230605283fc917b0bd419448b9814a01ca45bc23b049d22c6250840d085922be205845b085922ae205842a914f175424e48a58bea09ca44ec4a5113922862fa8461088922760898496913710942d985fc912f13fc27e801a9127044c447c413092d217614f8628851b08f4146412f82ce04ba416c4f10afd2046202848a901b0efc30348078c4a189c1d247f78946126a341c16b0d06016a3f4c03d03511f7e3f481510fbd1fa63f48bb302b2308a3f4c15702a6056c5db47df82aa054c5f447db9bf21ada3ecc2ef067e1c323ebc219044a2c9a3eac6471a1a03723e6c027011e1f343e7c0ef1b5e193a3e6c12b00b51e962ef81a88f47009404b8ed28567085c1678e5902120aca392c091072600ac02f472189560512388c02506661c3618a870b9bb20112382c03300e11c0e1e685988e03124467144e9810a166a23dc47b09c713a430c84e28dff016c341816c893f104c24f84bf09291bf6049802b072a017a36ec0ab046914f629b853d0bb5141628285da8db70be417b85da8db3171c25e46d785ae1b0236ac3c906511b4e1e5836107fd1b4620583788d9b07740d246c982e636b46b181ae8d8302ac11b46b987722d42118c2d704610b6616c86288d5f0b5c16146ab858e0b2415086aa8d5b0a1c0a981048d57090c68a42bd857a0222354c161121d1a860b08d068d37117434ac40b1a511a4626b83e88d170bac18946839bf21a0a343c3d90b39183e30786528cf335a40da4677872a0172338c0a919fd0e861e483f88273029409c83a100e119be3038d848307060c0d1466b85060b0a334cd9b0095199617583148417054447342078416189410346619a16037a32fc283059a0b0a32ec0431aca146a32dc5f504ed19666ed83148ca3052c6dc444388861112323c3bd1b9d18f62ee8d088c77177468840ef829603ba31cc14b01bd18de0a58d408c6b0ed4735439787ca0e5a130c5dd04c1164636c85908c1f1b6433446078db6337a302c6af0da9180e35786cc8c031abc36445c78dae1b422dfc6d70d0d163636e858c8b271b74345400d8c7a00322c8c6390019163631a800c8a4f0a1c0a9821d0565146e05a8da0827b052409e45198bda349a28bc5dd1a0514560548cf08a27177c28a42958c160a5225dc5dd0c0110b62f0842c892f182424b44998c12126224dc609093512563048494893b177c28944858bbe146a219c5df0a2d10c62ef8518885f1784219442b8bc210ba1bcc5e108550dd62f0843085cb177430142dd8bba181a15cc5dd0c090a6e305829a8527182c14942b78c12127215ac03719f90ac60548daa827b02cc0928104827704f4313813a855f1614104426188d2342212fc21701360b3c11641f98c5e0a8c67441f382a60ac20e1c4cd0826126a084c6d30d59040e172861b05b903ee35786c081cb193c03ac6db0ced015e03a8a3900ea28c402b80e500ea03ec08482b70ba6171c139860d0c260b7c30886090c1e182c0818a47038634b408f808302be06ec0bf820900e605140748e62838700540dd410980ae0adc03a86110c1e070c041805303e6391c08480f283e7184430783ac8387015c15b80750c261844304860f0c1635f409080b7028a03cc050805302130d841d2408181220794014805a80eb039402b80750212291c29381c3129622c45268993142a052c073809b123602c40768a530102)) (q (ReplayFast.packedGroup 6 0x35846a28551132611442fe85b30b6a1794211824f032610cc27d8da7060a21326b0cd610ac220fa6eacccf19f2144a4a4c5df1291358641f886f08aa17fa6a2cd451327210c43b899308a6298269ec24f0b6a17f24c9c85b060a210a0c1c993049d01a624e848509fe068a032c2a100ca333c25885810862060c034803d028501962c081130c620194087849c8c6312c42c0801300d2353a032c065021e18c21f5c3eb10de335622a883e8c63160415084311d26068c124829287d71144229884280cb0194087c4ff09fa043a032c6310576043408984b10b0210c40d18d370032353c032808919aa0fac1938d3c87d715cc18f83eb0b0212c41d2869d176d33562c08dd511d60e92318c6311375333e2eb84ff1b6933066678c6509aa335265fc5e70bca1fc265ec24b0529043e150824b0036043c6da4c4d997a32fc26b8c4c997b134c2688c48994b13546524c4b989632f426a8cc084970924125801a9a9f353c1d640cb819635840b64deb8bbe182c12484ff0bb537a66d385fc9bcf11d42174de381aa05126c3c49d1b0e12126eac3cd0b2e37341ff4dd3895e36fe2058dbe9ba3058414b4dcd8b0225d24ddc5df0b0226ea6e5c22b0b59371e2a884329b5736ac09f4dc58b0210c26e1c40d08c20de26d9c60b1b6536fe22f83789b7b08ec3f94db995060a4a6dac1d51a2936ce1218676918b12844624dab8186258a0bdc17b0bf9369e2f288649b47364c3dd4da18bba182c12185ef0bb533ee0ea84ff19f526ee30589ba9b3717942fe4d9790fa220c4278405089e10926c9c19912b1363e2de85c10a89362e16080889b0f175c67c4d858326144a31ec46d0c7926262098988929317d44a44d838162294a213c25504a216e42da84270a1217ea6c0c5f1064611026adc5e51ab535fe0cc88b69afb10842874d7b913621fa6bcc19904a935d614e824305760a5244dc4510192226a6b9c03b00e1359e11d8d669ae3059c1694d6f8b72109a6b6c0a500e1359e0c9824e96cf2d9c5ba812715d5357602a82109ab715542fd4d5985ea0f3c1c3457b89e215ea6abc5f10bb52176305885c9a6b021469a4d53810a0e2a3e9ce5704a208ec3e94d4f87160f1c1d749fd93fa12126a6c0a900a5351e2288d269a8b11442ff4d418bba18ac3144d3f81f2050269ec5f10a9d34d60ed8019071534ce20b801a9a5b11442fe4d2b8b721092693c55b0bfd345e0bd85fa936326c41c5413382ce04ca277c4ef0aa6142a50ec56314393446160827289eb13d42bf4d09882e176a681c417018133fe00981a899f7060421841a1834210c24d3c55d134d33de0b3812c99eb020c0ed8015023133c605b80da934333c426884d713412ea65b88ba509aa2ea2678c99f09aa2a7237fc08f0dfd33be1e9888e8eb702643ad492f876e24ba489c099122526de23086d08fab05643ea40e58166039202fc02900bd26ae0aa89b68cef17844d54577878615da049c0930ced23fe05a88fe99d3087473f4965894e259224cc4a509310df61d9837c8d3b057c34e4a5b82be296a02ec02700b927ce25889f291bf154c46f4cdf82c20b22449c4a51125271e05389c6997702346b8449182be1242539c52d14e5252e13f894a8e03057c3804139807204e25f7cbef00e600440ea4cb58a5218fa24cc1130931324e2ec8d14984711743684bef810a075400c838697d30f540444271848609c25dbc46b08912da600a800f03512d8e00a860b05360a4c69282a10826046a5a8c0970c7d2d3e2ec8274964f35940224b1f806e38d2580c2eb062d1c360ef825e8b330f4c2cc463f8e1a18fa57cc3d915eb05842664aab807a036a553ccb5197615e46494a558616143a4a0ca551282303a425c55d109522162ae85590ac22212551c58b10992a6e2f984fb0a892a563b7884b8ac21e5a3b4c30b06121da2423c5530aba156c4254845908e155c4224491817e1242547c0a11a0d2a366b480e2951305cc11081ae8e0b028438248d382be234a543c50300350df6176838f06f92a1616582c9053a34524eac52f13a92a0e0c381d494ff00c41a18509061d1a761e8869c8dbf1b7c0cc86ee94f717c42a24a7782fe06fa539c5c90b82173c2ea8a719a4a06f2535cd930215276e29489da94d312c40a24a65842a36da530c405084522be06188ae94bf051408d4a5b8926046a52cc5c30b7a112a529c14b14a51a0e047868294ab04ac0928b0494a7026c6bb4a4f82963aaa526c15901bd292e0ac80dc949308ac16a4a4382ae153251ec34b14b90176095805c947305dc2c6405d811e0172518c0c301e103960138129019500be01780e4945f17541ba4a2b88160dd2513c25701c5288e12e8636943f17c4225405f83ca017a50ec4fb0939286623383fe85b712e4302867485b30b6c16c4a1582e606ba508c097042a28363038d770c8600040214a0b84363752503c8b5065e22ca46bc40b11ad280e0a5816e82f716d4128417982f605e42dd4a0189f6144a4ffc5d50b92111a4fec5750ae613ec218469d892613322a6c2210d3915262a685c90a91183e095860e93f736bc06e49f784ba088447849f38b0a01b41d7460f80ba183c065470d8016000c386497b8bde09ec4bd471185d61c42473c2a711cd27be27d854a93d700440dd475b8c921aec19c875a93d333cc4f2c5f50db518fe31f81b09383) (ReplayFast.packedGroup 6 0xbe429586d482fb21f40be8866821b0a840868dd0861b1f2441c80650956126443e842501860fcc07c848b03320c3224cc0650542044c68a81c506fe130c24c8373105913062b384ba88f318ac23c896a86ff0a8403281131a3a02241bf84c109310bc61f882f087e70a8409f43998aa6162c1cc413d87e60fb40444065827a01943cc44c988a221c2133c23904cd04f668f813c896f1404543413d827a15f443784b70f810e1e15081130826224c2528db50936132c2648019070e346c044457d9a3e04f46a387888aab35fc3f9413d827a1e7a1b3c32306cd12de0cc8d791afa34f21d5c5d714f50e664ac85ab03be0b921cbc5550f210dde11d8e4085bb030c0f4413d827a1e4a138c2431b7209c209ec94b02790a5e0cc873e83d3117c21741438ace098209ec06505420eac09e8143106a21e443083770f8a17b41f28cdd073211b468f855100aa21c425d8d450c3234fa0a1c13d028607a43da8377072e0c2c6e987ba83d306643be8a551ba61e220a1c3ab05ba1ef209ec14300ca12c41c683ab106a21e468f82a105061f14438813d125203e414b8dab0fdd04f6202822b096e12d42be858f05aa05a42698d89084a36746fc813d00ba20442bc81e88afb08ac6e584d505a90a5e2f6824304fa0a5a23fcd2b04a1050e1d587670e7e347c258822b05ba1e240cc8cd703da071402a814301f22044186c373045607b402a8cd70af20c346e54143854234540a1823912ed0b760cc88b70fd6364c2f7827d0aa2157416e847f108113e606a847708590eae2ee82a1022617b4449841309960eac12183008757182c49f8db4871309f415c41e9845607a2186c3dd074d0b96278857c84cf0664127417d86162982087c445088e0f5426640b387a20e22034c4150bb50196032894b054216dc03484a50226224c0be80b31b0d01a62db810f00ca347c03482e50eee1e3427d8267061a0ddc1cb8433032622dc3ee83050fcd0c363f0830d116d01a62db810f00ca347c03483ab0d5616b415084050b2221943f88d4501f2333c27c45918c6208ec2c8463192e6164633e87e08757347c15083ab01f205542c845ad90aa21ec3de882f07ca162c6e541558bde05522c8c591108221ec3de85ad105d16462c8867b1a8a21943da85ad107901a631885810b6e01a22c8c873107e15642c842e580ca13ec6d082430bd60a84453861705ca12ec21b854b150609ac149477789f6160424e45ad8ab216b2355c85310d221cc33ec377130d19ee4128d45105d196e16482948b6f01942b185690aa2043c39f87670b5b08ac66e85ab07ce2a8a2c8c7bb10e620ac2c584f5845616aa14bcd15150609d2087c06512960a840878ccf00ca0a5c419885b0f8213d427c83ab0fd913e611d88b704a2064c0618cfb0a2513d62a8856919ba0f8c42143ab999e090c67c8432852f043c03288330f8205f411585510ac616ac2c5888082fb16041508d86821f01944a5811301f2347c087817d10dd099e50e861704c1070e13e82e482fb216c6a2887682ab11a40be410f80ca055408986310962160407c88330f8221dc115810f10220dcc0e1858b0af2220466b85631b09070e2c085ad0b560f742a883ab0a2601540c981ec82fb09f416e41418c2e0b9a059c2a11ba2182c0a0898d010a0a5c3558bef0385019603280b302fa220c1508113094a219c1f281410826015424d8373073105f6059826702fa0a840898d75094a347c27a8967027d13d66d587e682fb0a84059811304ce35d466787ed0476179c0be85fa861b064c21942678166224c15081131ba2099c180c2c9052d099e1508113048636d420985f51bd507261e88386832b13ec2bf41058be225fa059c0650cb602cc43e810504ce113420282a11ac203e40ca886719da36f425981c90fe506566b080f9048634540e28867080a0ddc67684f509660652133c105080a109406182a11ac203e433e82390486219c67684b30fe611ac0e4c973032b099c44541059a3e21d2059c0b310ee041422885fd0b6a179443d84fb0329041668f88688167019432d84f7020a02ca0cac5ff02fb264c127417989f610ca082c451080a0a8409182830b6e33845308777061a0c0421280c3018e351407c867d04721e8467684b3096e0414235867b04ce164465f819509f207240bc817c8eef114467087e08b6f11442db8243080a177c3058a61084a030c33e80f9102224a41c9838f096611ac5db80f10646014402789e900e62d4a2dbc24308a2101421280c30cfa03e42db467d8542365a2dbc451125237a42598323176d15fe1918a7a84cf333c2b283230be2152c2208a83192502ce2bf8777080a339c091828311fe1fb411d85e704ce093c1288179005a02ca2bfc243080a0a8442d837719ce03e468a81c50afe16c42db82a10bf609442a880c319f6375227bcd1f0f11055668f886e816733b42dd8ce702aa13dc059867c8cb7196c032884c9327064c6e3484d9a3e33544c98ded10fa219c427844f109937b62288ce10fd611446708a610fc20c143ee49939a3e33544c988828cfb041433e800c99ab21bc43a8cd519c21f9a6cbcccf19f210c467dc623027d21361828a608cb701944268d1f10ea0a846f68a830cb633ec311813f0186365a32dc2430522196a6f6c2431a2a03e443e8d6190220ddc4334d45880a339a426c0651a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x34c402988d9003a023c09580cb127500b6226861f0c2a13ac26783970bbe17740168c6b08ae34c42ba88fb011e04ac065895a88af0e5c195836308ae1b2c6d78a4f12b531ae2ef85dd134a0d8c2ba4c4b8bc21e02606c39f014a0f1c1fd4bef8b7a170c26584449767088c10a8a2c96c705cc5a8c21503612a4e6ec8048933711344d08a9313351ac66ca86b09527134c26b8a9296170d545364b0381320ab2543c61f0c2a27e626384e4872f11344fc8a8708a611441cb89f90192177c2ad86ee951f032437343978c3e185454784eb0bbe1db43c78a37072d2a3e06185bd0b86111c30f8621028a38940784a878bbe17742a985dd089a177c51b8a6990961dc251bc5bd0b86165250ec5df0bba154a4fcc5df0bba17843c1855b0f0d27a62f9827693630aac1684801844e200221ac54f086a26fc13785da891f0bec247838a817702ec00d48d391a612524d3c1d105310fb61f6801a8b23057c2c8450188261402450c17f0fd1142e20586d4819702c40a580ca80e7188c313820c806700cc03944f388162282181c1e5001600143478df90b26017c0ce84f30606142a4c9c581090922e61cf803911712636310861f027d261e11081b492ff0f0c65a473383c60e4c3994961811a011a46ac55b1345234646a89610256234246ac129024a23524bbc977025204945854977960604ac60649738026014a4b8cae516ca049c5b8479b95ba2b4c56f83c302e60bac19786588aa71e543cb85530f3525ae3cb81990e791e562ad85570f291a962df86a492cf06143f44959867a0cfc5d5493f830e14c40de4929897202bc47fc481023523760a68bb2918316fc0b7489d8106021c1fd445b8c5e129c22d489382be0462142c14b0509220e0b981b0910300dc0d481a30b06127243ecc4d189521ee0c381ba836702ac0d947bf8c820c540d5c00b03551a4619a86908b630f141dc84d8892f17ec2d8850c85fb18ac3df41c98baa125c24d82fd039121e615f810290ef105c223480189e220042864869873e2302432c3bd076e0f146664855842a2d42006c2ed00620032427c38f14fd21361e089e090870ed44f0483d877627e23e7c7cf00b920ce05283c7073e01c40098384905b0f9c2d44825812e011a145c2ab051520460648962851708f4145426388ea2312120c2410556098a400c2e50326071410447f38b0628bc21847eb8a8206f23dfc5ed0f7d13e625784f88fcb0584547405f8122017a3e8c62b11b90ae62f7862b04fa0ae23e2c2251d95183e1248b628567053415943a9804e183a1d3c3a90c460e9a32cc5290cb2276a156c34505591d6e34986490086000c0d846b58eb60ce468586390012000435a436f864611ac1b7422f845e02223dfc46509751ef60648e56857311f415c47af83b6083a1f6c38907d91eae2ec88a48e43172c2e680c080e7028403946d58bea111a355c53f0bb519f615287208cf7058416346318be6152a034c5f500d116de207837481a7186c0a2403f81a600fa2d6cc8712e231aa2c8c161052915f62be8c8f1656078c63d457d8afa077c0f28b208afb2c540f08c708acf329461d40938056024a2aac15d02410fce1f9880308a620221f9c45107e514ae51b80568a030bec1c2437f837a0dfa273cc1b059e303a261c3d5065112661df8d8280430084022448b8ea21d7c155876687e7115440043ed8bea34221f0c7ad08a21eaa1c4c24507110e8e3d787bf089e1ee21c4c24700350e1e1e583f886ef0fac1bb437f8bea09d21bbc84f10ea113c44140bb817202ec2ed42ff882a0bfa186c23d04761f42133c3e1060a113c662417d898e138a086c065095605f422682670c5e1394275810d0279099e0be844d0746099c0be837f05f21eec032844d08a617d41bb82430c1612ac3d883f105e2138c30b861506190dfe133817d00ca0dfc39e85f5089a18ac1c4437f87da05f413385f5089a090c03283f3070e20e4202824300ca0a8411589a709ce0dfa1f9c44d0c56130a1f6c48b10e90dde12180650542044c1bb8d1d052a0fb46c5437f85a20aa424c829486ef044c1f9837e861b13144d883a484cf347c186850104ce13c43dd87a10f7a179c1bb450185f20c3618685550f910fce03282a11ba2138a186cd1f0a0205f4032862b089a17b425d830d0aa214ac1f9450180ca18ac0be844d0bda130e25d85511b2512262f885468747019425586d082fb347c0be430181060b220becd2702f90be62ad8d9284cf1404032417d85f2099c2e2806509560a8430583a30b0e18a4180817d10e90c06032862f048617641508113113a130c18043a380ca140412185c509560a84305856710fa10145308309084a030c09f8a6901f2122440884b306e60e8c30b83a509cf0fc442743a3895618a41d184e68acf1ee46bf87e484cf019425582a10c1635042c3806508ca18ac2e684bb0aa20c341f982670a57268c23cc3090f610c36255847885f30be4186852b00ca14040be452b85f20c3443a4501897e224a186c06509560a8430585871a810be617c830d00ca21d428083f1134e213a280c0650c5e12ac100449981f2122425984e2861b21d41c3840506190e1e1c3887c85f3122c032862b0bda119425d860b054212ac6a085dd08f2139427583a314d2030c17c84030849122e032862b0bda119425d83f38aa2368a17cc5db088e) (q (ReplayFast.packedGroup 6 0x206c10b821d15ae2b54160c1ef04690a2603b8147155a0a2456f851f078625e2144c0f902c623344658bc1016a2ab41608147155a34dc12b828915b901de5568077043e089410c8ad515b62b5c0c3815d15962b340e982c195a2008c702865c83a734dc16081d2846305845678d4115cd06ce0c3817f0312140c46688cb1bda2b7c29a843b15d210cc66a80f3036608c46e34ded8022014c195818715aa2bac10f851d07860c645658acf0296190404d809d15ae2b8c1b086c105ae03ca6f5c21f15d6084c56b819d0d91368e6f58adb1bda368c56a4def839a21ea6f5c217044a37aa6f6c213043e37ae56b8aeb1bd302ac71d4d438a3a350a6ecc87b15a9073605381cd15b133ce1ab897319e537562d08ae29ba7168c56b4dd18b4e2b8a33cc67901c5280e1a58adc800f055c12e8de51b82386c00381b6833b14c457480850106067455680a90d1a164e6dc8ae2833b05d40c9854115be14c4574808b00460cfc02386451406164c56b81df19aa0672501c0ab15c6280c1da83b915be15045754a0381562b8c011851d1406244c56f4a03959e1504575821f0ca22b2a364c0a7155a2b3c0558ae301161b245698a031ba206f2501c08b014e2ab40558ae3159e1b245698dd315be280c0de4dd3959e029c55680ab15c6022c35a4a038116029c55680ab15c62b3c3648ad30312062c00c814b010a2334465832908760cac5728ec509ae190c3248e151b5e16fc6c480e314062b6c12b82cd0601374646688cb076a0edc56f8bc115cd1b260a5821b0d9219442a68257076e2b6456d8ae710330b5c66f465f8426077c351865f039d1abe0ac8aca89230a44248816107aa022404588cd1196206456b80a703a62ab45688dd115a61b2412b86af15b1374643d87750be609bc29d85da9a6b2b647438ad090330a441ea81610112206457084931a6920661ea81610112206467ac43915c9206614881c7024633d232cc0a90cb2374456f83c91baa374c28e852119e620645744dd58d26342c07180df04ba240c6628ada9ba7277c12c8ad09ba3088c2948dd10f522b726e8c6bb0d7a342c6aa80df1b97001c0d8465986560d5c56f8add05d60f0c3d486590d76001c33048f586ba14d447a83289b57048c08c4d89843a37926b1cd63036935be10a8cd79d1e2b5a5e2c02515b91b1e2d38ae88d2335bc04e83b30d222b5c49f8cd71bca05340a78adb15ce16945e246919b0e24940538d93013a0ecc26b86910d8e16fc761816e927f084c10a821915aa2b4c49f8aea9adf0cd46c949cd8b4a2b5a4c2c32d15b91a060c3817f040e2b8c1da81dd159e027434082a3041e188c0a2898505ae2b624c2c18715aa06240b8801515b60a4c6d5821d023236246b78acc8d03061c0bf83db040d06ce008818702fe081c053805315aa06240c588cd119610ec4e681b315ca2b8c56c8acf1596135c0a583db159e027457482cd130a05bc34082d7159e027456d821d0aa61504303873787722baa0bec17f15a21cdc008805306ba2ba40c5843319aa02241ab88cb119a062421d8ae315ca2b3c26b817d0f1d371e56a8ad115ae081c0ef87388e6f232c466818b031210ec0c381930152029c56b8207030e2b540ef8ae515c62b3c26b88cd11962f0427187369b7b16945714db98b4e2b5a6dac099008d36ae0ab8aca93d727ac0294da99a6e2b426d1c87b1b4309ac56c4d978562168c5744d9395ca362e0768ad892ff027c111833912fd361e0a58aca9a8f14846a34d85959e02b40a686a115b5360e1678ada979716945754bc595d613a435048358e222b7240cc0130ce11ea629482eb07860c6a031c2a700c605123d3c7ef106a0aac40c443b887610dc2ed47a18f521e8415587a6978310f421f8d2489a32f042688bc48f931f243e084510f750a6614f829895db2bb40f181df15e12bb657681e117952e866c18ba107262b8a6c1c395071e2b82292c5df0a4935f600983289af302c46e04d6f9be233a26b0c14b01c5355e01c80da8ed717843b54d4784460e0a547c02d153d1dae547876a9a8b1dd449e820e9a830f14328439f873e356269fc5dd05022912695cd770c8226b214cc29902ba0a4a693c15f091a047268ec9450df117be3f3880b055620aa0e1c5ef0385346e0648d099ade094267dc40b1aad25c623a88aa92cb03241284941928225c2453c8a712c933e6253846f085d339e0b382d499af377441e4cd595a2142456e4ccf824e05b2323c6471b5226aa517c4ad145e3712449c01708321fdc4498494998b057404441a18b06068265ac20f0147028c038423f89fe067c6e240c5847e03141284ca58aae16aa100c61f0c2a0802649c30b134531c64618c71152d321e7418cba98f70d145364c71867229f2635c099012e2882625c0b101c1260e2ef85dd0aea2912016c44d018600b4078493b8bbe17742b648d986aa15d21cbc095008900b61cb802d084229b422685bd0b861b2c1d4c35d088d0e1e09586de805b0e5c22685df0b7a17742e1802d134a111c1ae8574805b00b462584d7072e11342de85c3088e111446c8d310d9623ec54b895b011e02a41c380b1071a0ea246cc35d06ae2a5a365c5df0bba15d222bc5df006e06a40c081a50c42187469882b50419032e2de85c3088d00b61cb844d0c3e185426784eb005a032c4d282b11305032e054845704b2) (ReplayFast.packedGroup 6 0x52c32c400780ee2ab4003807515c62b640768ae506822b7203bc00700ea2b8c1a28adc800f01d45718007076e2b9c0e68adf19ea01dc569807515c6001c1db8ae702c22b6c565825d159e057c48181d309ae0a6c142400780ea2b8c0a3800715b605740b08acb12062b9c08a8ae501be19d4302892e822b09b40f9400780ea2b8c0e98115000e2b2a14dc083059a0b3c11b8ad6800f01dc569807515c6074c110800684db01d457181d3022a01dc569814704da0e0a12ccde51c2a0ab20eac2ad15b9074e04e8ace822b14740e68adf00ea2b8c03b8ad3022a2ab456781d306ba0d6c5748add15ca148426b8aeb039a2b7c03a8ae3028e075412c87090c0e171c36183e9071a218c24084cb09722b9a12cc1cd15be0bd403b8ad304422b6c0ae816119dd075603a8ae300ee2b4c0a38ae117420bb41f486c50d861acc303884f043608545688ad515ae06040f781d483a72b3c0e68adf00ea2b8c03b8ad3010e0ca445e82f715c20e9c4928acb13ee2b6c0ae8161159a0adc57384831075045612c807715a608840d68adb022a074a12ccadd004a3ae20fcc59915c10736565807515c62b3c1da809d0d6a2ab46c98acf00ea2b8c19a83b500ee2b4c0a3809d09ae073433a8dc90d7e180c18c857708b2379410a8ca480eb2b3c03a86751596073603b8ad31ac2073414d41f39b162ab203ac6bf03f207cc5748075155a01dc569832b06ae2b7c56e8523160107e603a8aad010609640f98ae919aa2b7404383ff113a264c3b78347109611f457241f380ea2ab4567807715a6233446581f915ae085404d81f283f30d8c0438083046a1b041ff81f9113907ce03a8aad06c607cc57387c50eb107ce565815f159a058456d807715a609740f98d690f7d1f161e087c515bd1efe56d807715a601d455682b115122b423acc1470e12342c5658acf00ee2b4c3ac890302ba27dc56d4759828e037a03ac7bf15b605745678acb120601d4685863880eb01d457487bf15b605845738acb02ba240c56780950fb2223c56f87c5028e19246d68ad10eb21c223e2c3c5077a2bac3e28ae08eb301dc569821b042a1d62447c7bf15b605745668acf012a05845738acb120601dc56981470782293450881011a162b5c10d864915aa36b42478ad08fb30cac56e8025164e29323dfc7bf15951f1617a89d48f7f01dc569825d028e038c3398d5500ee2b4c12e81470a9a2a2448f809715a21d6656a8ad7091f07bc36e407580ea0a1e04a8ace80eb0a1c03b8ad3028e01d456f8523067e1efc136c22115b6073408acd65009501d6247811515c209b4573828700ea1ab676c8adc80eb01dc5698147010e020c32186491c2a36bc03a89370b7e24d410d8adb02ba074c5678acb159a0ffc4818483099e042c66d816e891f01dc569826d15ce0a1c195804b0c8638546d78935039a2b6a08ac07715a60a1c0a381150656351c57583230e05045617a807715a609b404388cd119622f4687851d15ba00941a580470c8635445058ad510be223c2098115067706340ed4287940601e414382f38c86012a136c07715a6051c0b0826c8537097456d42879b5e01e403b8ad3028e0734136cadb0a9a2b2a12dc09b159d07360a3815d039a2b2a118c0971b59074e0ae87c5159506ce6d08ada82fb14d40de407780ee362c0be4077959e2b2c0788aad012a06cc575833b02fe2b4401180430c8636bc0e980770fb1074e0a38a7a839b240c06f41b3955a02540a382310366073400080231b822b4410c821f091e2b5c0e98ad4839b051c04a81b30cba36dc566822502ba2b6a0bec25b010e233446580f304d209b4143817d0db60cec47a8aeb15d207346e9428781e62b2c12d8257159e358433686731b3a0424224825b04d209ac12b8acf02be240c143818713810a1e0af8acd15b62b5414d82870a4e1ab40b384c70eb1096e0a380870106233446581c1037621ec28e8011031606240be8ad500a62b7c1958acb1b7605840af8adb159a240c14d828701be1d0433a8cfb09961afc3aa8757062e1014179825a9b7706ec0418011010e05f45db805294f7037c0ae8902909b00dc0d484fb110120d604a8834903708d456b433b837a14c43f58adf067606ec5658ae904ae06f428e814701c619d468586bf0c92362c556833f0092001418b433b837a14c457487eb15be06ec12b851d028e2b9419d8acb01c619d435f8b0115b91f667538ae8897b213425e85c70d7508c61e183c515be10e457341b38b12095c04181bb10f607040bf8ad515a2087c3ec823103662ab23ecc25710f62b5410f81bb02fe2b440c58011038216240a3808701061f64029817d06562b7c1e18d2b013a2b8c1b18a7a8fb32ab403b865115d20f0c29a8ade891f01dc5748aad012a274c49e8adf0a3a14c457583c3106901de03b8aeb155a025456d8147010e2334465881b04ae34dc5688023038206ec43d80430a3a14fc2a08ad51c2a349456f8d890fb20f04570848f15cd206e5568095028e206c4bccad100463b0240dc07715d62ab404a8adb12f22b7c19f881b00962b9c321815f1a8336bc3e2c51b15990a265568adb059e085c04a8d3715a21a8c0ee81df15062b5203bcdd3155a02541448acd02be01dc57383c50f8a095c69b865115a11f1656d8095028e36ec08487c492f3150449e481b812a051c041833f0782))) (q (q (ReplayFast.packedGroup 6 0xeae07080f90aa20b2412c8acb02a203ec3848d0b0a72146a164c721075615142ea80c0835f0f2457140e195960d3456580e107662b4c56c825d15b6095c00381af15ae075616b82c8835f2b2c0ea8aad035e147407d80af04b619843ad43b38a7203820eac1af0646005c007811500a6021468784171b1611120d7cacb015e005c0d7832903aa2b8c1ab8aad076601f403c80df1aca18d21d9c1d515c606bc0038cd71596096c0dbc34d036d075656581d5069b052c56741d5869a2ab40e98acb015e037c685864903a90d3600b81af069a2b9c21c8ae506520cac56580af06ba2b3c5748add0296135c2d080df15d619d40f986010c0a2b5c24883b2869b074c56580fb015e05641db8d76836f2b2c07d80af1aed06be56580fb015e0ec41ea83c915ce2b8c0ac81d31aed038656580fb015e03841d883d507922b9c571815903a63702070c00f035e06dc57180e11a9a2ab2070c34d15ae005c0d7841706522b2c05780e108722b9c0ac80dd1a16096c28e8acb01f62334465875b15a606cc2a080bd15d62b341e2810081c30d3456b825b002e06bc194851d01f62b940708d0b0c921d6c569853515d20d44025434d836e2b8c0038990836f005c0d783290a3a03ec0e9857715ce10e45728115155a1964070834d15ae19cc68586031aaa19245698045000606da32cc0e11a16192432c457783a62b2c07d80af02b20edc6e041af81c2342c3248577155a06bc569860315ae096c31a8ae30cb3096c0ea463586aa1ab45744603802a001c3018634835f15dc55680e11a1619243398d55035e01e431a457781c219d4300832b06ae0d6c5678ae315ba2b9426b83b30aee2b5c31a81f30e6d06be19580fb008e000c0d740e1959602bc0704635959603ec05780070112022c567814b1b81180e0e787eb15d514e600a8e048907095c0df443b848e340a1beca0513b50966003808b03a6087604483cd15c506ce29d85430bb5067657180a9155a0cfc02540fb81f600540dd80fb033a2bac11281b2833b03ec0578015033a0f341eb83d907a62b8c56f8ae715c208740df8257130a2b2c5258d0d107908760ce83d715be0f4c57082ef07b22b9c1e68ae301f601fc0578017001e2334465851d0a622ba419b83150d6e367410e8283049626ac12c80bf159908760ce851d07a62b841ec8ae707ae2b7c0578015000e076c56a821d15b60b2c12b87d51595067607d8015000e02241be81db15aa087456d81bd033a34d21bec0fb002e003c00a88cd1196092c20b81bd04b314e435540fb95a6088c575859b15a6086c56a801503b6088c57583d315c20f64573825915c6086c56a822115b602bc1418291159a120c4d5867f01f60df456e425984462bac00383cd1add062e46688cb17822b9c0c4818b08762b94575818715aa087c1dc81d300320044301832906ba2b745568acb02b20962301caeb010a0c7c30180531559180e1a68aa2891f15b42a98ae8839f0ee41e18ae313222b7a004c1571c2a074c6c48ad50c86365400486070442085c5698ad71bde2ab43ba851d0a8218d456f417782ae00146f981d3119a232c0228339069e0d3456f8ae915ca29cc21d400582ae074c00280010046037456886751b9224f435f851d0c6a2b7c2a08aeb077208946f2416b8c8a1b5c1aa8adb15be2b7411082eb091e2b540bb8a39015e123c56a86d715b619242df86430d32001c36086dd059a077456781cf19d205341418acd1b5605aa25ec4d5029e2b7c1da85a115d20d9425e8ae48b8f001c1e8868d07a2171c5758adf15ba001c55686030a3a14a4569893d01122b443ba8ad50d922b2a301c3b503a61c422e3cadf15ba001c1e8868d155a0ed40e986870a3a1c422bbc6050d7e2b74248884315bd124619584d703a615dc57383b7029e0fa41c6849110c515de3638bcb09ae074c1ee822706ba2ab40568add055a19242df8d850d42360c0b743b383a60f745708ba107660fa20f9c3d7000e1a320e3c3d7159e001c0f9814f076e135c0e98007042a071c33181011aee048c30289291599124624084b888fb029c74e4459959e02ac14d8ae7029e001c71d8aeb078a2b741588ad10a3a11f456981730446116456f8515099e06c436c869288b311644ed447d81560d8c1ed89eb04f22b6222ccddb0f510e0e34b8d510d7e190c18a800500910d16357833903a60f0c10f87090cc6342c35f8345070614a456981c104ae2b2c4d68a4a8707087c1e181d31c190d160e986630d7e350a13dc51d068a2b4c0e08237046a0a8c6a285830ada09ec56c43458a3a14a43438aea85ef2ba415bc5a315d50a6e05483cb039b001c0444115822a004c0e68ae90ce209b600989c715ae24fc567809b05ea2b8456e8ae317420ecc21c8ae509ae0d041f486c31b0e181a0e6c11505ea2b8456e82e9039a2b8c5d083b31b162b8c1a181d3159e2b9426b83e90d8a1acc53f8ad1056a36e20e6c115015225ca08ac3d50986045456985410a6a2bac03bcae90b4201dc5714161800e08640f94115839a045457183d5159e001c0b0821503e71a3456b416189861474565814b02c22b6c0e9895d02022b542488acc839b04545718acf1596052c21e84c30a3a001c46688cb00fe0ee4575853d02c22b6c350867904ae0b2c026824a82c309745468986822b0f5403bc0070152022203acacf1596) (ReplayFast.packedGroup 6 0x1c0b0c0890446004c5568007076201d408a8adf1322375208ac33f0c7d01d60098001155901160038089000e37a45718013155a0f4c57083d715be39c435f864d069e074c0228013178a2ab2009c1150a3a05dc00981c715ad004e0bb807515d6001c10e80130d8d04560098ae902c2045456f801315d206d4569852300ea2bac00381c715ae169c10e41c7822a2b7c03a8aeb00262ba456780071bd2075411b8ae301122b8416681d3076a0cdc1ec82ef15ce0c540a784d511821aea0dac11515be01d4575801315d2001c0de817701120f3457186810b4e206a0bbc01315d2058605380a90b2504560098ae900ea2bac0f98ad7022a02a46e8411580ea2bac03bc3d7039901d60098ae900ea147428f8adf1baa02a4679407580ea362c572811500ee1e6c568407780ee2b8c03a8adf0786004c5748add06620bac18a86bd1aaa04545698223036a365c56b8ad91596097423e8ada822b05843ba811482c3162400980750a922ba408a8def1ba5045603b8ae30152001c56a8089078e15e4570407580ea0f245718077802605da03ac0770027004c5718acb022a2bac03a8adf06ba14bc4ea88bd003209b457087eb15ce2b4c0e38d9280eb01d456b893f1596004c5718acf03a6364c1da814b066a34aa08ac07515ae004c6de4075822a2bac03a8ad8822b004c5718acf000e07cc0ea8adf0d222b8203acadd159e004c571816101da2b9426b834100ea2b7c08a84e30ed901d60098ae315ca0d041dc81d3159e2b2c0a583110d220bac6c880750891058656e801315c62b3c1ae8adf097a1a4457385c715c101d657083d102c1004e14d801315ae09646c5844880270a1c2a8804915d60d8c0548053002623d403a4287927e096c2a8804915d62b2c567829b15ce0f140a58adf0ce200443208add0f520bac569831b0a3a120c478425987920d8c22c8d7d138d07561e9868c837f0ed4196866483172b7c569821503a60ec42d28aeb07a60f645708ae705de26140c5419d95d60f4c57083d915ce261417781d30762061c56a821303171abc6c8417d81f60f5c575816b02ef1684574416b831605f2085c8cd1196067207dc007011207040558ae315b2095c1358269159605dc56d407580ea2b4a024c10b01522ab40248ad715d20f346eb8ad3042a096c381851d0a5e2b7c07d81bf0c7d03ee07d8ae700f22b2a085c3cd0399012657483cd119a232c055870302160fec0248ad901561b0416c85850469042e2988ad308b22ab428e832b15ba009456c86d7159e2b6c04a83970442190c0b58d5111062b42024c3fb09520ffa000c25b15ae074c57180070002243c57340019596096c56b81d315c6001c4c88adf02160cfc35d86bf1a16193452680010091042e003808b03a62b8c12d8ad71c762bac4c8808915be0f1c08582ef15c106de0db857915a906de1df87751b2a147429a8dcf15bd04f66ca883c82170cfc47c410986aa2ba400389911ba503ee1e08adf06aa1f12070c07915ce0f0456f83bd15c20bd455683b101e20d4c3e283f706522ba41ce853715ba12741a5876f0ab611b43b84079800e243c5678aad15ae01e403e83b101c22b4c07d8adb059e0a2412b8109099e137c142816f0b3a000434285410a62385456f8959072d042612b8acf059e01f41d88007119a232c266813d0bea12042098903159a038c692866d0ce63674084810b0a4e0a0c0ed8ad4827b233446581b681f72b3c55680e115a62334465813d01f606de34e8ae107762b7c2a0819d978206f207dc00712062b3407d82831b420b2a09ec3b1000e137c09e86870a8214fc56f83bb15c2140422340e180f201f403f80070c6e288c12b8adb19be0b2c166828301c2240c56680fb099e05bc34385bf0a3a1d6a07dc07d15f21204535863881c30ec40038089017e2334465828f01c22b841dd8adf087a14f44e740e18d3a19f452d40bf800e005c0708adf033a2b3405f83b107820eec1da8ae715c22b8c2498385027a1a7205fc0bf15ce03ec0db8aca837f0ccc56e40fb800e022c0e9808907962b8a05fc0fb15a6005405f81bf1d9e0a1a0dfc0af159602fc0ac82c8817f03ec569825701c212cc0ce8acd017e005450f81be81f72b2c07d825d03aa2b6a07dc0e115be096457585291596056407d80af075507561898ad7000e095c0ea8ad884b32b2c0ac80fb015e09646bb43139596056407d80af04b635da0d5c5290c8206ac18d419d86fa2b5c12d8313033a166c575437d833a2bac56580e115be03ec0038259062602240558ae3076a0402189c19d15d62b2c0a880e115be03ec1d883d3079a198c5708ae30d7e0bbc4c28312833b038456f819d15a614a456580af000e0ecc1be808b03a6096c143808915c62b5c12e83cb078e2b6c56c8ae715c20b5c335864686fb038456f83c3033a2b4c2948acb02a203ec72c86631aaa1afc1be43b381c22b7c1e1819d15a614a4565815101f602bc12b83ab9b820a1e0708adf159602bc003808b03a6022457183cb078e2b9c3ea8ae0833b03e40ce8015087606fa0cec015033a36840dd419d833a2ba41d581d304b62b8c56b8459050e2ab21d5c19d15d214c429c80e115be2bac1e18acb02a202bc164c0fb1b81067607c80e115be2b2c0038551059209641d583b1076a0224571819d015602a4567864315ae36bc28d82570511)) (q (ReplayFast.packedGroup 6 0x12220f0c03d1a4104de0478cce816f078474d407582be02dc09b80748447172c5a7421d8ad21e642c585510732268c2bd85a90e7e0dcc1c783dd0efa16ac2c288071001086e56182b1196d07e6283856c83e71afc0df41ef81ae10aa0f5c4fb1c7a1512024c62f09560a94471804883c712ac27541d588e2235a0e9c58510b9073e2338448839b0324214412d819204b20e5c58b111503161e683fe805305cc014868f060637e42c680c50101071e2f88446836f20ac064871482d705ac5768aee836b29c413a41af8c5a25420d5c2bb048622920cec5e70bf5066e13e846d1299065e31e828083172dec6178b17179e320c64283910f9d05f608c811f02be12520bbc96d17d905860b081650ef105ae02a8aed179207945e8416980aa07842d6416583960584182876e82c31da40e5413d875e128c1c583a68237046c02f81e11825046e60a81e31831045622783e7061215744168511084613742d785b1032e066c203840902d205941148d8c8217234c4a74109816e046a07ec0391ad903ee01c807081c311ac2ca4005910a0012069c02b011e049c32a8106817f30ac64084d318fd02b61218d1080fb186c31389f880f301e40f081e318ee0e5463c407980f207946448395191901e6636839518dd00260048b2d162e077c59140778c2e189416f406387e23402024c62f054a0b82022c05903d5010e2c18430802702940374009801232440f18c7c801307940f08c72800f18640694005908e2112000c00504ae01145698acb00ee000469b8ad11bd63762002c04515a62b2c0098aad00ee000404580bf000e001456b80ad0432084c10b807915d62b5456d8adf0092061c19f804b00c635043214005808a2b4c03b8acb0002001456d800915aa37ac69a4009800a2b6c0228ad31596004c5568001011602fc003818700c62b3432e801d00462b440f781a2800b00040558ae3008a2b4c5658013155a01dc03f807b011608940028aeb0086190c00489fa80c70a4449688ef02421294031404595b2000403b821515ae088456d82d706022b2c0098aad0002022c0228ad11b5a190c6d7807700f6289a022c07704422b6c10a8ad705ae086c0228ad480f301dc10b8adb04262b5410c8aeb042a2b4c6d08ce480ef03ec009807d000202b403c8ae1159e04f456f8acb01fa2b4c03b86431b5e354408583f502120384575410b917a14746e5863880f32b2c00983bf077a01e203bc07715b903f608a8da900262ab403e8ad7022a000404580071b5a190c32586990d4e042c56a870d01fa2b6a085c07d15ae045407d813d15be3364672853505ed01f608a80fb00fa2b2c000808b00262ab40558ae3076e042c5738ad315b220642a68ada822b03ec03e8acb0002022c0098aad04ae0454569816115ba37cc1564161959600040098aad15c602ac567863715ad045612b807d159600040458013155a04544bc410b827a2b7c1db83b915ce2bac2a0810a822b04f456f89d315d205fc0de811515ae150415b413d9596004c1da83c307822b8c03cc07915d5045600080070156073c5718aeb076a150456f40fd82ea197a07dcacb00022b3c0a5808b00262834556407780262ab401280010116004c0218aac808b07bc1194001800e0224000804515be01dc57183d7179501de02280fb15bd0116565834d00ee2b8c000804515a608540098aad04b62b2c07e851d027a2bac0248115078201e603c8ae6827b00040228ad3042a096c09e40fd80020114569821504b603f4575813d878606aa07ec07715c600040228ad3042a004c55680490a463a040fc4077808a2b4c0098aad000208541da825b067218fc28e897f15d60c440c5859e80eb123408d4045800e01145718d3b15c201dc03a8ade80ef011407d8ae280eb0114571800700ea03f45734075808a2b8c0008013155a01d419f804915d61abc10c82ef0776096c6f28ddd0636086412d8013155a2034321851d127a36b45684075808a2b8c000825b00ea2ba40248aeb00262ab40db82f280eb00040098aad000e02241e68aeb0a3e08643578e80808b000411380451b722ba2022c001008a14c45e54045808a2b7c0008227000e27340de819d0111011629a807702d500060098aad15ae00045748075027a2b8c0228ad30a6a05f2022c13d15c6074c56b8075008a001c0d7808902c20ec41ea83d715a22b9c57589df044635540bb41af827a2b8c0e98ad700ea01140038ad50436282c6aa808907620f545738177936a2b2a0b0c2c115ad04f656b807501f70f240e64075839a2b7c02283b1159e004c41a8aac808b0114569851d00ea2b7c294859715d501d600380890b160f5c57540458a3a0004574893d0eea07040228ae30d8208d4151820f0b0615bc247835f1a45011628e800115d21dd456a80070b2e2bac044816115be004c556834504f62b9a000c013155a000428e804515a603ec49e807515a2008c0b08adf0a3e0cfc575804707a6190c09e8ae082c3004c556817d035d011600080070a42148c575863315bd00060228aeb000e00040b08ad2800305dc003808907620c9c56f81b515c60f2c6d18ae700262ab419f86af000237820dac013155a0cfc56e81bf004a1afc3268db482ef004c556800702ee2b4c07d893d15a201d40da8adf132205f457141b580262ab419f802307621c2a0bbc04515d6) (ReplayFast.packedGroup 6 0x7e15182a7043a107400f411588c21a5205cc0b9024a045414f8e570eb902e60928115017203240b78874822b02d405c82a30c4e045472b80c3019207a43b04115816a395c05c800d0c4e030c06481e90f0202e408a80b501fe04ba08ac21d05461d8c30d80b9001a087414f819b0f161d5c6b882ab0e8d02e6153800d0dda02e415381250de502e630d862705460a7c15386e5028618f42b186e3047a1b9c377811504a20b74374409b88d603cc04d8015082e02e4070837e824b05740928e5682bb05d414f800d02ba04943138c231006158468b4175853e00340ae81250c4a20240ba85511a2d05d612a842703261214409415d853e0474092817b08a21d5208ec627136d02f605e811d02ba22920b7c62705bd049606186271456049415382a3036d04960ba80c90c4e030c0928de703e204940b7821d0c4e030c6f38175019204bc07f877e83e300343c04175854e1bd2092c2a7024a032437a41258c4e030c51582a70e4605d40b781f102ce08741538627018628ac2ff8561024907c600682a705e6003431380c3145621ba0bac5f7001a189c0618a2b06ed04be6738e2b051a089c0c981c5040e0154097416f8186189c515829f054e05bc06486e282df0a7c3aa4137850203ca092c83f0e320184420400d801a113446b82a70dea04940648788824b395c05a41078ab62a5205ac29f0ebd026e07980f5006a036a03ec4c313fd018607f812c804f0d5424e400d88ce189c30d800d09d5007e417882b036e254a006c01f08ce003405586270c3613942628088801b0a7c10e82a7003e0474233800d004e2ed412b8c1b099e0a8c0ee8c1d00fa018404d8ab7012e1a8c71587528137039c6078b65013602c4142407d842e0854610826b182d018614f821d054e007c08e8467001a009c5da82570c4e186c0ee8061156e039c2728c0f09ce2d943e68c21160a20cc3f282f080c30a7c10e82a7003e0474233800d004e2ed412b8c1b00c230841358c170c6e303a030c29f043a0a9c00f811d08ce0034273402788ce0a7c10e82a7003e04740068c1b099e0a8c1628c2109ce077410b8c0f029a018200fc46700f9003623386270c361394233801f001a2ce4233800d054e186c01380f480c3026c11686a502dd003600f81d508ce0874153800d00c202d45868b71106607f410282031aae31746198c2d187602bc62781750046240411840b5899e119c263801f001a0a7c15181dd029202540838afb041619b43398dc91a1637c46aa86850c9205bc0928b2b03e207fc5908b1502ea02d2092c29f054608c41678b15167e07dc74382c516422c6c12b891e820f131c26280a5011101860208a30801b007c23384cf001a04940308d0b0416041a092c467003e1a146e4820b054e186c559802715f501862678467003e0034030810797860524092816d01362bec1018bda80c31a7c061801f098e119c26782a70c3605440788061004e03e414f82a303ba2c344a0816d01362cac0f88b21016b33a41638b3e80c3054406180f9099e0184586894102da026c59581f103fe2c840ba8b1480c3030c07882a70c36009e38282591a61003610e8107041637246858685001a009c0738ab103fa081455f81751579009e00081fd040a2dfc0ba8b78801b009c0838151016a00340738b7100c2026c0b6400d854e2ac4419820515922af40068ac680c303e41538941106608145d18b79001a2e52013c02701ce00041018b86804f2ac41018ac0803f119c267821d03ba0c340308127029204dc37f8685004e007c6e4820b020f2d7c0738ab280c312cc03040e585b61c52030c4671786082c3368d0b1b3a37e4333864900c2039c55d8cbb05220e346278393066631744318c5880c32f0c0a880b500aa03e44a08b71020e03940138c4f080a01841c98486861b2f8c1058dc90d0a04dc6204303811a388a178cc0f176a309460d8499184d087610e84670c36189c10e84bf09c90b7e0618a2a843b087414f82a705be0bc431283030e52205c3de886e86070c0c44d878886071c3c39184511a5a38ac2ff8d9b0b66064c2a8872d0846280428482d885eb118445842f18e5e20743de8874846f135411b42db85561c1a10ec21d0bda104c25f846508890876151829f054e087416d86271b7e202c16d87ff0c360b6c387819b0192259411d830d04aa346c3f08cf703260c2c07c83030fa50b6e30d86271b7e066c37a823d12ca09440db82f5056717bc169421d85460a7c153846d043906d62eb81b4843b0874313861b05660b6c17884b3066e1d9a16dc41305b50cde37a8337068a36fc437434582ce136c1f38772866f032412885b9047a1094402844f102d087630d8261028608743ce43138e361c7422787168607189c31281c908610c063108613036609da17bc55b0f310bd643781670e450bce064872885b70b6c24a42f18566127c25f84e107e20b6a16fc6271b850b6e209844285b321c46bd872a859317342e985d9067505f60be849a817b02f408f42c1819e035c00d4137829204da070c5f101c10ade2f08cfa85670e04449410d8a0e04320f7c47503dd0ab631788da8537029c4f54291803e2582147c4610a150a261e38868850f09e443c427b85461eba136c1870c1d096e04d82b284b312a4178423785b63aaa039c1a5035206040394229879e22f421b81b30a66)))) (q (q (q (ReplayFast.packedGroup 6 0x95c0548d311692332462b80e9173a08143e6407f80f600dc1328d3102fe06ec029893d0482095c054807f012603740768c5f16a62e940d181dd0f99037601b826500a624f40bf81bb048202a4034807b00fe024c06e899d006e0994029893d02fe06ec1208525011602a412b852d00d201ec03f809301ba2dbc63180b10786370410f82f081bb09940bf80370376095c02980a9011634c406e83c3040a038a06ec14b1b8202c45c640938082039c074821a80ff01ec034803704ca014c49e817f0376147404582b51a6201fc04980dd037e1aec68580ef01ce03a459c40ef84ae000407785a51621037604982651a622d040768b30812705fc13280370376014c045893d0a3a01a403d83b5048214b42f982570a4a024c06e80e901da05dc4ca8b6b016237040ab8159188a10d46284177876a052c6e080b1171503761da8257189e052c6e080b1172a039c6564093837e037435b85071bf2069c0ee86fc80ff00dc03f80e9194e30ec650814b065a099a03fc2570352141c03f8001160e2ca40f980ee80ff0ed406e8c39170a052c6bc407b806e0994029893d0a3a02a415a8d3100f601fc5dd8af117b22f6c0748b5d02562f5c04987db037d01fe01b826500a624f40bf807b0a3a02a469881a90a0e01fc6018aff17ea03761ca802b065a0bac0df86b1061d01fe01b826500a601fc07680a90b4a2f8203fc03704ca014c0548c070b4a2ffa03dcbf701da2f7a034c265056a01ec1798037127a05fc0dd82410a5a2c7c0fd81f7148e34c429282ab048601a203dcb1f00f600dc1328053127a05fc0dd851d04ae02a469881dd02ee084c03f80e3035a319c0748b75016231540f980dc835b0994698803700a602a40bf81bb04ae0774071893d0a3a06b407380e9197106b612b81ad0f9a03bc5a381f383e619d20d6c001173606b40df40e399a2318c5ab80e90f9a2e9a03fc07f00f6095c07186750d7e0c644f08335198d084e0bb803704ca014c49e817f037601ec28e825701520ad410c8213043a0cd41978c9e842705dc01b8265127a05fc0dd82410426291c0ee852d04ae0ad46988525043e086411287d7186e32743e680e9170505de01b893d02fe06ec1208213148e05dc1128219006e099449e817f0376090429682b50a4a2f5410fc26f00d105de13282b517ba00dc49e817f037609041098a4703ba01fc10b821f180e00dc1328053127a05fc0dd82410a5a17cc28e80a9011634c42928c0315fe2fac19a8e8704de03cc05d82df05d22ff40bb82590e4a2fd210fc0ed17cd084e0ee826502fe06ec12b82b51a620bbc17d8213043e08646188b1d191e1f340748b7c84270c341098c99164a30d407487cd17010c366538b2f187a03a43e68b8885f7099415a82fa85df00dc1328053127a14b40bf81bb0be614740548085056a149417782fb85f62f4c1098bdc85f7099415a821f04322f42177c07f00f6095c07186750d7e0c6c18c82e905de0cd41c482850716333410f8c9685e70bcc651821f19150bce10982191929087610e80e285e3052c0ab8c4885bf176c17d80ba85bb330c1ca8b4c82a3307c6578c431676054401581270d050b6e2fa844713fe17442ec806885a310441ba42c786160e6a133c2eb058d01a603483ec84cb24f41328266858f0f0c6ef42b3858210aa132c17f037a00dc132429189660a4426984d085230a445ff42ab9ad60832142c60905090a4626a8bc2850b176c20d8284851b038420a8d32850b106400d426782fe2132017cbf318022bf45dc8b61181200bc5fd426582fe367a0bbc96d02ee2bdc1ca8bf884b3194c32b8ddd0c020c541f48bf709ae2efa031c58500c509060bf8a9b035108ae39e822b0ec908761e18e12840b077458f4203807606a20a9c15302a2052c0ab8c0a82a7080c0a481531779080e46e8bb083ff011c148890683fb032412a41f1883603020f4c8f50a6a00640de41ad8fb61bf20bdc33910a902fe36f80bf01cb039438741758e7211e439a407d80fa34120b7c45308a21eb20aec3770afa1ec43e087b504ce1eea02ccb5919821f04394805910b5050e0a78159178d04be1db83c519a504b60288088817700d405d4125809a022208ec87f10e221241338860818f0b14125865a817304ec0a284a50aa902d63a4874f00c311443a2401f8c2e13aa006c061054e0494379800d024a018414f801f102a189c3de89b710d9007e092821d00c20a7c05c80c7003e03fc05a401f8172007c0b3812c818f1ef440740b9823a049443a80618c360a8c14f801f0c4e36fc0978143017201840cd8167056501860b380610192258c0cd87408173050c153861b0c4e02e46df819b018e1ba4370823b080a1b9c37888cf0bd225bc37740c78c36066c0a1801f025e0a9c313829f017236fc37186e90de21b8411e82ab089e17a44a9824104ca031c16882d3035a294c25a83de8287087415386eb0c4e36fc10e877f043a0a7c0648e570ead04be10e800d054e0a7c00f878b0c4e36fc40b86ed0c3603fc3de819b05161f8a00fc125001a0a9c14f82a30c4e007c3fc8713106236fc3de8826803f007c10e82a3105d007e1518125003e04bc08e8828825f007c15186271b7e20aa00fc40505460a9c05c829f0c36007c227812f02861ef437241438ffa1fd40cd88cf0f961fec11d85e912dd04be09282a31071) (ReplayFast.packedGroup 6 0x58e27d8551093905762a8877707ed0546378889b0f0904f61c4867680fb13f403e413b80560db2097c0c9084904a62288784824b1dd449e820882430a946f1411d81e603d401a8d4c82171034250810a8237117421541198bc2176c308842c822f09941b54111895a0de4256840f058210ba086c20904060832083c5d5087a1512080c55f0f3103762ad85f70aa617dc08080dc820712fc4c4410181de03962a88323176e131c262808907de01441b740dd81ba1e3a071c11103e1037606e85f701de1e542a883231a3e11ac3c189ff12ae18c406181b9051a013c07840dd8bee03bc16c85f70aa6036e191828e817f188c1bc40bd8c5e0b9a024c049055902ee06188aa817302e405d8391071e2cc205dcca9072a2cd205ccb3719660e4c655402f81aa11c401740ad92c6030c47340a783a60432049c30b09dd023e2b98512811709ac43d40879aa2190c412407f854e01b42c2821080f311ac36a40698b1616a202cc40d19c501362b484730976185c30c88c8805f12bc217400f8b92172c2398d18801301342a18541005607a40bc8d3100b206e400480a707b608d402982cd12f60774151800f006a03bc03c8069010e0f241e783d500fe0aec05c811902a200ba03fc2a305c209cc30b824304f501a615181dd04ae08bc2338439028e02b415f851502c6023c06e82e101c604bc00380bd090201a403f86fd161e08dc57e407f8ca6193c6e486cf189612e426a8bc680f3013407940098a82002437b80590372013429d8543005607a40bc807901d202ec28b807b81de291203cc059001234c402681e9005603cc03c80a90792286203cc0f30a821bdc13782570a7601e403d8c9b16762e3c5f28c4303ca1f3203dc9c90452062a03cc0f30a821bdc13782570a7605e407785dd038611dc11486170c36001c1d38211150601e403d8c7516ee30a45e681690f9901ee36f8161187e04ac5c54079966e168459e4009805607a42a085430a76013402c81b904ae34c40bc832700fe229403c85c5048602ec07984670872145416480ef040e0024047807b027a3564553407b8c4618942c38145071a040436f8b3b0256310a02cc04d053601ec0818543009a0a6c02c854100f2024c0158d3110f6081c29d81bb002200540c48053056e020c054808b17820b2c27180f300ca036a049c437137e022e30a862105cd01ee0dd81e9005605e4026805900fe03bc69f8541053601e443d85431a4a104c42f8aa680f31bdc2954059810a27aa026c059002206ec03c8059002236c407680e704ae09e413e804d1a62150401581e902f20f6c0778207001201ec455843d011e038c2108734809b01340068a82809b09f413c825700f20164008804d1a6203b4073802b03d205e40458623017e024c072408f800203745c88baf16c22dcc1e28225011e23c2072c0ef1156039205fc1dd1505022e13e827904ae36c469880ed01ce00ac0f4808b017e2a0a080cc2f16f62f3c3e78b1681df041c53440e582ea038c5cc40bf8c2e34c405f40e3968a314c3e68bf281bb30246348b5b0f9a2eb2045cd6b0ba2170c31481f50a82051421781790bb20a0c14a870109ca022c54181d31ab20e8443283770f2621f41488ba90ace055c058821704b6370404f8c5e811710bc54181dd03a605845a18bf118a21f345cb407981da016403c83cf10be110c265812480f301e402c80111b62015c0d98269037501e602c80111b6201340078d3101da039c01581e902f2187431085c50c3e051404580dd041e0a4c42f811f1a9e01e446886df137227244e283470ed50376698887b04f22a0c310861d017f00ac049c3db0421022e30f85c50c42022c0be84950b222fa2045c3cf17de022202ccd3101da039c2a1802b03d2014c04180850152029c02c8015082e06ec6d88445071214ac18080c10366187430f820104220ebc266869d022e075c03c802d15222a7c2d38a2480b303b40738053010a22ac05481e9014e022c0418d310a8600ac0bc801b0312061c1038059088a024c30484bf0366187409e8d5900f200b408e8a67153e14244e24093840e15040bc885f074e02fc0d986210c3e297c04940bf8dee015a049c13b00f2234401686df138901e6486892300022474399890880b3061c10381b9031222ac2a1854102f2170c209843d10be138c0498ce300b22a141364059874e138c10382cb01c609fc02c80bf01de01e40728b67128a25dc06e87a70a122c6205fc2070afa250405f86f880f304a43ef83a7040e03bc0b580e5128a089409080790202181c327811a82530ee41e283bf1995048635c89031aed039610383130dbe039403c8b1280b3138c1038059001203be3d08c4d1a39038e10383a709c6057206ec12b02523042049c13b00ca0482015c17f127a00ac0f4884c80ff11b428b402b82fe24f40158531109901ee6028c6516b21f345d5406996aa30043e68c60805705fc01b81bb0a4a00ac22682da805701fc01580e701d232c2015c07f04ca34c40158b4b01da2cca015c09300fe01ec034803704ca014c49e817f037609042968257011614940158b6d18b6265c05883b91b82055c10f8c468057024c03f807b006e0994698817f0376014c03482570116052c06e8b9f17260ee41ca802b040a0dea06ec14b01621f3c6e083b905b9024e03f807b006e0994029817f0376)) (q (ReplayFast.packedGroup 6 0x1fc36089f2820f06340f54013895a004c09e406b864603845db84130f562be4083406380d6018a087c309060e207a085c5750ada0c841b440d183c202fe00c8cfe8177069405f409b81a200cc05d801f0136007c0d440bb8066034417b80bb0e5502ae05587ae81a31df40ca80d0817b03740bb405988ce016408e81d102a2189c05e41038e0a0da207bc40f1a51003e007804c80af182442f805707aa2bd430686110872184c305867b05ae045a06dc565027503661da817a81a7052406940d588a6083205fc03305ee00cc3cc8177017d026e43f85ff033a17ec22a87ef0bca026c42440d18f120c2c46a40bf8efa324c3c440bb840e21c204dc0db110d023e69c82e280cf1cfc6bf8798808706cc0dd403380ce13ec02180d9089a019c01984fb081605d2019c06702f20364019801f017e01de229877280cf023c68f8077003e026a01fc067007d026e04d85fe80ef03642268077011e018400f84ab020602ec25984e3039e13946828617004d02ee2fd85b31b4e33b43c640778bee01da055c03903b5023e055801f0236118404740b58816118415940ab803e17ec2f2872d040e21ca04dc0bb0bf501de10e81f6806700cc0bc806100ee160c13c85df0bea026c218407780c201dc0198279054a177c23585f5041e026c0288431046a050203bc03300ee007c08d409b8baa173c0da407780c200cc02cc279013500ce2fb821f01b2113402c80770156018401983ea8157059405582ac80ef17dc10f8076811f102c03e817480ef036405a807700b211340308eb7011e01f46d940b580ee0164253862f01b2113436e84ea80ef03642fb837700c2084c02cc07700b2034406c844d00c200ce13c80d5024200cc07b40598bee087c03080d9089a01dc14380b50bee0164047c28f021e35640854059850e09e430582431aea023c02c8948816b09e41134077840a17dc03080d90356113410d80b507e609e411e807d031e0aa403b84308437018406c844d0c5e09e410d8627023a13aa090c4af0241084e13c81d18426119c0e880f4835709e40d5422788e2047422d410f881611842fa810e811f0a7415d827100ee1724047421f8b0627f210ec46700f9086e13c80bc8427119c079420f84f203d2068c4af008603443f9420d819226642fc42078192345a0bcc56502f108162c185f713f90806643830283f7057c04441db83b607aa05fc82b0f76214c05f883e83ef15cc21941f5912e0a120f9c1850a0900ee17a803a83e3089c6ae40fd81fa13aa009c013074907ae65a820883d311141ac844a83c70cec10341d1806a33f20e1c6db088d06ee435830510ad06ce183830910a106b62f884b70a9d02ae05583cb07f505d61bc8623086105be683854e827b12b41d6410388c6040a042c897027900ee51784ad0b0216dc6a7803b05a208fc0378085014a0e2c20040bb8bca04a2030c16f035a007c0d9806102ea062c2b280ba836717fc3f384530fb9062e00f8cbf0bf505d60b781ad003e05d40c585fe835b075403041a9915e345a030c19501b205bc0304195803e05de06c8177089a22aa0c5cd1708421d1208dc40b1a2e030c08d41899a6208420bec4611155044611f811082130a7c12481d11a2a0a6408441778186345a0bac9a30fdd05be00f819c82d30d7c2ba40d9803e17fa068c0d901a2225a03ec4fb00f9041e2f88106814f12c405340b7811a02da0b2c62f03c5003e2b4800e82c7025c532415d871a0592097c34f18f5039604b86a2816b02d41d140bf87c6337205ac3e102de11543db401f81ba155c05f874d01ca155c05f80dd0e9a007c2a882f7017e03742fb80b502f9007e68f801e817f0bdc0b180bf0aa203740c581bb02fe05e205fc5510aae057406e80bf025d05760b1815d0aa202ea0aec01f0956058c0ae8c2302d1057611d85e70aa233844b1841f116e16ec0c984ed086504be2f3815d0bf902ee0ca85f1064607ac23d401f825e058c0ba855b017603742a8801f0e96070c4b1401f894e11bc00f88a682eb05d40b4855701ba06ca0bac1ad0aa205d40d680dd0aa21b840bb874482a318bc275412f825e155c06e855102a202fc3ca815182c60624097c151025e058c6e681e8825f054405d816301ba15440978ce1089a0d9a097c5f70e921d0c37080b50e8a0f9426c812f0966100c0d441e98ab60b6205fc0bf0e9905de0bb81fc817702ec0f48551017e155c0b180dd0aa206543f840bf99c208ec22680bf049d07a62ab80bb02c615440ca81e90e5a20443c241e98aa2058c05d81950aae03743f841959c8a065205dc1ad0ab6058c22e80dd0fde02ec4b141c3818633e20d9c6f110221d320d6c55b01ba1bbc3c188110e9506a62358d80834f35641b6406180c21fb20c5c5f11301062620580e08217042c458417d9a7a05de0c9817882eb359c0bc413b827627ba0b5c03b007a051207fc6e50ea603fc3b140bf832602fa071c0cd01c5040e24f8d59020505a62ab8784822f0b8435484e481bb045c06e80e581ca058e2b08772817f10cc24285d5017d05762ab812982521e4206ec0dd022d05462ab81510f21045e2ab879c81bb03740ae816309f617cc2a8832313de045c219416382c6188c4db81690bee0ddc0c98d3c82d303742a8817882c7058c06e415d8aa203740b4815d1b9a0ff42748323153505a61e483cd1535) (ReplayFast.packedGroup 6 0xcac28e8a35104a190c6ca8b00811b0f0c388406d842a358c412401f80ee283c0ee85df0bba17843d186451bf2007c06e87970f0e0c2c0fe877b19761bcc03688e4803f177400f88b70e9d0106020809d011903ee1a8834914d90386533834b153d036e012802313710356071809d813a28f445a409d86620cfc459409b807a1492048c955133e2a444f38a5114f224ac12e809d04420ed46bc40798bba1bca03bc0790136024403b85bd0b8a09d416b89e881a3177c2ee80bd86ca15d203cc09b00ee02f429a85df0bba170c03c8574817b026c048827900ee177c2ee85c3148a038407740b98bbe17042ee8551020a03ba055c5c301c1026e2ee80610f3d024603b86c107b6170c07085dd0bbe1dcc2ba80ef152e31ec46140778bbe17742b685dd0bbe154c01985dd0b2e072c554403380660182035c12b04a9018e089878c809f02440f2822c80930354393403f88a600fa019c0bd006500fe22a886e806700cc09e85e50f3900ce06e85ff006601dc3c4403381ba17fc22683230066105436a4033809200cc035832301ba17fc226813d0bc62edc43b84c7007e02ac00d403f809e00fc031809a80d7064c06e84970f3200cc2c18974809303742ff879308a21e22019c0dd0bfe113409e85e50bee01ac06e84cf009204f42f285b5006620dc43987c7123613d45248cdd12ca163c0a683b9013a19ba019c0dd0092060c0c985f7004e13ec019406b86ee04a43e480db05f2132405c404984f2012406e85ff089a04f42f285e30bee0ddc094832300d6257c06d8bb710ee104c20a87ab04462bd40dc83cb0036013c08540b990fe0be43e040b38b4e28ea051cda50e7d023e0b38a4880e70f2c0fd40598e3e208c0b3885880773a7c108401180b2117434d8057001a102c2f08d1f03de308c4b882630c46033c059803b014602d40908109011e018403981eb002217b42f8810680e70444039870501e9023e30c8623001a02e4039808f1ae502e60068211011e03ea051c623001a0c7409880bf042204e4081403b822a0c8c22e8057007606bc0c5879e8077102c0f7869b1a3e028c611862300ae003408c8115063a11744b882630166033c30c80590bc2018405c85ed001612ec068803b01fa004205cc2810171046608a831f03aa1a6c49c41158d36045422e81d508920f2c49c4115881607bc34d8d1f014611744b882630166308c30c805706d2039c28c8061017302e443340b390c602cc5db4111850217b400580d0820f071444481cb05c903f600d824b134d01663088c2280af041c0a9840b08c2015c02c80fd0c220de207ec28f064a17d420585e1030a02d202cc4f3051e0f542f089b7065218444f2405789e60a3c1ea84611a3e041c02c81530bea102c2f0869b01c20c740f9860d0b9e182430880570a56046457a80fd1b31041e08a84611a3e054c2fa800d08161784455837901ae188c30881eb025a063416040ab83720442008c011015501660a981070cee0164230807c80b3054c083867709fe0162083c4611a5d0046008810682a7054c6df86190335054e0aa85d702a6160c24e81a1051e15cc192838882ab091402cc05912e1054e68f8247048a090c2e985f5001a102c2f08461022a05f41bc80d10c4602aa0a4c0d702f904c627e82fe81b717d419180da822317c41918011026213a40d640f7922a245c314407182921bf2037c17f040500ee03a81e8805f01bc038800d055d004e088802f095a03dc01d858101ae231400941518bd6130209ec0dd0bf503ce13e80f282670d240bd41318a0605ba096c4150385036e06d81788257064c09940878046021c0a840d581aa21ba07fc1991c55038e461808d94fa0ccc536405b811a016c0ff40339b8a00ca005c5690015034e2538dbe819b158c0aa40c78952074a04ac73103321d2a026c02d1389012613c80488027353c0378d530025009e0338799009a125c0134067852e1e62026c0270ab60374033874a804f1cf4119822b034a25ac63a828103ce38ac3b281c50eba246c52481ed04aa090c154812b05260a84379400b801611a4130861713fe1272005c00b04c2185c2348d050939002e18e831f08d218ec130861b0c32183430b85ed009a18b417e85df096610f40ca813d04fa009c2668af502be002c06180e7007a078465e80cd06e20f740ce80550dea031c04a84da818f1d244088780812b059c07f8130801703c401b800b1101009e18f84cb025a098430c843d0996177c2f6860d08d218ec13e8195027a0c7430d8617009a18b417e83710902177c19580270bae067c0d181f503ba02bc07180f119e2031c32d81c90fee054c1c682890916034c5848af3155e025433440d384022b1455c80d31569067e01e80f0833b344c6a783fc8017057c005801a832b098430b8484831f0cb41da8a4d0cea1afc345417b804a0e5a0bbce830df9059649989310c5101fe286819300fd05562f584ba8267059c16a81f10265030647380c31cad002e2ea85d70181000e1e185290706276c005800315260c52079c46d01e5054610a8a1482930e540a0c32d0ca61acc6ee82eb037e0c3c28e81f8805305cc0148b50827b10fc21e8184827736bc6ca83c1135a2932090c58309fe067c2184059851e0c74160404988ce012402c411d8aa2055202cc1d500b1046e0648786822f1ee406486fa80ff))) (q (q (ReplayFast.packedGroup 6 0x169400f403180ee31ac54c808d14c5007e00c851d000601dc310861d1452288445485350a62026450d8a2d0672007c0188209141e022c5098943044a055c1338a16806301dc0018019145214d450d8a21003e011c4d7401f80ee177c2ee852500de069450b801d11c20774038401980ee0064454800314420d3c3b985510b4228b42a0836a8033154400180190b46169c54c854114ea0cfc00dc36b0ee5006600185a71175000e00f8003003615441b683230031007e04e80028037000c2ef85dd08d603ba00cca1d0007000c03b80190656006c1a9835f003e29b44618a2914fa20943218d9516021a2c28e8030803716f42e1801b079201e200dc0190006177c2ee801b153e27141aa80df0ad9006e02080190006006c01c801f00be0cac03386431b2a3544027832b00ee01cc50d89d1142e0bac06d407386562d8c0718b0113b1017e001801900e6010400d8039003e0cac02f81871b62019c3218d95146a2c04519405f80be190c1958067872e01dc412898a80bf01dc310861d04123654023804f865626f458089b8808f177c03340398036010400c832b00e6000c03b83551452272400f8097008e190c3228daf1aa237e45b189ed009e28240ec8039155215e4545404f939201dc51486210c3a061c02780a5134a084447d88ef0102049c4be404f998a256c105897c807301dc1aa8a29034e0e7c1c6805f11f5006e00c832b000602fc00f804106aa272403b8a29012e011c32586a70c8a37e4585851d00e6187c2e085c50c42185430e831d005a059405d80a50072013c06a8a8b13da0bb410a808702e6163412b80af1a7e006c16682bd032208b40ee81d68177272403b8a290bbe18842ee861d042223ec4b580bb071a017a027c0771452025c06a89ed042a021c12b8d3f059a08b402781dd117223ea06ac1c104d603d205fc01906da147449d407987961102020c5dd0bbe230c2b68a370033177c2ee80190aea230c05f8a9e80331dcc00180770bbe17742f080790aea28a44e4809700460104536815d003208c428e83c900ee28a432186451aa237e45b1805f13da23ec2a080a5181a2aa40448a8b0432051c4064019879201dc5148439065222f455280191516050c0de83bd02c627b203cc5df0bba15d4461407381aa01cc461835f0d9501ce06a80790a3a01dc2e085bd01c20394195835306be152c53e8a6d14520bac04b8ec50c86192c6ca86a7062a0f0455280731349039607086cb00ee28a452b82170bbe269403382cf03ba0392071c07714362d8c4ee40e181aa000c2ef85dd02d2272206ac0d5146e01e206fc32b0a3a01dc54f88bf144a29e4011809714ce011c17586431b2a354418a83c3154214c44f380db82e6275a06ac0d50bbe177406d8575153d036e3b98a070ee60d2419e8a5c81ab01e406a85df0bba236206ac8c3153e0c8c05fc0fb0ee5026e016816480f3026c05f893b14ae2a9406a83f100ee28a446180031392085c4d28079117a2a2c4ad83bd0ca101e64d288c300062724011807881ab000c30a893b118627240118a5700ee28a431080d505c6269416780790bc220ac2ef835314da1dcc182810f1041035604d8615017e187c27240bf800601dc2ef86210bba187405f8211014a03543b983ff0ad60f2407140d58136165c00185df0bba0cac2b68077118628a44e48a57154a2aa404b8023042e056c1e28d48817f000c2ef85dd0ada177c03389c8813701dc49d8a291186000c04b8a5714da007c2ef86210c2a17744d282e300f2026c32586a704be0774013409b808e04cc21c80e080e701dc5148a57059e085c2e286210e1a097c0278a0903ba23ec67580a500e60a5203cc14d00ee28a410b809714fa01046a4803187860eec55485991515007e06d88b30062227a001c09b003e000c03b861f0bbe18842ee85e10c3a05fc29281a5021a21ec06e8787019205ac03c409b803e030c0018551013617042de80bf0a960d4c078401f8006177c2ee85530006026c00f83230aa201dc2e085bd0bba0db42a5810301d63a1c06e82791222241448c82cf0ec902fe50e8002816f148c445400381360cac03b861f0c42185430e800306aa2c2c4618a29004a02fc0b288250c8619143258df90d4e01dc51485df114227b410a8097016e0b34366822c816f36bc03b8a2912b6177c45089ed134a18dc12b80971486295c0a585e101be082c057897d155604d4161812311f602dc50440bf8136000c1aa8353151d000e04d832b003e187c31086150c3a02fc06a836d01d60594001895a804304340d2400380ee28a404b80210c8636bc00182571895000e53e8103000629dc4f6400380ee28a404b80210c8604ec55280030d0e2aa2081c5c10b7a34dc2a540d58bba177c2b6809b06be28da05fc09b0656177c2ee88b51166230c175835f0ada22fc28e88950bbe2da40d280770c42178430e802d062e224435d87e91556342c01d820b026a226204dc7730d96035400f86cb0ee601dc2ef83c9013a230c51480fb012e03840d280bf03ba0ca428e8439154a256c0ac809b0a8227b408183bd11d62a2a081c2150c2a24846a58257059a065a04dc15900ee28a404b861f0b8216f431086150c3a2aa42a38219078a026c38481651a163aaa04ec5df0bba03ba00fca33032601dc2ef85dd034a283c4568025003e29142ba856d06aa) (ReplayFast.packedGroup 6 0x1dc00180ed00522a845128955153a267c0588219078a294a002c0010012001400185df0bba00641b0835700462a7a00cc01d0013000c00280a906c60ac400180770c3e177c310861d1a62014c1088035003203b401489c511ee00244cf40198c3a01dc31082110c3e177c30a89b301ee23944c78009828a0e1a002c0030bbe177400d8019017a000400185c10b7a009452c8005064a00242a34005800201dc2ef85dd000a00ae5548a290b4a2a5a012c0010006177c2ee835b14fa008e6c7855280370c4452c40018002170c2de89690006006c30e86210046177c0d280370f4a039c03b803b014200ac00085bd0b8a1a8413b80308047006c00180ed004a00b401c8023004a030c000800300ee177c31085dd0c3a271454f836306ba2a4453c8a6712d60844050899f12aa052c058818f153a1a840488531024900e6011801b00ee177c31085dd0c3a154401f8041138a00f44b5820910f6022c13c80390ec901060168024807f0094000800306ae00b403b803f1449009600d8025005100fe2d38a90807b279c54f85c10b7a177453c854b016d00a600180ed0079009600080030b7a170c22683a90046006c001861f0bbe188430a85dd0c3a039c48481650f2e142448e4001800601dc310861d004a0624000402588ae000a000c0031a62000c00d80e701da008c30f8621028a0094000804d0046177c2ee896a800301dc484891103ca0002012c7730bbe17742f087c30f72045c184891c8047008c01280c3005200c400d82790006014407683d90bc21a84044815f131a06dc016803980ee294451282cf133d00c60018051003603b403b86210c2a177401f40298bbe1dcc0808025005a006c00180770bbe17740768a25153e15c469884570a3a14c447b89c50052279a012c01b0006187c2ef86210c2a177430e80250ee6039c2b0857502c9009600d8031004a008c00180770c4218542ee80510072037401fc6a105c604da01cc025003600c4001861f0b7a188430a861d0b860ea40b240258072006a011c01b0046009402080030bc21dcc01c803f007b039c4954025804a000c30f862101860514698801b000603b419580250186048c01185e100ee177c023803d008628944cf8a9d1522027c0a783b7134221bc0b686890c020fa4185887e808f000c2de85c31abd0096020802480871784210899b10dd01062de85c312d100f6533802d123900c60738002804b008c2f0801b0ee600fc01280390062299a01cc0ed000500c62f0803f0bbe2a444d0834310de0c240244025804a000a011c01b0006187c30a80ed09c9006e00d8021804229142ef85dd0156154a010c00306ca0d74065401b8042000c30f85df0bc218743b98023148a009451d8031146a14bc00d8a33117a28fc21c83a51482010c26a898e806328ec3b9832d1465009605480c480471dcc0118a35066228ca011c0210ee6000c30f86210c2a18741eb8a33068e0d0c51f8a3b01d202a407b898f128e0fe4527838d0cda37e402e8d3111c900860108a3b00461dcc0128343146500964c180238042000c30f8615004629141b284ea804701dc50780b30043000c00f8361150e0fba00fc5df0bba15d400ec5dd0bbe01ea00dc00306ba28cc1a08772803316f42e184448007006400180770bbe177400d851d003a007c45489f513a231ac5058d510c86012c195884b0aea28a200fc5dd003a006c28e8019000601dc2ef86210c3a007c0d2810d02e2008c635802113c62d446a8864300960cac4258575152d008603b8c6b004a1dcc30e80770c42177c0d2810d02e2147402586431aa22d4401040258bbe17741958575025d008e00e861d00ee18842ef801f034a04340b8801b0a3a006400188bb1146169c2d2802516a1008628e89d91606190c6ca81bf0646277200ec0211d2a000c0c087a5007a00742ef81a503ba006c00c85dd004600c445d888d1166169c2d286fd072a230c46381410a5e22d2018c61d0c3e0ebc28e85df0bba178401889e311e6298c4938161065601b402d825700c2046a018c51d0b4e16940188a6d13b229bc06c852f14b900c628e8b030c8619146ca8df9037e1bf447d88fd0a5e23b2011c077144222a44708a1702ee2c0a010c01b003201dc00f8021017228a2010c077003e26bc00c89d102e622a4011800318d628842ee801b0a3a177c2ba832b1d8a190c6a881b1176614bc4898a1a803f006400d851d0006007c01088bb1146169c2d28b63004b230c46386970a5e1afc45a81bf1165008600d85dd0032007c28e800300ee177c635802113c6169c2d289ed13e215d4297832b13ba3b143218d95037e2762010c01b0bba007c011851d0006177c5b18d510c862094195884b0aea2a5c5818a6c803f147400c8003113e26a44e180d90b4e16944de89c90a5e272a00dc0030bba177c2a9856d152e01dc51485a50b2e2aa200cc0770bbe18842ee861d003215b42a987750036007c4e4820912d61cec6ad8738803f01dc2ef86210c3a05fc010401b8bbe07740d28077145227240ef8a088033006c00f8019000614d42a08a970b4a2aa200dc01f0032000c00d88c30a62231c2d288ba8037007c00c8003003629d453e85310b4a2a0200dc019000600942988c710035009600f851d0006177c2e085bd0bba15142ba832b006200e45378025037e1afc32688248073)) (q (ReplayFast.packedGroup 5 0x1d9c467879911be04ac14b40138192000c3c9804900261df44a980188027012401281cc801f000c3c984b1007e1df4025802b09621df4004861902a2233c3ce80930f310026236802a800b012c3be4003800a1e64001877d002e13dc01580050f32000c3be8017001e1f42002c02b001600ac3158013019a1e74001877d00120014034401388ca00aa001c02b00060ae43a8823b00261e244b2801b0de9000e3cc802b05721d4411d862b116e0a5c001875f01821bd44b28000803700ac00882b90c5600743af80c10146006a00ec02313761e6200dc0110ea21d9c4d8875e802f1bd400080158616346a000c0010f1100464a5802a801f12cc4858040800300ac22f88ab01a6102c22f8011038e117c20585ed088a000403a8dbe8003102c2f6845f088a06bc007801700220c941608327019e035c27c801501fa0b142958021003e0004023803d1b7d00060418e75005e0002008c011001e17b422f856f0976186436840118022005e00780c3002a006a007cdbf001e117c2f68611081605f4061807d02ea00740c9823904a500560a4817d08c2005c00a807d0816030c0ba819304a9005e00a89711846184414780cf063a021200ac9b70c32066c02b8027002e005420589b70c22015c25785f5003e00cc01e88e9008600a40164017936e12bc01e8627006200d412184f3002e164447f4017802e02d201ac4af1a4e13ca016c4af00ae12b40164031936e12b402b84af006600d4016c031005900d602b8029807200a2018c031033200d2014c9b7095a015c2578033094e189c0148037006b095428780c3007500a6715802904860a546ba8d15055207140228034807725c401d404b804a2984024c44f0ee5011e24084cc8087120408f4041897e1e3201fc4a50f1900f6250878c802711c4009403b860e1dca01ac03b05a600d2019c033111100ee0198058807300cc4b5403780661eca01ac033104500c6019871e805b00cc37d402b80661e7a014c0330eb9001e12880c3000d00961828772800300040f140238002029a010c00112cd007e000818c803b00042ed401b84aa258c04a401989461e32004c5590ee500161f187728007031c000c019000a113400185bd0b860ea4001801b01ce000400c85df0b821774004857f0aa5006e01080198bbe177436580ef003e000c0738009800a187c31086150c3a026a002c5df0bba0014004801901de2a7a00cc6cb001300040028aa100ee2894001800906c616945484009800a00045508077144a168c54f4005800a000400185df0bba002400c8d8f0036154c00080770055006e05484df0da500660688002801310e4002c0050002) (ReplayFast.packedGroup 3 0x4008876700061e4c00280c9000e00340048799002a1df42c2806a801300ac00280c900061e4c005804908fd001e00880050ece000c3c9808f0e7d0016008802b0dea1d9c002861b001a0a8439f891b0336122a002c02b0dea000c002800b0f32001c39f806501fe1d7a003c02b00061e4c37a800500161e6427880090efa0f941858a5519260b1c684824d0aa20154003863c8013004401580ad00fe04743a84005805600443b380030f26002437a804908fe030c09f80f301f21d44145875f00c6019447380048013002400786f48013004401580090c32004c0a8879d0192189c31180030f26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28581 : (runProg 6 (evenMask 217) (s28581,get4 s28581 0) p28581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h75 h76 h80 h84 h87 h90 h98 h107 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28581 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5522,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z6472,Z1114,Z1114⟩,⟨(R Z2082 u120 120),(R Z7285 u75 75),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3118⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5846 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6650,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z7536,Z2295,Z2295⟩,Z3469⟩,⟨⟨Z615,(R Z6104 u75 75),Z615,Z615⟩,⟨Z1717,Z6923,Z1717,Z1717⟩,(R u121 Z2547 121),Z4955⟩,⟨⟨(R u65 Z843 65),Z6292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1902,Z7117,Z1902,Z1902⟩,(R u126 Z2815 126),(R (R Z5150 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z6514,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z7366,Z2151,Z2151⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z361 71),Z5976,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1536 126),Z6698,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),(R Z7708 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R Z651 u69 69),Z6144,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1797,Z6978,Z1797,Z1797⟩,Z2620,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z909,(R Z6338 u80 80),Z909,Z909⟩,⟨Z1965,Z7158,Z1965,Z1965⟩,(R u56 Z2884 56),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5686 u63 63) u127 127),Z141,Z141⟩,⟨(R u57 Z1248 57),(R Z6558 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2236 107),(R (R Z7449 u28 28) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3328⟩,⟨⟨(R Z436 u75 75),Z6020,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1591,Z6835,Z1591,Z1591⟩,⟨Z2429,Z7791,Z2429,Z2429⟩,Z3670⟩,⟨⟨(R Z702 u80 80),(R Z6188 u75 75),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1829,(R Z7012 u98 98),Z1829,Z1829⟩,Z2658,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z6380,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1995 7),(R (R Z7197 u75 75) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2951 121),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z5742 u63 63) u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1360,(R Z6608 u98 98),Z1360,Z1360⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z7481 u80 80),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3388⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z6058,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨(R Z1655 u80 80),Z6895,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2501,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z6234 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1862,(R Z7051 u75 75),Z1862,Z1862⟩,(R u56 Z2683 56),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z1079,Z6428,Z1079,Z1079⟩,⟨Z2041,(R (R Z7252 u28 28) u75 75),Z2041,Z2041⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5544,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1124,Z6486,Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z7290 u75 75),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5862 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6664,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7635 u98 98),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3475⟩,⟨⟨(R Z623 u5 5),Z6114,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1726,(R Z6937 u80 80),Z1726,Z1726⟩,Z2576,Z4967⟩,⟨⟨(R u65 Z851 65),(R Z6304 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1921 u69 69) u117 117),Z7127,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z2825,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5615,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1191 56),Z6526,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z7401 u28 28) u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u71 Z367 71),Z5986,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z6710,Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R (R Z7742 u28 28) u98 98),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨Z657,Z6152,Z657,Z657⟩,⟨(R Z1814 u67 67),(R Z6984 u98 98),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2632,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6350,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u98 98),Z7167,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5697 u63 63) u127 127),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u121 Z1279 121),(R Z6572 u98 98),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2240 u75 75) 107),(R Z7456 u80 80),(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,Z3355⟩,⟨⟨(R u26 Z459 26),Z6028,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6870,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u107 Z2438 107),Z7823,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3696⟩,⟨⟨(R u7 Z707 7),(R (R Z6196 u28 28) u75 75),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1833,Z7017,Z1833,Z1833⟩,Z2662,(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u53 Z1030 53),Z6394,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u71 Z2010 71),(R Z7203 u75 75),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,(R (R Z5767 u63 63) u127 127),Z291,Z291⟩,⟨Z1369,(R Z6616 u98 98),Z1369,Z1369⟩,⟨(R u107 Z2276 107),(R Z7486 u80 80),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3415⟩,⟨⟨(R u76 Z587 76),Z6068,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1659,Z6899,Z1659,Z1659⟩,(R Z2505 u80 80),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z778,Z6248,Z778,Z778⟩,⟨(R Z1866 u98 98),(R Z7073 u80 80),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2706,(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6436,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2052,(R Z7262 u75 75),Z2052,Z2052⟩,(R u57 Z3033 57),Z5483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5565 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R Z6496 u28 28),Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z7306 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z337 7),Z5958,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,Z6674,Z1487,Z1487⟩,⟨Z2334,Z7641,Z2334,Z2334⟩,Z3501⟩,⟨⟨Z632,Z6126,Z632,Z632⟩,⟨Z1765,(R Z6945 u80 80),Z1765,Z1765⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4983⟩,⟨⟨Z859,(R (R Z6312 u28 28) u80 80),Z859,Z859⟩,⟨Z1928,Z7143,Z1928,Z1928⟩,(R u56 Z2831 56),(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5636,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6536 u28 28),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2187 u98 98),(R Z7423 u80 80),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),Z5996,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,Z6727,Z1564,Z1564⟩,⟨(R u126 Z2394 126),(R Z7750 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6162,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1821,(R (R Z6993 u28 28) u98 98),Z1821,Z1821⟩,Z2646,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6360,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1977,(R (R Z7173 u75 75) u80 80),Z1977,Z1977⟩,(R u57 Z2939 57),(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5710,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z6586,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R (R Z7465 u80 80) u98 98),Z2254,Z2254⟩,Z3373⟩,⟨⟨Z473,Z6038,Z473,Z473⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6887,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,Z7845,Z2459,Z2459⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R Z6212 u75 75),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1838,Z7026,Z1838,Z1838⟩,Z2666,(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1054,Z6406,Z1054,Z1054⟩,⟨(R u71 Z2018 71),(R Z7227 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2959 121),Z5424⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5778 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1389,(R Z6628 u98 98),Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z7508,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3427⟩,⟨⟨(R (R u76 (R Z594 u75 75) 76) u80 80),Z6080,(R (R u76 (R Z594 u75 75) 76) u80 80),(R (R u76 (R Z594 u75 75) 76) u80 80)⟩,⟨(R u1 Z1674 1),(R Z6906 u75 75),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 (R u53 Z2512 53) 57),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z811,(R Z6264 u98 98),Z811,Z811⟩,⟨(R Z1870 u98 98),(R Z7078 u80 80),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R Z2716 u84 84),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨Z1104,Z6446,Z1104,Z1104⟩,⟨Z2067,(R (R Z7269 u75 75) u98 98),Z2067,Z2067⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5576 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z6504 u98 98),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z7332,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z341 7),Z5966,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1498,Z6686,Z1498,Z1498⟩,⟨Z2345,Z7684,Z2345,Z2345⟩,Z3517⟩,⟨⟨(R Z646 u69 69),Z6134,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6958,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,(R Z2611 u98 98),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u26 Z882 26),(R Z6328 u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7150 u98 98),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5652 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z6548 u28 28),Z1235,Z1235⟩,⟨(R u107 Z2220 107),(R (R Z7436 u80 80) u98 98),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),Z6008,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1579 u63 63),(R Z6784 u80 80),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2423 u43 43),(R Z7765 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3645⟩,⟨⟨Z696,(R (R Z6176 u75 75) u80 80),Z696,Z696⟩,⟨Z1825,(R Z6997 u28 28),Z1825,Z1825⟩,Z2652,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨Z958,(R Z6370 u98 98),Z958,Z958⟩,⟨(R u7 Z1987 7),(R Z7186 u75 75),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2947 57),Z5275⟩⟩,⟨⟨⟨Z267,Z5736,Z267,Z267⟩,⟨Z1352,Z6596,Z1352,Z1352⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z7470 u80 80),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,Z3382⟩,⟨⟨Z484,Z6046,Z484,Z484⟩,⟨Z1643,(R Z6891 u28 28),Z1643,Z1643⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3854⟩,⟨⟨(R u7 Z723 7),(R Z6224 u75 75),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1852,Z7032,Z1852,Z1852⟩,(R u56 Z2672 56),(R (R Z5108 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6418 u98 98),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u71 Z2023 71),(R Z7243 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121),Z5433⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5827 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u76 Z1426 76),Z6638,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2285,Z7517,Z2285,Z2285⟩,Z3443⟩,⟨⟨Z599,Z6092,Z599,Z599⟩,⟨(R u65 Z1701 65),(R Z6912 u75 75),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 (R u53 Z2525 53) 57),Z4930⟩,⟨⟨(R u1 Z825 1),Z6280,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1885 53),Z7091,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2735 53),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6456 u28 28),Z1108,Z1108⟩,⟨Z2078,(R Z7278 u75 75),Z2078,Z2078⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5525,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,Z6476,Z1116,Z1116⟩,⟨Z2083,(R Z7286 u75 75),Z2083,Z2083⟩,Z3119⟩,⟨⟨(R u71 Z320 71),(R (R Z5852 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1447,Z6652,Z1447,Z1447⟩,⟨Z2310,Z7555,Z2310,Z2310⟩,Z3470⟩,⟨⟨Z618,Z6108,Z618,Z618⟩,⟨Z1718,(R Z6924 u98 98),Z1718,Z1718⟩,(R u121 Z2548 121),Z4958⟩,⟨⟨(R u65 Z845 65),(R Z6294 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1918 u117 117),Z7119,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u126 Z2816 126),(R (R Z5151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z6516,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7367,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z363 71),Z5978,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),Z6700,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),Z7717,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3547⟩,⟨⟨Z652,Z6146,Z652,Z652⟩,⟨(R u107 Z1799 107),Z6980,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2623,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6340 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1966,Z7159,Z1966,Z1966⟩,(R u56 Z2885 56),Z5222⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5692 u63 63) u127 127),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u121 Z1274 121),(R Z6560 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 (R Z2237 u75 75) 107),(R (R Z7451 u28 28) u80 80),(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,Z3351⟩,⟨⟨Z440,Z6022,Z440,Z440⟩,⟨(R Z1600 u87 87),(R Z6844 u28 28),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2431,(R Z7802 u98 98),Z2431,Z2431⟩,Z3689⟩,⟨⟨Z703,(R Z6190 u75 75),Z703,Z703⟩,⟨Z1830,(R Z7013 u98 98),Z1830,Z1830⟩,Z2659,(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z6382,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1996 7),(R (R Z7198 u75 75) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2952 121),Z5301⟩⟩,⟨⟨⟨Z287,Z5745,Z287,Z287⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6610 u98 98),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2273 107),(R Z7482 u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3390⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z6060,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨(R Z1656 u80 80),Z6896,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2502 u80 80),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z6236 u80 80),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1863,Z7059,Z1863,Z1863⟩,Z2694,(R (R Z5119 u20 20) u84 84)⟩,⟨⟨Z1082,Z6430,Z1082,Z1082⟩,⟨(R u56 Z2042 56),(R (R Z7253 u28 28) u75 75),(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3018,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5550 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1125,Z6488,Z1125,Z1125⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7298 u80 80),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z334,(R (R Z5868 u63 63) u127 127),Z334,Z334⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6666,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7636,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨(R Z625 u5 5),Z6120,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1729,(R (R Z6938 u80 80) u98 98),Z1729,Z1729⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4968⟩,⟨⟨(R u65 Z853 65),(R Z6306 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7129 u28 28) u98 98),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u56 (R u53 Z2826 53) 56),(R (R Z5165 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5616 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1197 56),Z6528,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2183 u98 98),(R Z7402 u80 80),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z370 71),Z5988,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1554,Z6712,Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R (R Z7743 u28 28) u98 98),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3610⟩,⟨⟨Z663,Z6154,Z663,Z663⟩,⟨Z1818,Z6988,Z1818,Z1818⟩,Z2642,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6352,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1974,Z7168,Z1974,Z1974⟩,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z5248⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5700,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u121 Z1280 121),Z6576,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z7457 u80 80),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3357⟩,⟨⟨(R Z462 u12 12),Z6030,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z6884 u75 75),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R u107 Z2440 107),Z7834,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3725⟩,⟨⟨(R u7 Z710 7),(R Z6200 u75 75),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1834,Z7018,Z1834,Z1834⟩,Z2663,(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u53 Z1032 53),Z6398,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u71 Z2012 71),(R Z7204 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121),Z5418⟩⟩,⟨⟨⟨Z292,Z5768,Z292,Z292⟩,⟨Z1372,(R Z6620 u98 98),Z1372,Z1372⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z7502 u28 28),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3422⟩,⟨⟨(R u76 Z588 76),(R Z6072 u98 98),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2506 u80 80),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R Z779 u12 12),Z6252,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1867 u98 98),(R (R Z7074 u80 80) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2713 u120 120),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6440,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2057,(R Z7264 u75 75),Z2057,Z2057⟩,(R u121 Z3046 121),(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),Z6498,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7308,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z338 7),Z5960,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1495,Z6678,Z1495,Z1495⟩,⟨Z2336,(R Z7650 u28 28),Z2336,Z2336⟩,Z3503⟩,⟨⟨Z635,Z6128,Z635,Z635⟩,⟨(R (R Z1787 u3 3) u43 43),Z6950,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R Z2607 u98 98),Z4984⟩,⟨⟨Z864,(R Z6316 u80 80),Z864,Z864⟩,⟨Z1931,(R Z7145 u98 98),Z1931,Z1931⟩,(R u53 Z2837 53),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5637 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z6538 u28 28) u98 98),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2188 u98 98),(R Z7430 u80 80),(R Z2188 u98 98),(R Z2188 u98 98)⟩,Z3318⟩,⟨⟨(R u1 Z392 1),(R Z5998 u98 98),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1574,(R Z6760 u75 75),Z1574,Z1574⟩,⟨Z2401,(R Z7754 u28 28),Z2401,Z2401⟩,Z3635⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6164,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1822,(R Z6994 u28 28),Z1822,Z1822⟩,Z2647,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6362 u28 28),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u7 Z1981 7),(R Z7179 u75 75),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57),Z5266⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5716 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z6588,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2256,(R (R Z7466 u80 80) u98 98),Z2256,Z2256⟩,Z3375⟩,⟨⟨(R u76 Z477 76),Z6040,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6888,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2461,Z7848,Z2461,Z2461⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z6216 u75 75),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1849,Z7027,Z1849,Z1849⟩,(R u56 Z2667 56),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z6408,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u71 Z2019 71),(R Z7237 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2960 121),Z5425⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5782 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1390 u75 75),Z6632,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2282,Z7510,Z2282,Z2282⟩,Z3428⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u80 80),Z6082,(R (R u76 (R Z595 u75 75) 76) u80 80),(R (R u76 (R Z595 u75 75) 76) u80 80)⟩,⟨(R u1 Z1675 1),(R Z6908 u75 75),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2515 57),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6268,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z7080 u80 80),Z1871,Z1871⟩,(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1105,Z6448,Z1105,Z1105⟩,⟨Z2071,(R (R Z7270 u75 75) u98 98),Z2071,Z2071⟩,(R u121 Z3059 121),(R (R Z5508 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5580 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1141 7),Z6506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z7349,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z342 7),Z5968,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1499,Z6688,Z1499,Z1499⟩,⟨Z2346,(R Z7695 u28 28),Z2346,Z2346⟩,Z3519⟩,⟨⟨(R Z647 u69 69),Z6136,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6967,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2612 u98 98),Z5002⟩,⟨⟨(R u26 Z884 26),(R Z6330 u80 80),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7151 u98 98),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6550 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2223 107),(R Z7440 u80 80),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3322⟩,⟨⟨(R u65 Z422 65),Z6010,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1580,(R Z6789 u80 80),Z1580,Z1580⟩,⟨(R Z2425 u63 63),(R Z7768 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3647⟩,⟨⟨(R Z699 u80 80),(R Z6178 u75 75),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1826,(R Z6999 u28 28),Z1826,Z1826⟩,Z2655,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6372 u98 98),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1990 7),(R (R Z7191 u75 75) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5737 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1353,Z6600,Z1353,Z1353⟩,⟨(R u107 Z2269 107),(R Z7473 u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3384⟩,⟨⟨(R Z491 u90 90),Z6048,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1650,Z6892,Z1650,Z1650⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3866⟩,⟨⟨(R u7 Z725 7),(R Z6226 u75 75),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1853,Z7034,Z1853,Z1853⟩,(R u56 Z2677 56),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z6420 u98 98),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2024,(R Z7244 u75 75),Z2024,Z2024⟩,(R u121 Z2964 121),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5831 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1427,Z6644,Z1427,Z1427⟩,⟨(R u76 Z2286 76),Z7518,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3445⟩,⟨⟨Z603,Z6094,Z603,Z603⟩,⟨(R u65 Z1703 65),(R Z6913 u75 75),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2535 121),Z4935⟩,⟨⟨(R u1 Z827 1),Z6284,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u53 Z1888 53),Z7093,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1109,Z6460,Z1109,Z1109⟩,⟨(R Z2079 u120 120),(R Z7281 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5531 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,Z6480,Z1119,Z1119⟩,⟨(R u57 Z2089 57),(R Z7288 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3120⟩,⟨⟨(R u71 Z322 71),Z5855,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1459,Z6656,Z1459,Z1459⟩,⟨Z2313,Z7559,Z2313,Z2313⟩,Z3471⟩,⟨⟨(R Z620 u5 5),(R Z6110 u80 80),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1723,Z6928,Z1723,Z1723⟩,(R Z2556 u117 117),Z4961⟩,⟨⟨(R u65 Z847 65),(R Z6296 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1919 u69 69),(R Z7120 u98 98),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2818 126),(R (R Z5152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5607 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),Z6518,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7384,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z364 71),Z5980,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),Z6702,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2384 126),Z7723,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3548⟩,⟨⟨Z653,Z6148,Z653,Z653⟩,⟨(R u107 Z1805 107),Z6981,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2626,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6342 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u98 98),Z7163,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u56 Z2888 56),Z5227⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5693,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u121 Z1276 121),(R Z6562 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2238 u75 75) 107),(R (R Z7453 u80 80) u98 98),(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,Z3352⟩,⟨⟨(R u26 Z446 26),Z6024,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z6848 u98 98),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u107 Z2432 107),(R Z7808 u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3691⟩,⟨⟨(R Z704 u80 80),(R Z6192 u75 75),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1831,(R Z7014 u98 98),Z1831,Z1831⟩,Z2660,(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z1023,Z6386,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z7199 u75 75) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2953 121),(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨Z288,(R (R Z5746 u63 63) u127 127),Z288,Z288⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6612 u98 98),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2274 107),(R Z7484 u80 80),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3412⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z6062 u28 28),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R Z1657 u80 80),Z6897,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R Z2503 u80 80),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨Z768,Z6240,Z768,Z768⟩,⟨Z1864,Z7064,Z1864,Z1864⟩,Z2695,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1088,Z6432,Z1088,Z1088⟩,⟨(R u56 Z2044 56),(R (R Z7255 u28 28) u75 75),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u57 Z3020 57),Z5471⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5559,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1126,Z6492,Z1126,Z1126⟩,⟨(R u121 Z2115 121),(R (R Z7299 u80 80) u98 98),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z335 7),Z5954,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6668,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2325,Z7638,Z2325,Z2325⟩,Z3498⟩,⟨⟨Z628,Z6122,Z628,Z628⟩,⟨Z1730,(R Z6942 u80 80),Z1730,Z1730⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4971⟩,⟨⟨(R u65 Z854 65),(R Z6308 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z7132 u28 28),Z1924,Z1924⟩,(R u56 (R u53 Z2828 53) 56),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5625,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1203 u20 20),Z6530,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2185,(R Z7407 u80 80),Z2185,Z2185⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z386 u80 80),(R Z5990 u28 28),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1555,Z6713,Z1555,Z1555⟩,⟨(R u126 Z2391 126),(R (R Z7744 u28 28) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3611⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6156,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1819,Z6990,Z1819,Z1819⟩,Z2643,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z935,Z6356,Z935,Z935⟩,⟨(R Z1975 u98 98),Z7170,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),Z5251⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5701 u63 63) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u26 Z1296 26),Z6580,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2242,(R Z7458 u80 80),Z2242,Z2242⟩,Z3359⟩,⟨⟨(R u76 Z467 76),Z6032,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1606,Z6885,Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z7836,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3732⟩,⟨⟨(R u7 Z713 7),(R (R Z6204 u75 75) u98 98),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1836,Z7021,Z1836,Z1836⟩,Z2664,(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u53 Z1038 53),Z6400,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u71 Z2013 71),(R (R Z7205 u28 28) u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2957 121),Z5420⟩⟩,⟨⟨⟨Z293,Z5772,Z293,Z293⟩,⟨Z1376,(R Z6622 u98 98),Z1376,Z1376⟩,⟨(R u107 (R u76 Z2278 76) 107),(R Z7504 u98 98),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,Z3424⟩,⟨⟨(R u76 Z592 76),Z6074,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u1 Z1666 1),(R Z6903 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2507,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R Z780 u12 12),(R Z6256 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1868 u98 98),(R Z7075 u80 80),(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R (R Z2714 u84 84) u120 120),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6442,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2058,(R (R Z7266 u75 75) u98 98),Z2058,Z2058⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6500,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7309,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z339 7),(R Z5962 u75 75),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1496,Z6680,Z1496,Z1496⟩,⟨Z2342,Z7672,Z2342,Z2342⟩,Z3505⟩,⟨⟨Z641,(R Z6130 u28 28),Z641,Z641⟩,⟨(R Z1788 u3 3),Z6955,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2608,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u26 Z869 26),(R (R Z6320 u80 80) u98 98),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1937,(R Z7148 u98 98),Z1937,Z1937⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5642 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z6542 u28 28),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2216 107),(R Z7433 u80 80),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3319⟩,⟨⟨(R u1 Z398 1),Z6002,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1577 u63 63),Z6770,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2403,(R Z7757 u28 28),Z2403,Z2403⟩,Z3642⟩,⟨⟨Z683,Z6168,Z683,Z683⟩,⟨Z1823,(R Z6995 u28 28),Z1823,Z1823⟩,Z2649,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6364 u28 28),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u7 Z1984 7),(R Z7184 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5731 u63 63) u127 127),Z247,Z247⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z6592,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R (R Z7467 u80 80) u98 98),Z2259,Z2259⟩,Z3376⟩,⟨⟨(R u76 Z479 76),(R Z6042 u80 80),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6889,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2463,Z7849,Z2463,Z2463⟩,Z3757⟩,⟨⟨(R u7 Z720 7),(R Z6218 u75 75),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1850,Z7029,Z1850,Z1850⟩,Z2668,(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z6412 u28 28),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R Z7239 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121),Z5426⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5788 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1391 u75 75),Z6634,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u76 Z2283 76),(R Z7512 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3430⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u80 80),Z6084,(R (R u76 (R Z597 u75 75) 76) u80 80),(R (R u76 (R Z597 u75 75) 76) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z6909 u75 75) u98 98),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6272,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R Z7081 u80 80),Z1876,Z1876⟩,(R (R Z2718 u84 84) u120 120),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨Z1106,Z6450,Z1106,Z1106⟩,⟨Z2074,(R (R Z7271 u75 75) u98 98),Z2074,Z2074⟩,(R u121 (R u107 Z3060 107) 121),Z5509⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5586 u63 63) u127 127),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6508,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,(R Z7358 u28 28),Z2136,Z2136⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z343 7),(R Z5972 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1530 126),Z6690,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2347,Z7701,Z2347,Z2347⟩,Z3521⟩,⟨⟨(R Z649 u69 69),(R Z6138 u98 98),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u107 Z1793 107),Z6971,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2613,Z5005⟩,⟨⟨(R Z887 u20 20),(R Z6332 u80 80),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1953,Z7153,Z1953,Z1953⟩,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5662 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6552 u28 28),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2226 107),(R Z7443 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3323⟩,⟨⟨(R u65 Z430 65),Z6012,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1582,Z6802,Z1582,Z1582⟩,⟨(R (R Z2426 u43 43) u63 63),Z7787,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3649⟩,⟨⟨(R Z700 u80 80),(R Z6180 u75 75),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1827,(R Z7000 u28 28),Z1827,Z1827⟩,Z2656,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6374,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R (R Z7193 u75 75) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2949 121),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5738,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1358,(R Z6602 u98 98),Z1358,Z1358⟩,⟨(R u107 Z2270 107),(R Z7475 u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3385⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6052,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1653 u80 80),(R Z6893 u98 98),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3868⟩,⟨⟨(R u71 Z745 71),(R Z6228 u75 75),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1854,(R Z7042 u75 75),Z1854,Z1854⟩,(R u56 Z2678 56),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨Z1076,Z6422,Z1076,Z1076⟩,⟨Z2030,(R Z7247 u75 75),Z2030,Z2030⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z5837 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u76 Z1430 76),Z6646,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2287 76),Z7520,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3446⟩,⟨⟨Z606,Z6098,Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z6915 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2541 121),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z833 u145 145),Z6286,(R Z833 u145 145),(R Z833 u145 145)⟩,⟨(R Z1893 u5 5),Z7107,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1110,(R Z6464 u98 98),Z1110,Z1110⟩,⟨(R Z2080 u120 120),(R Z7282 u75 75),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5541 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1123,Z6484,Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R Z7289 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3121⟩,⟨⟨(R u71 Z331 71),(R (R Z5856 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1461,Z6660,Z1461,Z1461⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7633 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3472⟩,⟨⟨(R Z621 u5 5),(R Z6112 u80 80),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1724,(R Z6935 u80 80),Z1724,Z1724⟩,Z2560,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6300 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7124,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z5155 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5610,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6524,Z1182,Z1182⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7394,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z366 71),Z5984,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1546 126),Z6708,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2386 126),Z7729,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨Z654,Z6150,Z654,Z654⟩,⟨(R u107 Z1808 107),Z6983,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2631,Z5036⟩,⟨⟨(R Z913 u84 84),(R Z6348 u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1972 u98 98),Z7166,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u56 Z2897 56),(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5696,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u121 Z1277 121),(R Z6568 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2239 u75 75) 107),(R Z7454 u80 80),(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,Z3353⟩,⟨⟨(R u26 Z450 26),Z6026,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z6859 u98 98),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u107 Z2434 107),(R Z7811 u98 98),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3692⟩,⟨⟨Z705,(R (R Z6194 u28 28) u75 75),Z705,Z705⟩,⟨Z1832,(R Z7015 u98 98),Z1832,Z1832⟩,Z2661,(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R u53 Z1027 53),Z6392,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u71 Z2007 71),(R (R Z7200 u75 75) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2954 121),(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5752 u63 63) u127 127),Z290,Z290⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z6614 u98 98),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z7485 u80 80),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3413⟩,⟨⟨(R u76 Z586 76),(R Z6064 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1658 u80 80),Z6898,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R Z2504 u80 80),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z774,Z6244,Z774,Z774⟩,⟨(R Z1865 u98 98),Z7067,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2700,(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6434,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u56 Z2047 56),(R (R Z7256 u28 28) u75 75),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u57 Z3022 57),(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,(R Z6494 u28 28),Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z7303 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z336 7),Z5956,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1485,Z6672,Z1485,Z1485⟩,⟨Z2332,Z7639,Z2332,Z2332⟩,Z3500⟩,⟨⟨Z631,Z6124,Z631,Z631⟩,⟨Z1735,(R Z6944 u80 80),Z1735,Z1735⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R (R Z6310 u28 28) u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z7135 u28 28),Z1925,Z1925⟩,(R u56 (R u53 Z2829 53) 56),(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5631 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1222,Z6532,Z1222,Z1222⟩,⟨(R Z2186 u98 98),(R Z7409 u80 80),(R Z2186 u98 98),(R Z2186 u98 98)⟩,(R u126 Z3306 126)⟩,⟨⟨Z387,(R Z5992 u28 28),Z387,Z387⟩,⟨Z1558,Z6722,Z1558,Z1558⟩,⟨(R u126 Z2393 126),(R (R Z7746 u28 28) u98 98),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3613⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6160,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1820,Z6991,Z1820,Z1820⟩,Z2645,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6358,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R Z1976 u98 98),Z7172,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),Z5256⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5707 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z6584,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R (R Z7464 u80 80) u98 98),Z2253,Z2253⟩,Z3372⟩,⟨⟨(R u76 Z470 76),(R Z6036 u75 75),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1614,(R Z6886 u80 80),Z1614,Z1614⟩,⟨Z2454,Z7844,Z2454,Z2454⟩,Z3750⟩,⟨⟨(R u7 Z714 7),(R Z6208 u75 75),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1837,Z7022,Z1837,Z1837⟩,Z2665,(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R Z1044 u5 5),Z6404,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u71 Z2016 71),(R Z7213 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2958 121),Z5423⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5773 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1378,(R Z6626 u98 98),Z1378,Z1378⟩,⟨Z2279,Z7507,Z2279,Z2279⟩,Z3425⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u80 80),Z6076,(R (R u76 (R Z593 u75 75) 76) u80 80),(R (R u76 (R Z593 u75 75) 76) u80 80)⟩,⟨(R u1 Z1672 1),(R Z6905 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2509 57),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R Z783 u12 12),Z6260,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1869,(R Z7077 u80 80),Z1869,Z1869⟩,(R (R Z2715 u84 84) u120 120),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1103,Z6444,Z1103,Z1103⟩,⟨Z2061,(R (R Z7267 u75 75) u98 98),Z2061,Z2061⟩,(R u121 Z3048 121),(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5571 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z6502 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7328,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z340 7),(R Z5964 u75 75),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1497,Z6682,Z1497,Z1497⟩,⟨Z2344,Z7673,Z2344,Z2344⟩,Z3506⟩,⟨⟨Z644,(R Z6132 u28 28),Z644,Z644⟩,⟨(R (R Z1789 u3 3) u43 43),Z6957,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R Z2610 u98 98),Z4991⟩,⟨⟨(R u26 Z873 26),(R Z6324 u80 80),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7149 u98 98),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5646 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z6544 u28 28),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2217 107),(R Z7435 u80 80),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3320⟩,⟨⟨(R u65 Z418 65),Z6004,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1578 u63 63),Z6775,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2405,(R Z7759 u28 28),Z2405,Z2405⟩,Z3644⟩,⟨⟨Z685,(R Z6172 u75 75),Z685,Z685⟩,⟨Z1824,(R Z6996 u28 28),Z1824,Z1824⟩,Z2651,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),Z6368,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1986 7),(R Z7185 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57),Z5270⟩⟩,⟨⟨⟨Z259,Z5732,Z259,Z259⟩,⟨Z1341,Z6594,Z1341,Z1341⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z7469 u80 80),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3380⟩,⟨⟨(R u76 Z481 76),(R Z6044 u80 80),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1637,Z6890,Z1637,Z1637⟩,Z2472,Z3823⟩,⟨⟨(R u7 Z722 7),(R Z6220 u75 75),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1851,Z7030,Z1851,Z1851⟩,(R u56 Z2671 56),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6416,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2022 71),(R (R Z7240 u75 75) u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5822 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1393 u75 75),Z6636,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u76 Z2284 76),(R Z7514 u98 98),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3441⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6086,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z6911 u75 75),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 (R u53 Z2524 53) 57),Z4929⟩,⟨⟨(R u1 Z823 1),Z6276,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u53 Z1879 53),(R Z7085 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2731 53),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨Z1107,Z6452,Z1107,Z1107⟩,⟨(R Z2077 u120 120),(R Z7274 u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3071,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z6512,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2140,(R Z7360 u28 28),Z2140,Z2140⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),Z5974,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1535 126),Z6694,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),(R Z7707 u98 98),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3522⟩,⟨⟨(R Z650 u69 69),(R Z6140 u98 98),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u107 Z1796 107),(R Z6972 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2619,Z5010⟩,⟨⟨Z897,(R Z6334 u80 80),Z897,Z897⟩,⟨Z1954,Z7157,Z1954,Z1954⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z5671 u63 63) u127 127),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z6554 u28 28),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2232 107),(R (R (R Z7445 u28 28) u80 80) u98 98),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3326⟩,⟨⟨(R u65 Z431 65),Z6014,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1585,Z6825,Z1585,Z1585⟩,⟨(R u107 Z2428 107),Z7788,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3651⟩,⟨⟨(R Z701 u80 80),(R Z6184 u75 75),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1828,Z7005,Z1828,Z1828⟩,Z2657,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6376,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z7195 u75 75) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2950 121),Z5296⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5741,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1359,(R Z6604 u98 98),Z1359,Z1359⟩,⟨(R u107 Z2271 107),(R Z7479 u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3386⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),Z6056,(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨Z1654,Z6894,Z1654,Z1654⟩,Z2485,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z6232 u75 75),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1861,(R Z7049 u75 75),Z1861,Z1861⟩,Z2680,(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1077,Z6424,Z1077,Z1077⟩,⟨Z2035,(R (R Z7250 u28 28) u75 75),Z2035,Z2035⟩,(R u126 (R u121 Z2996 121) 126),Z5459⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5842 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u76 Z1439 76),Z6648,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u76 Z2288 76),Z7535,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3449⟩,⟨⟨Z609,Z6100,Z609,Z609⟩,⟨(R Z1706 u98 98),(R Z6916 u75 75),(R Z1706 u98 98),(R Z1706 u98 98)⟩,(R u121 Z2542 121),Z4952⟩,⟨⟨(R u65 Z840 65),Z6288,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,Z7114,Z1899,Z1899⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨Z1113,Z6468,Z1113,Z1113⟩,⟨(R Z2081 u120 120),(R Z7283 u75 75),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z5520 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28581 ok28581)
