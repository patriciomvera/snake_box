import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s36456 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1008900880973791272) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198019) (lf 1035953265466703958) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 6051252709085342334988) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 139275) (lf 3506557) (lf 139275) (lf 139275)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1130485979237498892) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1044953870738718740) (lf 2007251) (lf 2007251))) (node (node (lf 1515671) (lf 1026926274868150279) (lf 1515671) (lf 1515671)) (node (lf 1126004372998078618) (lf 109963645616186) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1126021967331868874) (lf 138003206111264) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902529118) (lf 936849888569327652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596059) (lf 85770363011100) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 136352327729216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 16846094520) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 936856486981271620) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950750852) (lf 3375457) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 57727112241189) (lf 1008911876090232872) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513037) (lf 123159932829786) (lf 15906513037) (lf 15906513037)) (node (lf 109412288176133265261609002) (lf 8560054939110678544396) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 981870490002604060) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 954857687458938924) (lf 12819226791) (lf 12819226791)) (node (lf 1531274456545771588) (lf 134702523645972) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023543) (lf 1071975468637208598) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 14227767307) (lf 50031738740763) (lf 50031738740763)) (node (lf 864796144299262110) (lf 981886981804605498) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451415) (lf 1130525563267301412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293443) (lf 855785095410728998) (lf 3293443) (lf 3293443))) (node (node (lf 35736342749213) (lf 7822284264148849655836) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377182341) (lf 128656283091016) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 134704671522884) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3309873) (lf 1071984267011932264) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 704552) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 8486529217773582450784) (lf 7449731143) (lf 7449731143)) (node (lf 1639370194860933164) (lf 8781541968785162420236) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1543675923) (lf 327691) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 8412724198492798189612) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 1130517865746268182) (lf 65426780905495) (lf 65426780905495)) (node (lf 25233924214) (lf 1044936278955327514) (lf 25233924214) (lf 25233924214))) (node (node (lf 8043492070650799079562) (lf 119855223881739) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288670369) (lf 12483280954) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332555735073) (lf 1130531060959739942) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211535) (lf 999917875672891430) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893777) (lf 10469687324) (lf 106113677893777) (lf 106113677893777)) (node (lf 113263121064130) (lf 981901275455766612) (lf 113263121064130) (lf 113263121064130)) (node (lf 108203214782563847118798886) (lf 138003206504528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 972891882009526342) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1400971) (lf 3539315) (lf 1400971) (lf 1400971)) (node (lf 59926403915789) (lf 15435874344) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396644407632502259728) (lf 1035953267077333092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407344877774) (lf 828750302298767380) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10537312403) (lf 954865381221548043) (lf 10537312403) (lf 10537312403)) (node (lf 170432221659174) (lf 1053936879261270060) (lf 170432221659174) (lf 170432221659174)) (node (lf 52233044189211) (lf 1130517866014703642) (lf 52233044189211) (lf 52233044189211)) (node (lf 1007675) (lf 972888580924456992) (lf 1007675) (lf 1007675))) (node (node (lf 88521223397525) (lf 15704612970) (lf 88521223397525) (lf 88521223397525)) (node (lf 6644392003) (lf 981890280339488832) (lf 6644392003) (lf 6644392003)) (node (lf 1153045214564843680) (lf 1130512369932877872) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244315) (lf 1044936280431722544) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 125354795368476) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 1053958869493825620) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 828743704692031500) (lf 1908841) (lf 1908841)) (lf 3424585)))) (node (node (node (node (lf 548899) (lf 3408215) (lf 548899) (lf 548899)) (node (lf 125355869642884) (lf 1116987273641295912) (lf 125355869642884) (lf 125355869642884)) (node (lf 15772246211) (lf 1053968763756265558) (lf 15772246211) (lf 15772246211)) (node (lf 136355080077512) (lf 828752500785184780) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 105564659515436) (lf 4228243499) (lf 4228243499)) (node (lf 102157552558725185994768402) (lf 1130494775330652172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023635) (lf 972865490508840982) (lf 2023635) (lf 2023635))) (node (node (lf 14563942549) (lf 105561572507659) (lf 14563942549) (lf 14563942549)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 1130496975964553252) (lf 6510321755) (lf 6510321755)) (node (lf 17249018081) (lf 972881984123027492) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829787) (lf 8043555121041219354652) (lf 10805829787) (lf 10805829787)) (node (lf 125907571876035) (lf 116561655005256) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930430972003) (lf 127555697860712) (lf 59930430972003) (lf 59930430972003)) (node (lf 3457321) (lf 118760544862278) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 1333122667058085924) (lf 12885426216) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 129756332376204) (lf 125358956118106) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407411962027) (lf 972874285930905612) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436219409) (lf 10469212167) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 1035922479141011500) (lf 1450033) (lf 1450033)) (node (lf 1531274456545656852) (lf 1130534358286712852) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 991351) (lf 7010483408616565243930) (lf 991351) (lf 991351))) (node (node (lf 85232590957989897410068490) (lf 119852807929867) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 1008908579568877626) (lf 105565935485086) (lf 105565935485086)) (node (lf 105784551419033653416149022) (lf 1130500274633703462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479))) (node (node (lf 10625612834976808796176) (lf 8486367050803601473564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 47833655337027) (lf 13422805064) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108474179749) (lf 1130517868967493702) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 8560181067388035842110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3506539) (lf 581639) (lf 581639)) (node (lf 6862972516324592599178) (lf 14630469672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 1026943868799320160) (lf 14966989007) (lf 14966989007)) (node (lf 1941733) (lf 999917873928060940) (lf 1941733) (lf 1941733))) (node (node (lf 5570224147) (lf 837764092583575563) (lf 5570224147) (lf 5570224147)) (node (lf 105564995944592) (lf 9150593961442522431532) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930389) (lf 1103509462121775126) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956185305) (lf 972867690203217952) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1286173) (lf 15033171979) (lf 1286173) (lf 1286173)) (node (lf 869299194036617376) (lf 8265096213702441074752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401323032608) (lf 1130507971483648042) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326223) (lf 8781695105466144456742) (lf 3326223) (lf 3326223))) (node (node (lf 15101075617) (lf 8486484144393913319452) (lf 15101075617) (lf 15101075617)) (node (lf 126457663250626) (lf 9150593983432754987092) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407277777095) (lf 1130534362313244752) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408193) (lf 8560289158177139441734) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11068532859376786243596) (lf 136347898544168) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448521) (lf 136354743648356) (lf 14027448521) (lf 14027448521)) (node (lf 131407076245678) (lf 828753600833699860) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295474325) (lf 1026922976333217799) (lf 14295474325) (lf 14295474325)) (node (lf 16644571321) (lf 7379562422871689527354) (lf 16644571321) (lf 16644571321)) (node (lf 52232909905947) (lf 1130534358689366042) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007725) (lf 828753601907441700) (lf 1007725) (lf 1007725))) (node (node (lf 720662262378037388) (lf 16643981323) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 123158187999296) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 138003206242352) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 8191210149419573297200) (lf 3391773) (lf 3391773))) (node (node (lf 15235113123) (lf 126454307012636) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 1008926169741606998) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500755017) (lf 7453160222693544607756) (lf 66527500755017) (lf 66527500755017)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 1008908577555300392) (lf 6912598055) (lf 6912598055)) (node (lf 8634058124478159274122) (lf 1117021358502264918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030211084331) (lf 828753600296828940) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 1130507969470382092) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 936849887629803542) (lf 2056371) (lf 2056371))) (node (node (lf 1515681) (lf 13422911560) (lf 1515681) (lf 1515681)) (node (lf 4362592287) (lf 1026922976333447226) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 101166076616740) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 8560181053094384680996) (lf 3162371) (lf 3162371))) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (node (lf 14295834821) (lf 119860189937736) (lf 14295834821) (lf 14295834821)) (node (lf 59930162520101) (lf 1130514569895690302) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260715) (lf 1044946176573243466) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1155205) (lf 3424613) (lf 1155205) (lf 1155205)) (node (lf 58827831894059) (lf 1008922871206674472) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 126458467762266) (lf 5436465227) (lf 5436465227)) (node (lf 9224444023324234498218) (lf 1044936278015803404) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 14026940557) (lf 85770362912779) (lf 14026940557) (lf 14026940557)) (node (lf 35737416572945) (lf 94566456410156) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098997070630109380) (lf 1130494776001740822) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986798679) (lf 828753601236353050) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 8456421387) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 1026922978078392378) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1130507971215212582) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 10805829789) (lf 109961632350236) (lf 10805829789) (lf 10805829789)) (node (lf 56630687948871) (lf 14227783764) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041038983332) (lf 1103509465343000646) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 8781650082664010203198) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13422952580) (lf 3309935) (lf 13422952580) (lf 13422952580)) (node (lf 8633913991695749628042) (lf 15033172008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040714443) (lf 128657893703776) (lf 16040714443) (lf 16040714443)) (node (lf 69826438324327) (lf 5682272796012252938260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013756563) (lf 1053936877918584839) (lf 12013756563) (lf 12013756563)) (node (lf 2523172) (lf 125355869110316) (lf 2523172) (lf 2523172)) (node (lf 16711885013) (lf 1130493676758532122) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360888) (lf 855785095008075808) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944730714125) (lf 15301640203) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 9150539929242110165056) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 123710025113761) (lf 138003206193194) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 118759605223466) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 981870489130188828) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 125358553464916) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 138004682965102) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 999917878088810570) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 8264979109117012951084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399313) (lf 1053968765098475622) (lf 14027399313) (lf 14027399313)) (node (lf 974931) (lf 972874286467776532) (lf 974931) (lf 974931))) (node (node (lf 1237015) (lf 1053944576715079738) (lf 1237015) (lf 1237015)) (node (lf 1414197357364863002) (lf 8265006138411358617658) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 104576584825608357357961242) (lf 1130496975696117792) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 828755800930730020) (lf 2105595) (lf 2105595))) (node (node (lf 87971467526284) (lf 136348771008632) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 8634103152771341254720) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 138001461477438) (lf 7181459523) (lf 7181459523)) (node (lf 3522845) (lf 972891880533131312) (lf 3522845) (lf 3522845))) (node (node (lf 6778298403) (lf 1053928083168247836) (lf 6778298403) (lf 6778298403)) (node (lf 8560262142083443769540) (lf 14630469718) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500738601) (lf 6125012663782550487052) (lf 66527500738601) (lf 66527500738601)) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3178845) (lf 1597579) (lf 1597579)) (node (lf 15436406946) (lf 1116994970222805032) (lf 15436406946) (lf 15436406946)) (node (lf 13624713357) (lf 136347898544214) (lf 13624713357) (lf 13624713357)) (node (lf 61030076801067) (lf 828755799320117260) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695919) (lf 954848888546885639) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 8486457131592242069548) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 1130525561656688652) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056518695862450) (lf 972886381230080022) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 972878685320429716) (lf 1026937269984591879) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 8523341871) (lf 8265123232001670463546) (lf 8523341871) (lf 8523341871)) (node (lf 53332690034775) (lf 1103496268921569316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227907) (lf 8560289139485441769508) (lf 3227907) (lf 3227907))) (node (node (lf 14966579351) (lf 8412553052910864777244) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 125357748158536) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731139018789) (lf 1130525565012131902) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 127557845844072) (lf 3522861) (lf 3522861)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 14227767336) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 1053962168028708954) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 972885281047347212) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 123151745089547) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 8634058105779951190060) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1098997070629994644) (lf 138001058545686) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16645021926) (lf 8781415875692177211418) (lf 16645021926) (lf 16645021926))) (node (node (lf 120407194820755) (lf 1053962168901124186) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691389089) (lf 128655343566906) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610177917086) (lf 134704671277094) (lf 122610177917086) (lf 122610177917086)) (node (lf 3260685) (lf 8781505954281794551846) (lf 3260685) (lf 3260685))) (node (node (lf 15100813471) (lf 8486457122796149047324) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768159698950) (lf 8412697198885266473044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1103503968053215306) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 999917877686157380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 1053967664244621352) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 15033417824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291503) (lf 6272586620770541846548) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704425491) (lf 11543863340) (lf 5704425491) (lf 5704425491)) (node (lf 4228177943) (lf 126455380754476) (lf 4228177943) (lf 4228177943)) (node (lf 16711885001) (lf 138001058578458) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 1044936279357980704) (lf 2056315) (lf 2056315))) (node (node (lf 10478164982626875818004) (lf 1117019160754192486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5570601027) (lf 12885606464) (lf 5570601027) (lf 5570601027)) (node (lf 141302345375905) (lf 134702523875376) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293463) (lf 8781650071668893925418) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 123155772080156) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 126458065109076) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1103512766159634536) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162439) (lf 8781695136252470034526) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10537246853) (lf 3391869) (lf 10537246853) (lf 10537246853)) (node (lf 1062944631225090188) (lf 837764097147093036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 15704506474) (lf 5839167571) (lf 5839167571)) (node (lf 1666398940256026706) (lf 1044936278552674324) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 10604437650) (lf 102263037575179) (lf 10604437650) (lf 10604437650)) (node (lf 105015911276699) (lf 105565599039546) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 1130512368859136032) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 7010555471708161441828) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 1008892084880736284) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 126456722931776) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 134704134553680) (lf 15369789635) (lf 15369789635)) (node (lf 3277089) (lf 936853188446388286) (lf 3277089) (lf 3277089))) (node (node (lf 6778363941) (lf 837764092583575592) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500754599946) (lf 1035951066443415638) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608659657) (lf 7010456379322219577356) (lf 128108608659657) (lf 128108608659657)) (lf 3342673))))) (node (node (node (node (node (lf 548871) (lf 3490133) (lf 548871) (lf 548871)) (node (lf 94569074278532) (lf 1026915279751708712) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 1053967664244621398) (lf 14698537163) (lf 14698537163)) (node (lf 128108541542600) (lf 6272613637970259607564) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 1130488178260787212) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8781650059574266019860) (lf 2007219) (lf 2007219))) (node (node (lf 1777815) (lf 12885426187) (lf 1777815) (lf 1777815)) (node (lf 1126004372998013082) (lf 900822188511789114) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331868826) (lf 1130525562998865952) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544902529086) (lf 118759605174308) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228112407) (lf 6862963500321660567580) (lf 4228112407) (lf 4228112407)) (node (lf 11953940565910645915652) (lf 12885934144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442819) (lf 134705074077790) (lf 15772442819) (lf 15772442819)) (node (lf 3227943) (lf 118760410644548) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 57727649128487) (lf 1026926274868150312) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906414733) (lf 9150593986731289870426) (lf 15906414733) (lf 15906414733)) (node (lf 109412288167125515646877738) (lf 8781415867995595816972) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5435957261) (lf 1026906486276390940) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 981879282807259180) (lf 16040452263) (lf 16040452263)) (node (lf 1531274456545771540) (lf 138001058529300) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 8523817079) (lf 6051252716781923729434) (lf 8523817079) (lf 8523817079))) (node (node (lf 85231410240267290920763402) (lf 14228217940) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935583406) (lf 8412724206189379584058) (lf 105565935583406) (lf 105565935583406)) (node (lf 69825364451407) (lf 1103509463061299236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 35736342732817) (lf 8043645193033766928412) (lf 35736342732817) (lf 35736342732817)) (node (lf 8412670170696942895236) (lf 9150639012831959007304) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134568224772871192612) (lf 1103503967650562116) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375413) (lf 972885284402790462) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 136347495612456) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 8634103170363527299168) (lf 7449862223) (lf 7449862223)) (node (lf 15906726117) (lf 8191264172823892541452) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 1138728) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 8486511174787770613804) (lf 97318457409680) (lf 97318457409680)) (node (lf 12618104422856248672326) (lf 134704671146006) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 25233924200) (lf 972891879056736282) (lf 25233924200) (lf 25233924200))) (node (node (lf 8043618172539944263818) (lf 1026943869671735392) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 141300197695665) (lf 1116994970625966138) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 1071975469710950438) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938193) (lf 1116978477548617756) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177416278210) (lf 8412724220483030745172) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214755541699262988326) (lf 1103503968455868496) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522875) (lf 999917877820375110) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 11068262641749675245580) (lf 15704342568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513254010252492816) (lf 128658162139236) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 131407344877742) (lf 7010483405318030360596) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14295408787) (lf 102260353220619) (lf 14295408787) (lf 14295408787)) (node (lf 170432221659158) (lf 136350985551916) (lf 170432221659158) (lf 170432221659158)) (node (lf 51133398278219) (lf 1130525562596212762) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056427) (lf 972891879459389472) (lf 2056427) (lf 2056427))) (node (node (lf 88521223397517) (lf 1117021359777448042) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 8412724209487914467392) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214162190496) (lf 1130514568956166192) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277083) (lf 1071957878195994672) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 9150611967044938924060) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 136353669906516) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 7010429357724455305228) (lf 66527500755045) (lf 66527500755045)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 94566456066088) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 15435874390) (lf 15772377291) (lf 15772377291)) (node (lf 1925227) (lf 7010501415318493364236) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 864785694911365164) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1130496974353940492) (lf 14698586323) (lf 14698586323)) (node (lf 2023603) (lf 8560009908611962896406) (lf 2023603) (lf 2023603))) (node (node (lf 1515669) (lf 981894675969933323) (lf 1515669) (lf 1515669)) (node (lf 4362592315) (lf 954865384040333370) (lf 4362592315) (lf 4362592315)) (node (lf 6241869909) (lf 792723702625468452) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 8560145024297365651492) (lf 17249018049) (lf 17249018049))) (node (node (lf 10805829783) (lf 8412490002516081475612) (lf 10805829783) (lf 10805829783)) (node (lf 14295802051) (lf 1053952271081717832) (lf 14295802051) (lf 14295802051)) (node (lf 57731139264581) (lf 134706147819630) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522857) (lf 1044943977549987910) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 1333122667527872548) (lf 105561572507688) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 129755929673868) (lf 9150612001129799385178) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411765419) (lf 8560081960708442816524) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187981) (lf 10469212171) (lf 1187981) (lf 1187981)) (node (lf 35737416622121) (lf 1053936877918928940) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530437) (lf 1130488178931875862) (lf 119311307530437) (lf 119311307530437)) (node (lf 8523800679) (lf 6272631660065350516762) (lf 8523800679) (lf 8523800679))) (node (node (lf 87421711769747) (lf 123151745466379) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 8634103149472806371386) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195727) (lf 134702523793446) (lf 123710025195727) (lf 123710025195727)) (node (lf 3449251) (lf 118759605190694) (lf 3449251) (lf 3449251))) (node (node (lf 10625756950164884652048) (lf 8633941003393546321948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47834058006599) (lf 1026937269984608340) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229124) (lf 134704671539270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3506485) (lf 8781541996272953114686) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1187973) (lf 3539307) (lf 1187973) (lf 1187973)) (node (lf 8633859947400709554314) (lf 119855223881768) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 8634112177562782056544) (lf 16040730831) (lf 16040730831)) (node (lf 15906676909) (lf 1044953870201847820) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 954857684640038923) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1008900882987483180) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1130531059885998102) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185273) (lf 828753601639006240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236565) (lf 15033524320) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 8412670166292385923136) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025179345) (lf 1130512369530224682) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178773) (lf 828759099868315690) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454609) (lf 8634058096983858167836) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 1008922873220038740) (lf 1646665) (lf 1646665)) (node (lf 131407277777063) (lf 134705074339934) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440961) (lf 8781650087062056714310) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887652990688889487364) (lf 3449251) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 7084387488397454164012) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 15301853284) (lf 15101206735) (lf 15101206735)) (node (lf 1076488969238724782) (lf 972868788909555732) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14295408773) (lf 1026922976333217803) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 972868789983297572) (lf 1007709) (lf 1007709))) (node (node (lf 87971467575444) (lf 16644137080) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 9150593972437638709312) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 1130525564072607792) (lf 6778806339) (lf 6778806339)) (node (lf 3440925) (lf 8560145030894435418160) (lf 3440925) (lf 3440925))) (node (node (lf 8338730055520019054755) (lf 1035913684658733084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 1026940568519524438) (lf 14564335817) (lf 14564335817)) (node (lf 66527500754985) (lf 972859992279531532) (lf 66527500754985) (lf 66527500754985)) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1026922976333217832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415749) (lf 128651317035094) (lf 14027415749) (lf 14027415749)) (node (lf 59930565173291) (lf 7453232280287582666764) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695883) (lf 85771235426332) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 8043735273822407524396) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 1130514566540247052) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 118759605059606) (lf 1859795) (lf 1859795))) (node (node (lf 1777825) (lf 116554004594699) (lf 1777825) (lf 1777825)) (node (lf 8523358271) (lf 1035930175722405946) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 138001058660388) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 972891879727824932) (lf 3187075) (lf 3187075))) (node (node (lf 12819095707) (lf 774704906270769180) (lf 12819095707) (lf 12819095707)) (node (lf 15369576645) (lf 981894678385999944) (lf 15369576645) (lf 15369576645)) (node (lf 55531981545509) (lf 1130517868430622782) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309867) (lf 118761215950928) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1220741) (lf 3457381) (lf 1220741) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 1026937269984591912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1035947769519194202) (lf 5436465223) (lf 5436465223)) (node (lf 9224444023324234301610) (lf 7305766414088694906892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1319057) (lf 116553870016523) (lf 1319057) (lf 1319057)) (node (lf 91880723694654925561987088) (lf 8265123224305089069100) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1098997070630109332) (lf 1130496975025029142) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 974951) (lf 8560036932408750424090) (lf 974951) (lf 974951))) (node (node (lf 120407060603027) (lf 1026940568519524363) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 8634112156672061128762) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269373598) (lf 1130512369261789222) (lf 123160269373598) (lf 123160269373598)) (node (lf 3178765) (lf 7305766428382346068006) (lf 3178765) (lf 3178765))) (node (node (lf 106113677910173) (lf 8043735265026314502172) (lf 106113677910173) (lf 106113677910173)) (node (lf 98530627489893313900199942) (lf 1117009263874195540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8781695118660283990078) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 1117015860944044072) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 9150639026026098540640) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 972859992816402452) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 1053936877918584843) (lf 14161240211) (lf 14161240211)) (node (lf 2523156) (lf 9150611975841031946284) (lf 2523156) (lf 2523156)) (node (lf 136904298930377) (lf 1130494776270176282) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812229816) (lf 891813892027105312) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069845) (lf 15301959780) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 954868682575216704) (lf 1597507) (lf 1597507)) (node (lf 141302345490593) (lf 1130525563669954602) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211543) (lf 1044936280029069354) (lf 3211543) (lf 3211543))) (node (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 9150611997831264501844) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 1103509466953613406) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 1071975472126869578) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10537279629) (lf 3187075) (lf 10537279629) (lf 10537279629)) (node (lf 792728653582860428) (lf 8412553061706957799468) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 136354877866086) (lf 15101206673) (lf 15101206673)) (node (lf 1007715) (lf 8560081965106489327636) (lf 1007715) (lf 1007715))) (node (node (lf 5838659603) (lf 12482723851) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957843482) (lf 8412580091001303466042) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 1130500274231050272) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056429) (lf 7010528450110397169700) (lf 2056429) (lf 2056429))) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 125357211287616) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 134703329247300) (lf 7181459491) (lf 7181459491)) (node (lf 3178785) (lf 1044953872617766960) (lf 3178785) (lf 3178785))) (node (node (lf 3020234789) (lf 136349911810076) (lf 3020234789) (lf 3020234789)) (node (lf 1663051) (lf 1117012562409111638) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 6272586616372495335436) (lf 57731139051561) (lf 57731139051561)) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 15436464295) (lf 102263037575208) (lf 15436464295) (lf 15436464295)) (node (lf 15906463885) (lf 8412724223781565628506) (lf 15906463885) (lf 15906463885)) (node (lf 61030076604459) (lf 7010528436916257636364) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 927837191354318986) (lf 954848888546885643) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 51132995624981) (lf 1130534357749841932) (lf 51132995624981) (lf 51132995624981)) (node (lf 2040053) (lf 8560181045397803286550) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 1026937269984591883) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 8486484160886587736122) (lf 8523341855) (lf 8523341855)) (node (lf 69825498701915) (lf 1130517866685792292) (lf 69825498701915) (lf 69825498701915)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 8633913981795782049820) (lf 14966841503) (lf 14966841503)) (node (lf 15369674949) (lf 9150611991234194735176) (lf 15369674949) (lf 15369674949)) (node (lf 59930162274341) (lf 1103509464806129726) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 130856380727406) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 116556688949288) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989323) (lf 136354072559706) (lf 6375989323) (lf 6375989323)) (node (lf 7315742821) (lf 7453376395475658784780) (lf 7315742821) (lf 7315742821))) (node (node (lf 14027071633) (lf 125351036780555) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 119858310889516) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470487) (lf 1130507970141470742) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 7010555466210603302938) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 14630469643) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197744825) (lf 9150639005135377612858) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 138003206160422) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 972886382303821862) (lf 3293453) (lf 3293453))) (node (node (lf 10805813393) (lf 116558702215196) (lf 10805813393) (lf 10805813393)) (node (lf 113812943986883) (lf 8634058127770183745620) (lf 113812943986883) (lf 113812943986883)) (node (lf 56631493189671) (lf 1130525565817438282) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391803) (lf 1044953873959944260) (lf 3391803) (lf 3391803)))) (node (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 59926403964965) (lf 15301640232) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 1117015861346893920) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 7010456383720266088468) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5704491029) (lf 1116987274916986924) (lf 5704491029) (lf 5704491029)) (node (lf 7986470951) (lf 1035922480751755308) (lf 7986470951) (lf 7986470951)) (node (lf 1117015867454554312) (lf 1130507970409906202) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1040507) (lf 972881983854592032) (lf 1040507) (lf 1040507))) (node (node (lf 10478164982626875817996) (lf 126453166358630) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5033746499) (lf 105561572687936) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564909264) (lf 138001058758704) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326231) (lf 855785096081817648) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013063) (lf 1035944470984310868) (lf 119311039013063) (lf 119311039013063)) (node (lf 9076843046387410583718) (lf 1130534363923857512) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211591))) (node (node (node (lf 11610988677) (lf 3416479) (lf 11610988677) (lf 11610988677)) (node (lf 1062946280693858444) (lf 7822284272944942678060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 1117021358905032810) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 972885281584218132) (lf 2023669) (lf 2023669))) (node (node (lf 1237141) (lf 105558888153099) (lf 1237141) (lf 1237141)) (node (lf 105015911211163) (lf 9150449853951027707962) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 1130514567882424352) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754267570412) (lf 972874287541518372) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6375612447) (lf 1026906483658653724) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 1035933475868033088) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 138002669437008) (lf 15369789603) (lf 15369789603)) (node (lf 3326241) (lf 118760007991358) (lf 3326241) (lf 3326241))) (node (node (lf 6778298373) (lf 864785690750451752) (lf 6778298373) (lf 6778298373)) (node (lf 12175328513094792527882) (lf 15033172054) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977)) (lf 3277139))))) (node (node (node (node (node (lf 286731) (lf 3539285) (lf 286731) (lf 286731)) (node (lf 125355869642914) (lf 1053936877918584872) (lf 125355869642914) (lf 125355869642914)) (node (lf 15772278987) (lf 15301640278) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425608) (lf 7010483400919983849484) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 1130491476795719692) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 5903651740395191353366) (lf 2056439) (lf 2056439))) (node (node (lf 1319061) (lf 12886040640) (lf 1319061) (lf 1319061)) (node (lf 1126002723126591642) (lf 8412670162993851039802) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331803290) (lf 1130534359092019232) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902398014) (lf 999900283352629284) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6375596055) (lf 7084324429206577840156) (lf 6375596055) (lf 6375596055)) (node (lf 13490495683) (lf 1116998269160849472) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 138003608961118) (lf 15772442787) (lf 15772442787)) (node (lf 3260711) (lf 1044942878038360132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128485) (lf 1035933474257109032) (lf 57727649128485) (lf 57727649128485)) (node (lf 129756332376260) (lf 1008926171754922074) (lf 129756332376260) (lf 129756332376260)) (node (lf 109412288176132714901618730) (lf 828759097855049740) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008900880974135340) (lf 16040583343) (lf 16040583343)) (node (lf 1531270608053633044) (lf 134704671129620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147495) (lf 6125039693076896153626) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 1117009265149542484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935583390) (lf 8634085135074296856634) (lf 105565935583390) (lf 105565935583390)) (node (lf 69825364418639) (lf 1130534359360454692) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326211) (lf 891813892429758502) (lf 3326211) (lf 3326211))) (node (node (lf 53330676293661) (lf 8265006121918684200988) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1053952272424058952) (lf 1630279) (lf 1630279)) (node (lf 13134568226422339960868) (lf 1103509465208782916) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391797) (lf 972886383914434622) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3441003) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 1008926169741606952) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 1941739) (lf 8781559983183671934988) (lf 1941739) (lf 1941739))) (node (node (lf 5570207763) (lf 136348770959400) (lf 5570207763) (lf 5570207763)) (node (lf 864788446912544912) (lf 8634085127377715462188) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 138003206029334) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956300009) (lf 999917874867585050) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8043618171440365453450) (lf 1053965465221333003) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 141300197695649) (lf 109964048269376) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348640) (lf 1130500274902138922) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260687) (lf 8560289140584953397286) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 8265123215508996046876) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457260597442) (lf 8486511196778003169364) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407277777123) (lf 1130525566220091472) (lf 131407277777123) (lf 131407277777123)) (node (lf 3350935) (lf 1044953874094161990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292772) (lf 16643981352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1513262256791076880) (lf 9150639028225121796196) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1076488969238724782) (lf 972867689397911572) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670547) (lf 981886979388424203) (lf 117108525670547) (lf 117108525670547)) (node (lf 170432221462550) (lf 11543756844) (lf 170432221462550) (lf 170432221462550)) (node (lf 51133398278171) (lf 1103509462390210586) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056411) (lf 999917875270238240) (lf 2056411) (lf 2056411))) (node (node (lf 86322065875085) (lf 128652189614186) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 8486511185782886891584) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1130517867491098672) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 7453340386469849055280) (lf 3293467) (lf 3293467))) (node (node (lf 15235080355) (lf 1026906485403975708) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 14228111444) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 5682272791614206427148) (lf 57731273498697) (lf 57731273498697)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 2751782947) (lf 864793387331960872) (lf 2751782947) (lf 2751782947)) (node (lf 129207314800843) (lf 126452293746774) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030211084387) (lf 972867688861040652) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1130500272888872972) (lf 14295916739) (lf 14295916739)) (node (lf 2056419) (lf 828753600967917590) (lf 2056419) (lf 2056419))) (node (node (lf 1777813) (lf 13422362631) (lf 1777813) (lf 1777813)) (node (lf 69823350956091) (lf 981886979388653626) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869853) (lf 1130500274499485732) (lf 6241869853) (lf 6241869853)) (node (lf 17248821441) (lf 8191237164420267802660) (lf 17248821441) (lf 17248821441))) (node (node (lf 12819112095) (lf 8486276978811053899804) (lf 12819112095) (lf 12819112095)) (node (lf 15369543875) (lf 13422477384) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264549) (lf 138004682702958) (lf 57731139264549) (lf 57731139264549)) (node (lf 3195179) (lf 1071965575314260038) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 13422362664) (lf 1400875) (lf 1400875)) (node (lf 129756332327052) (lf 1026940570264436826) (lf 129756332327052) (lf 129756332327052)) (node (lf 129207851638955) (lf 855785093665898508) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 10470121500) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 11543429164) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 1130491477466808342) (lf 117112149942421) (lf 117112149942421)) (node (lf 8523800663) (lf 6493992588950267789338) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008792731) (lf 128649974693899) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 125356808634426) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 101166210834470) (lf 123710025195679) (lf 123710025195679)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 87046201075363972919820304) (lf 105563585773596) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687899719) (lf 1035944469373567060) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229092) (lf 1103503967784779846) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522869) (lf 972891881472655422) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646725) (lf 3195245) (lf 1646725) (lf 1646725)) (node (lf 8633913991695816810634) (lf 1026943867054456872) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893198023) (lf 126458870415456) (lf 13893198023) (lf 13893198023)) (node (lf 1941677) (lf 1071975467966119948) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 981879282806915083) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 8486529189186280128556) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1130534358420930582) (lf 136903762026697) (lf 136903762026697)) (node (lf 136904835801273) (lf 972868789714862112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 18143888236557) (lf 123153758814219) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 8486457142587358347328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 141302345490649) (lf 1130514568553513002) (lf 141302345490649) (lf 141302345490649)) (node (lf 3227925) (lf 7010555475006696325162) (lf 3227925) (lf 3227925))) (node (node (lf 8265006124671624773776) (lf 119857237147676) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535120453701) (lf 8486529211176512684116) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 134705745428584) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506497) (lf 8781695123058330501190) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9887652997286160605194) (lf 3473785) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 97318390292621) (lf 7822257251347178405932) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573321) (lf 1117018060370149476) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007735) (lf 8560036929110215540756) (lf 1007735) (lf 1007735))) (node (node (lf 117108525670533) (lf 1035930178205564986) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 864793388808405050) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130493677161185312) (lf 50033349713947) (lf 50033349713947)) (node (lf 893021) (lf 8560036937906308562980) (lf 893021) (lf 893021))) (node (node (lf 87971467575436) (lf 1032203) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 1008911878103760960) (lf 14161600707) (lf 14161600707)) (node (lf 6778806307) (lf 1130534360165761072) (lf 6778806307) (lf 6778806307)) (node (lf 3473693) (lf 972885283463266352) (lf 3473693) (lf 3473693))) (node (node (lf 1351717) (lf 128653330300956) (lf 1351717) (lf 1351717)) (node (lf 15638077641) (lf 1035947767908483158) (lf 15638077641) (lf 15638077641)) (node (lf 57731273269289) (lf 8781325796003048243212) (lf 57731273269289) (lf 57731273269289)) (lf 3293515)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 11678310562) (lf 1053944574500093992) (lf 11678310562) (lf 11678310562)) (node (lf 14027415693) (lf 16643981398) (lf 14027415693) (lf 14027415693)) (node (lf 59930564976683) (lf 972868788372684812) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433759) (lf 774704900767711243) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 1130517865075179532) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 1044936278686892054) (lf 1859763) (lf 1859763))) (node (node (lf 14564139169) (lf 981901273039798283) (lf 14564139169) (lf 14564139169)) (node (lf 8523341883) (lf 1053944574500323386) (lf 8523341883) (lf 8523341883)) (node (lf 12839366271999406669852) (lf 1130507971080994852) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3195139) (lf 999917875538673700) (lf 3195139) (lf 3195139))) (node (node (lf 14966579355) (lf 7084387479601361141788) (lf 14966579355) (lf 14966579355)) (node (lf 13490495621) (lf 123158724870216) (lf 13490495621) (lf 13490495621)) (node (lf 59930430971973) (lf 134704671473726) (lf 59930430971973) (lf 59930430971973)) (node (lf 3391789) (lf 1044949475108126800) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1351813) (lf 3506533) (lf 1351813) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 1035944469373550632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 128657491050586) (lf 6376005711) (lf 6376005711)) (node (lf 9224435015574619766954) (lf 7453340366678639755276) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1450129) (lf 5771689991) (lf 1450129) (lf 1450129)) (node (lf 11215841098488869093392) (lf 8412697176895033917484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9002984002601856041108) (lf 1130500273559961622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974935) (lf 6494019610548032061466) (lf 974935) (lf 974935))) (node (node (lf 120409073885339) (lf 1053962166686400519) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926222913568) (lf 126456320278586) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 1130514568285077542) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 8191210143922015158310) (lf 3195149) (lf 3195149))) (node (node (lf 123705863954589) (lf 8265096193911231774748) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 116556688965716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1130517869235929162) (lf 61029942616135) (lf 61029942616135)) (node (lf 3473719) (lf 972886384317087812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 123153758814248) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 1053965466563592288) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324303) (lf 6051225691885624573972) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 11543085063) (lf 1220629) (lf 1220629)) (node (lf 20669825044) (lf 1026915281496997932) (lf 20669825044) (lf 20669825044)) (node (lf 15101272265) (lf 1130496975293464602) (lf 15101272265) (lf 15101272265)) (node (lf 9187586568371679461560) (lf 936849888300892192) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888187405) (lf 15435874315) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 981890277923536960) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441489) (lf 1103509463463952426) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227927) (lf 8781505956480817807402) (lf 3227927) (lf 3227927))) (node (node (lf 6644080675) (lf 8486511165991677591580) (lf 6644080675) (lf 6644080675)) (node (lf 1477237857751474246) (lf 1026937271729553492) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 9076870068535266394310) (lf 1130531064717836382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 1044953874765250640) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11611021453) (lf 3219847) (lf 11611021453) (lf 11611021453)) (node (lf 1062946280693907620) (lf 8633913990591875072044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322158224) (lf 15436071014) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007699) (lf 936849887495585812) (lf 1007699) (lf 1007699))) (node (node (lf 5838725143) (lf 12483387450) (lf 5838725143) (lf 5838725143)) (node (lf 1414197357163397146) (lf 8486367067296275890234) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 104576584816600607743361050) (lf 134702523744288) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105589) (lf 8560054952304818077732) (lf 2105589) (lf 2105589))) (node (node (lf 2214846491) (lf 954848888546983964) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1026926276613275712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 134703463465030) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 1071975470382039088) (lf 3211553) (lf 3211553))) (node (node (lf 55528357437477) (lf 10470015004) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 119855223881814) (lf 58829979639883) (lf 58829979639883)) (node (lf 66527500509225) (lf 6493947545257412608012) (lf 66527500509225) (lf 66527500509225)) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 954868679756480552) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906513093) (lf 8486511200076538052698) (lf 15906513093) (lf 15906513093)) (node (lf 58830516477995) (lf 7453250294686092181516) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 954848892238331932) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 116559775957036) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 1130488178797658132) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007269) (lf 972891878788300822) (lf 2007269) (lf 2007269))) (node (node (lf 32437673631771) (lf 1053958870366240852) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405487) (lf 8634058113476532584506) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 134704671260708) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260675) (lf 828759099599880230) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 102265050841116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295801989) (lf 1026930674659786824) (lf 14295801989) (lf 14295801989)) (node (lf 13134568226422340206660) (lf 1130531062570352702) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211569) (lf 1044957171689521246) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 119852807929896) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731147) (lf 14630764634) (lf 7449731147) (lf 7449731147)) (node (lf 7315742765) (lf 972886380558991372) (lf 7315742765) (lf 7315742765))) (node (node (lf 14027202705) (lf 128652189450280) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 9150566939844758159404) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 1130512368188047382) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161192) (lf 972874286870429722) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 14630871130) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 1053944575842664506) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690051105) (lf 1130525563401519142) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326221) (lf 8191246172719034187814) (lf 3326221) (lf 3326221))) (node (node (lf 12953329821) (lf 954848891365916700) (lf 12953329821) (lf 12953329821)) (node (lf 127007083520195) (lf 119860995244116) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 1071975471724216388) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 59926403964941) (lf 1117018059967332392) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412361) (lf 8634112179761805312100) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994831) (lf 6051252713483388846100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704425477) (lf 94567329153068) (lf 5704425477) (lf 5704425477)) (node (lf 7986470935) (lf 128654404042796) (lf 7986470935) (lf 7986470935)) (node (lf 1794139) (lf 1130512368456482842) (lf 1794139) (lf 1794139)) (node (lf 1007723) (lf 972885282389524512) (lf 1007723) (lf 1007723))) (node (node (lf 10478164980977407000588) (lf 15704342535) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5570617411) (lf 8265123235300205346880) (lf 5570617411) (lf 5570617411)) (node (lf 1013431976446263456) (lf 1130507971886301232) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3162395) (lf 936849889374634032) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 128657088397396) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266164902) (lf 6051198665889813790732) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975))) (node (node (node (lf 11611119757) (lf 3441021) (lf 11611119757) (lf 11611119757)) (node (lf 1433647) (lf 864785692227010604) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 16644030584) (lf 5704933443) (lf 5704933443)) (node (lf 2056437) (lf 972886381095862292) (lf 2056437) (lf 2056437))) (node (node (lf 12416376981) (lf 981890277923356683) (lf 12416376981) (lf 12416376981)) (node (lf 102816351084699) (lf 864793391492759610) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 1130517866417356832) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227967) (lf 8560081973902582349860) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 2080595991) (lf 1053928081825529884) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 128655746220096) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772475619) (lf 16443441336) (lf 15772475619) (lf 15772475619)) (node (lf 3227941) (lf 999903583229689918) (lf 3227941) (lf 3227941))) (node (node (lf 88255274378863047984037892) (lf 94563771711528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694858) (lf 1117015860944044118) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136904835899593) (lf 8191048000041778364428) (lf 136904835899593) (lf 136904835899593)) (lf 3375445))))) (node (node (node (node (node (lf 548883) (lf 3359063) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 11543085096) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698504387) (lf 125352782102614) (lf 14698504387) (lf 14698504387)) (node (lf 136355080093896) (lf 972865489837752332) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8633941012189639344172) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1130493675819008012) (lf 6107586627) (lf 6107586627)) (node (lf 2023651) (lf 828747003898052630) (lf 2023651) (lf 2023651))) (node (node (lf 12416458901) (lf 1116998270033264704) (lf 12416458901) (lf 12416458901)) (node (lf 9224227823600260169882) (lf 8634031091878768312378) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1130494776941264932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 1044936279626416164) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 117111478853827) (lf 8412670170690432434248) (lf 117111478853827) (lf 117111478853827)) (node (lf 1876069) (lf 134705745166440) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 936857586492899398) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331929636) (lf 1053947873035026472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114362766885004) (lf 8634103167064992415834) (lf 114362766885004) (lf 114362766885004)) (node (lf 131407411962059) (lf 7010555458514021908492) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5436088337) (lf 1053928084040663068) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 1026915279752052780) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 1130525562193559572) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897477251082) (lf 116556688949259) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 123157785346106) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364418591) (lf 1130496976098770982) (lf 69825364418591) (lf 69825364418591)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 8412580074508629049372) (lf 53330676293649) (lf 53330676293649)) (node (lf 43435608825923) (lf 136352864600136) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108474425541) (lf 1130514570432561222) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424565) (lf 8191246185913173721150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3457387) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 1026940568519524392) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (node (lf 15906726061) (lf 972891878117212172) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 9329164328) (lf 1812127763) (lf 1812127763)) (node (lf 105564995960976) (lf 123156845821996) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709622493385) (lf 1130525562327777302) (lf 123709622493385) (lf 123709622493385)) (node (lf 141303956299961) (lf 8781650062872800903194) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 8043618172539877081226) (lf 1053965467436007520) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 141300197630113) (lf 900825487046672448) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600452128) (lf 138001058709546) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293455) (lf 8781650069469870669862) (lf 3293455) (lf 3293455))) (node (node (lf 15100813457) (lf 8412697168098940895260) (lf 15100813457) (lf 15100813457)) (node (lf 126457663258823) (lf 123159530176596) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805726957799) (lf 1103509466014089296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375425) (lf 1071975471858434118) (lf 3375425) (lf 3375425)))) (node (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532857727317475340) (lf 1032232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502259728) (lf 1053967665586847844) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407344681134) (lf 8560027921910960783380) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10537312389) (lf 1008908577555300359) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1116987274044571692) (lf 16711688377) (lf 16711688377)) (node (lf 51133398212635) (lf 1130531060154433562) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056379) (lf 1044953871544025120) (lf 2056379) (lf 2056379))) (node (node (lf 88521223348365) (lf 16643981319) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 8634085138372831739968) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 134704671359024) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 972881984928333872) (lf 3375389) (lf 3375389))) (node (node (lf 12013887651) (lf 8634112140179386712092) (lf 12013887651) (lf 12013887651)) (node (lf 15638012101) (lf 1117009264277127252) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 7010438364923710062604) (lf 57731273498665) (lf 57731273498665)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 954865381221548072) (lf 6912548903) (lf 6912548903)) (node (lf 129207314768067) (lf 15704342614) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030211084363) (lf 8560027917512914272268) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 8633977040986658373676) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 134702523580428) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 972874286601994262) (lf 2056403) (lf 2056403))) (node (node (lf 14564139157) (lf 13422362635) (lf 14564139157) (lf 14564139157)) (node (lf 4362592303) (lf 1008908577555529786) (lf 4362592303) (lf 4362592303)) (node (lf 6510321749) (lf 134702523777060) (lf 6510321749) (lf 6510321749)) (node (lf 141303889002688) (lf 972886382169604132) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14966595743) (lf 8633850931400998748188) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 8412697192288196706376) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162520133) (lf 1130512370872401982) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244331) (lf 118760813297738) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 981901273039798312) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 8634112174264247173210) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234498250) (lf 936849886958714892) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 11879456909) (lf 1116978478823964700) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 1116987273641639980) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 1130493676490096662) (lf 119311307415701) (lf 119311307415701)) (node (lf 1040503) (lf 972867689800564762) (lf 1040503) (lf 1040503))) (node (node (lf 120407194837147) (lf 704523) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 9150611983537613340730) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373646) (lf 138001058676774) (lf 123160269373646) (lf 123160269373646)) (node (lf 3547567) (lf 1044936279760633894) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 864776898818342940) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687883331) (lf 1053958868151484500) (lf 56630687883331) (lf 56630687883331)) (node (lf 9003074083391570215076) (lf 1130525565549002822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359031) (lf 999917877283504190) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646737) (lf 3285391) (lf 1646737) (lf 1646737)) (node (lf 8633913990596238000266) (lf 1053965465221333032) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966972619) (lf 1035951068054077536) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 8781650055176219508748) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 10403111059) (lf 10403111059)) (node (lf 102266595197074) (lf 8634103141776224976940) (lf 102266595197074) (lf 102266595197074)) (node (lf 14564368585) (lf 1130491477735243802) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302812360920) (lf 972874287273082912) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 51129505521691) (lf 15301640199) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231053472) (lf 116561118134336) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 141302345490641) (lf 1130517867088445482) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277077) (lf 8560081977201117233194) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 9150566931048665137180) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 8634103163766457532500) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805324288167) (lf 134706148081774) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522881) (lf 972891882277961802) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119232770189) (lf 8043618180232095678508) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206729) (lf 128658296356966) (lf 15101206729) (lf 15101206729)) (node (lf 974947) (lf 8781397857995132813332) (lf 974947) (lf 974947))) (node (node (lf 954848892909928580) (lf 1053944574500093959) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414197357364863018) (lf 8043645209526441345082) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 104576584825608357357961290) (lf 1130494776672829472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 208915397443676) (lf 8781397866791225835556) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 86321998758028) (lf 1138814) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 8486529200181396406336) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323)) (node (lf 3490077) (lf 972886382974910512) (lf 3490077) (lf 3490077))) (node (node (lf 2751766563) (lf 9150638988642703196188) (lf 2751766563) (lf 2751766563)) (node (lf 15638143177) (lf 1053962166686400598) (lf 15638143177) (lf 15638143177)) (node (lf 66527500738633) (lf 6051225687487578062860) (lf 66527500738633) (lf 66527500738633)) (lf 3342667)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 12482723880) (lf 126455515504802) (lf 126455515504802)) (node (lf 15906463941) (lf 1032278) (lf 15906463941) (lf 15906463941)) (node (lf 61030076801099) (lf 8191102043237306908684) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695903) (lf 837755296490422283) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 134704671064076) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 972881983183503382) (lf 1728691) (lf 1728691))) (node (node (lf 1777849) (lf 1008922874092453972) (lf 1777849) (lf 1777849)) (node (lf 69823216705583) (lf 12482953274) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 1071975469576732708) (lf 3219847) (lf 3219847))) (node (node (lf 12819095703) (lf 8043618171436002656284) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 8486529204579442917448) (lf 125908377215173) (lf 125908377215173)) (node (lf 59930430971941) (lf 138003206357054) (lf 59930430971941) (lf 59930430971941)) (node (lf 3457325) (lf 122060287705182) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3539301) (lf 1613957) (lf 1613957)) (node (lf 90068884532267569981440010) (lf 1053958868151468072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 9150639022727563657306) (lf 7449747535) (lf 7449747535)) (node (lf 9224444022773874507946) (lf 8191210129628363997196) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1712273) (lf 119852807553035) (lf 1712273) (lf 1712273)) (node (lf 11215908654132681342992) (lf 8486484153190006341676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 134702523662358) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 828755800259641370) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008776339) (lf 1053962166686400523) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691389105) (lf 1035930177333149754) (lf 106115691389105) (lf 106115691389105)) (node (lf 123160269275294) (lf 1130517866820010022) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244301) (lf 8560145025396877279270) (lf 3244301) (lf 3244301))) (node (node (lf 12953329823) (lf 8412670146501176623132) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821735768226848774) (lf 8265123246295321624660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 138003206455370) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522871) (lf 972891881875308612) (lf 3522871) (lf 3522871)))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 1035953265466703912) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 6125012668180596998164) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946329107) (lf 11543085067) (lf 1946329107) (lf 1946329107)) (node (lf 20669825044) (lf 8634112148975479734316) (lf 20669825044) (lf 20669825044)) (node (lf 16711950553) (lf 1130500273828397082) (lf 16711950553) (lf 16711950553)) (node (lf 9445854496202495295672) (lf 118759605141536) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 51129505521685) (lf 15436177510) (lf 51129505521685) (lf 51129505521685)) (node (lf 5033730115) (lf 1008911876090413120) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 1130534359763107882) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277079) (lf 972891880130478122) (lf 3277079) (lf 3277079))) (node (node (lf 2886000675) (lf 8634085118581622439964) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 8634112170965712289876) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870068535266394278) (lf 1130534363252768862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 1071975472529522768) (lf 3227973) (lf 3227973)))) (node (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 102266124582956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 136355146301546) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 118759605043220) (lf 811091) (lf 811091))) (node (node (lf 10256777031044682629126) (lf 1116994971498381370) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 8633941019886220738618) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825607806998102042) (lf 1130507970812559392) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105581) (lf 828759099465662500) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 981870486713860124) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 8634112159970596012096) (lf 1613893) (lf 1613893)) (node (lf 15772459235) (lf 138002266783818) (lf 15772459235) (lf 15772459235)) (node (lf 3244321) (lf 891817192172601406) (lf 3244321) (lf 3244321))) (node (node (lf 6778331173) (lf 1116978477951549468) (lf 6778331173) (lf 6778331173)) (node (lf 58829979607107) (lf 1026943867054456918) (lf 58829979607107) (lf 58829979607107)) (node (lf 136904835916005) (lf 828747003226963980) (lf 136904835916005) (lf 136904835916005)) (lf 3260753)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 981890277923356712) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027366541) (lf 8634085152666482901082) (lf 14027366541) (lf 14027366541)) (node (lf 109412288176133265261609034) (lf 8191120057635816423436) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 85771235803164) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 1130491477332590612) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007253) (lf 1044953870872936470) (lf 2007253) (lf 2007253))) (node (node (lf 50031738724379) (lf 14227767303) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405471) (lf 119859250413626) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825498701903) (lf 1103503965503078436) (lf 69825498701903) (lf 69825498701903)) (node (lf 3285391) (lf 972874287675736102) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 837755301054070812) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 126457259802696) (lf 15369543813) (lf 15369543813)) (node (lf 13134568226422340206628) (lf 1130534361105285182) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3244337) (lf 1071978769453793374) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 125351037157416) (lf 129204227498147) (lf 129204227498147)) (node (lf 6375989319) (lf 1117012562812010586) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 8191246158425383026700) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 327687) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 981879285223211052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 1130514567211335702) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716307161192) (lf 855785094605422618) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6862900449933387776138) (lf 1117012563684425818) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 141300197744817) (lf 136351925076026) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332689952801) (lf 1103509463195516966) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162383) (lf 972891879862042662) (lf 3162383) (lf 3162383))) (node (node (lf 15100813469) (lf 1026906483659030556) (lf 15100813469) (lf 15100813469)) (node (lf 127007486189767) (lf 9150566961834990714964) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 134704671621200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473723) (lf 8781650085962545086532) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 125352782102568) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 126459138850916) (lf 53331750363153) (lf 53331750363153)) (node (lf 131407411994799) (lf 6272613642368306118676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10182981046450943836164) (lf 900822184887795723) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 170428463366166) (lf 9150638997438796218412) (lf 170428463366166) (lf 170428463366166)) (node (lf 52233044189267) (lf 1130514567479771162) (lf 52233044189267) (lf 52233044189267)) (node (lf 1007707) (lf 972886381901168672) (lf 1007707) (lf 1007707))) (node (node (lf 10478164982626875768844) (lf 15704342539) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6644359235) (lf 119859653066816) (lf 6644359235) (lf 6644359235)) (node (lf 1153045214564909216) (lf 1130511270421233712) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195163) (lf 118759605272624) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 8634103132980131954716) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 9150639019429028773972) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 6272559594774731063308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663))) (node (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 8043645201829859950636) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 1130484879725854732) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 972891878654083092) (lf 2007267) (lf 2007267))) (node (node (lf 1319063) (lf 1008911876090232843) (lf 1319063) (lf 1319063)) (node (lf 1126004372998078634) (lf 8633977048683239768122) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 120410684874907) (lf 134704671227936) (lf 120410684874907) (lf 120410684874907)) (node (lf 69826438225983) (lf 855785095276511268) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 10469310492) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 1053947874377547840) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007363) (lf 14497022075) (lf 15504007363) (lf 15504007363)) (node (lf 3162407) (lf 1044939579503476798) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 981879282806915112) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 123153758814294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425608) (lf 8781343810401557757964) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p36456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad2883c047009234ca882c1d70425440e1ad84bf077144063728538a1fb427414e801b04a1435637286e3087a11046b190411ac1431e02f90c68e3f41046d742099ba21c7c10490d4a1f71b9c0c6832aa1f300d48114d0d815210dc15b479d90ea1e72643c0630e2f111404d4209a1d2082415086e70dca1b8c86c832b042a023c04b81730336064c00f81cf03b205b420890f90e2e33cc66b8c8d1a1a35146b58d63029a13ac12c89888e2f011485e90fb21fa1c5c12a8257190d43f61428cfb1926337c6dd80a5029a110c86b50fb82da1b946458d0919aa33c46a68d5304be05342758988a1f3065c047820921f232ca38fc2a121661c7a86ac6f10dce43540c68351064543d64318754a1e71b8c5c18b7d0ca22de23d0c75510c61d0a15bc0850e8e0adc391c7230f4142f602b805919a9059e02e816721791d464398750a1af011486b471f8e3e439615082148e3f1bcc150805d21e609d46e886e50dc6004400d801f0f0a4354044809702e6066c0c6807f082205ac0a4871f032e43d238fc01b0f0a073c37982a121e609d402c828b21f6011438f90fd19ae35ac6b180c7088613ac30d83fd21ca049287fc84f0ec543f612a8717021635da38bc28b00b21b94371843d0c362ae411a878d0e2e1d0404280a5199e13ac681471f9a1a33446768d211a2e031c052871ea1ab0a8486a50fb8de60a8487982750dce0cac87cc01b0f0a007c37286e3012e066c0cb8411196a32bc6558cbf198e095430d84eb157143d687a8cb2a1ef1b8c53150f599e2351466a8d531a9a02941428057018e1c7e22184eb0e3d43ce37386e303c20942878c16321bd43be2fc8206a1db21d43af50e98de61b9c371827704f6018414e90e8a1d709ec874c1db04a11f6643987d8a1cf1d7c3f5c8750e811c7e092875f0ec61c5c38f87410fd6021400183f8867b06343738297067a0c9a872c763109e1faa871c77303551dfe3bf88730ee543860d490c3810a430c3b950df8dce1b9486ec05f028542fe85f814d00ba326a86dc6f10dce0c8c195829706a14366373818d06720c9a86bc0c7010a1cfc3a087430e261c5c38d87730ebe1d540d581250a3203da86ac6e706551e160c9909c8eaf1d5c4278784a1a7221c42b42098dce1b8c0308208a1a3029c6e4502f80c640ba867c889108721ec42147878f0e02143918746a18f1b9c37290c684130a741264205840a004410450cd8dce432e19c8322a193017c863c0cf028d0ace15990c5810a1e6c861c8730e7d430637286e301520acc3cd87130e7e02142188433217142fe0a4814b029a32a464d90bd807201fa85dc6e50dc610fc21d90b99b6641046de4dd19b1a045c6e850b78112022c19550b5854242ce0ec8214a163076410b50af8de61a3433e8035006e16ba856cfe70d7942ae1b183c4a153004c00f8202a14f00dc80650a581560142851c6ab0e061cc64428731214321dc377509f816a0b0a84ec6e70dca3fa602f8146864b1a8c7f44323864a025419147b78d3e0e44258472f8e5e1eda394c2f10f721eec39887290f4621943d882d10d7e08841705077a0ee1ee20f2c1e303ca1a6284dc69b099a17ec367472d8e5a21ba84cc0730859425e351907aa0db41b43dc509590ce424e43d87a48e5721a439587cb066142461548330a11f1c4c3f88462a11b1ac41d684c2a117026429b508983be00823e3c7310f8d421e3578704a10b0ccc17190838f8e1ebe44387aea103150c3ff887b104541fe0d28332a0fb03a40b5507b8db61c123d3c7a706661cac3e55079910a41de44387a2a0eb0b4c819c6ef20661e9a839c20f05c1216e42d8678900321ac400480f901e221c3b35071902a20a43e0506f910e203a836c88710c941ae0e28562a0d31cac3d982e2a0cf19e4409886b10b5419626187fd100f221c40350638dce0c0418182cb0495418643587a6a0bf01cc0e1816ca0bb070482dc07302d94166346867f0df5415e14d824aa0ab19241cd8424a0a719142058424a0a31af4827c543209b21a44358824a0971a7425850498d5e0c4c170504788f21282822c1dd03b60c12821c301060a01840ed829d04954106031844d06d6104236bc7090dad40fe15a877f10e61e6a182c6e7060940f64278756a077066407c50398126008281bc5a5206b1bbc418903390d621f20efc1dd03be1a62818c44d078140be2278410a05b115c04d502b819a1252814c70b0dad409e35b86d4a04b10c4232502387da0142810c69b0dad407e2a8901d889211d280dc6e30dce2cf280cc6090c061adc36986f10d31405e05a8050a02b0f9c028501390e61fc2808c2990cd115662ac86fa8a9f153c37d500f889211d404485348a670d8c1e1452f8a66025c2975005888e4012806c0b707c60142805c18f0aa2112429a5009888e0f741e15007888e0f741e0500587ba11d2801c6ef066221e443d87c8a00321f439587a705a13ffe34786810df53ff62778ffb8dde203c7fcc88710ed3fde14f824c9feb07841244ff38d7e167c7f8c867105f21ec4174fef8d1e1a047f6c64d0df5148e36f852309ee10f43804feb8a1213c27f4c6bf0e063f9e4328fe5910e22127f1c0d302813f8635486c09fbf123424780209f6318f45314fa78dc20c2c1774f359f623e9c2de8f34843b078414d821c9fbb142436f8519090213ba7edc20f044d) (ReplayFast.packedGroup 6 0x1f5a8c8c1db04ed1f7e3e287dea31f017437186e704da09328c6c2990ccd446688c8084a31700ec137918983b6080a8c3c875230b1d0404250e785da02148738122a027021423390130e7d460e6a282ed1ab91e9603087a4a303413419a426b8dc61b9c030826b049d45fe1768232a2fb1424240851909e145ee28c8c48a2cf02548b3517980b208ca478c8f10109050e02f86e50dce0a5415f8089015e050c8bbd09d019605c28bac2ad066945ce02f86e50dce003c01f803b028a051c0c48170a2e30ab45be516f861a0cc23d2c6e30dce1e928b6c1850306425c178916b911245a643d87ba8f23213c3c8516781120b1a236c6e50de214bc29c846d0ac5459605c82c6a2c71fe43e2873ca2c3111c1b183c0a2bf1e4c40f873aa2b70a54163512180ba02bc1389120a2b306f40b551458392158a826c8690f951e960f0829b04a102fe05f904d0f49450613882c2a1ef0a5410a50e98d7e430e377886710f621e2826c3150dc631e280dc7a90f1321543c44c9d80fa05c258ac00f006205c40a24b07a18606b2478c84f0e892046378810502160d323d2c6e30dce406c35788f10dca2c7405f915122a60c2436c87a5193a0b9c59d8b15160e11ec28586c110ce21ec40890e909e12c5680d86e50dc61b9c58e867d0db21a3c25984cb162a1b0459284810a42219c3948fea993b1b9437886e719b245641a647a58dc61b9c05f88f122a2454c18486e50de21e9459d82e719b245141a647a5a0361abc360886710f61e9457fc0d505a51cb639688028e0b0a54859433da09a151205fd0f70e0a02fc6cb86e50dce1b8c6b88b1d20360cf4592851b0a5e366219ec6e30dce135c26a82e916762bfc2fa8c9c8673087c68a40bf8e0a1b9c87b832322be0ce40c9832b05420a5c05f833d1a5e356c10f8d12817f1b9c38286e3064643dc8af833903260cac14b82a505421a3434280bf041e2ccc2eb85e1193b1b9437186e7163a406c173915b16750ce637286e30dce2c7480d867d0d1e336464e833902d6266c06d8b070966132c8a08b24a2bf327c0858cd8a2b7436c4328887110a425c874c5211629436e35186be8e0b1b6438281ed22590cf686d8cd9031a0cf43c290f10036003c8748202a1b7436c0c98cd8a29f017c37286e7028e050c00d800f0196453c1015159831206f40a1514f84e205c205fc0bf1a511ee6444872990f62042382d14f0d5e43dc36c872905e21ee43de87c3110e21ac3e887a30f66224416882e103ee083c8ad91590e09456e36c90870cfa1a34379915f22b61b943718c2f0a4230228afc6e50dc6309c2908c02a2b717dc2d647298d5e43dc36c8728a29f43dc36c86e3229e31ec3548728a29f1b8c8a78b7f21ee1b6437382f10f72221c3d182e71ae233640c9832b05420a5c697915b1ab5453e3718c790db20bc43de886b0f661ee444387a321ee453c8aed04922b7087c16851598dc631ec3728c370a4230428abc6a90d7e0b84111833090d321ac43447478e8e02128a0c52f22811ffe43d87fea2ab09446a44dd58dca1b8c373901b163a2cec5928b2b1666146c2f18dd4a2a30cb48a883132035454e37186e715ee4546371830b062a2dfa8a7d13d0f8f0cc43e387b8a29b1ab428e8704a297364421e8d9ea28f017c37186e7228d45260c9832aa28f093c126801b012a42728a2c1890196051a800d0010ddd450e0c490f0a283146c67150c78322431a89fc05f0dca1b9c0658165028944f618a82f082cf02b40b3513b8896199a89cc887110a425a89bc2f10f72221c43286bea26b335430d8cdea2671b8c898c4570ccd44a6225809aa1fb432c19541978dce065c19550fb8156445a86cc6e30ccd327e065878498ff327c86c8c7f0296320a86cc155029a327264fcc9f199e054464250cd8dc6198a865c0970ccd429621786668f3705cc678817502ee33548638cb28eab08d438dc0850fd61e32389c03121490ae64318782817f040410487130572374437286e3196202fc0b9817702fa33bc66990d900be42748788099053a00748748c891a4e104412b8d350c362b72389c6e70dc6014c02b805919a6349c0c990fc857302940888cee817f0ae41048cb1008a374489482850dce021439f87430e261c6c3b987550f36349c05f90cb19dd02fe05f80450dce1b9437180f706460cb40d7853b0a5e34f425f85190a3a34cc61c90410c3634d23cdc6e70dc6018414e824d04a243a400881db1a0e08946a080ab00a20fbc69d42b9841232c40228dd122520a1437386e30572349c030829d049a094487d8253003633bc3c280a502ee334c02b90c48573082465880451ba244a414286e700b2433467780a502ee021439f87130f360c8c19682b8a2531b94371843d088234d48208d32817f02fc0639128a25f02a4042512d85a241dc178512b910e1ee2894c78519a5449e04b832aa24b0b44891d0950d7d1e763c6879d0569369e69a85bd1b4d1cd643a8734a18b431415a4ff98cf21bbc7fc88568e631cc438250d39b5244746e2482d8cf2434c4165121807601fa3c0c059008e075c88282350f0221d43c6511f808e441288ec4532201446e0ba814d010a01a488cc73f10e61cca88bc05d006201fa88ac0ff222703ec0b55111806200cc0b7510f887a11046d347278fbe02143938748a21b02141da87432217218c3ee51098e46)) (q (ReplayFast.packedGroup 6 0x1b9c21e861b11de2c7427591c91a0621d43a08085013e029c64c90d307ba493285cc2ed223a0e9437286e71a0a42e48fa83dd222a49344cb814d193547d66eb86f1241936ce07f86850d1a177c37186e71b6636446988d8f1ba2487c2de861b1666047c88989e69b671b941768db31b7a47a437f92409b671b9429c8b1b85da1b8c3738b1b0c362cf437f91f496371a1434685df016a1bc46d98dd709d62c6c857920d8ac2495c6e44ca981fe32a485fc1011aed32a634292490d1a42f46a88ddb223a177c2248517246a1b8c3738ca91a62363c6e885bd0c3630bc599811f222a279a654c2ed195247cc8694ca985da1a1434685df220e10bc37186e71952186c8e48b3310ea1d0404280a719de16f467c4ca9885e02346a18d0503ae029c042874110ea1d7c3c6823304a642fc09180c301f632a26edcddb074a111c9068d911b7636f417686ff23cd48363788561085e48d49068d991a7a375c6818dc5008e461e05391872391483637286e309d6483492b8cf71ba214fc30d8c1ea4af1b9437382ed245e2c6429f8d049bb7023434686850bbe116422d90af1bb636446dd8dbd05da1bfc8f44ddb9bb636646eb82ed24ab186c8fa4ddb8d0a1a342ef84eb241a2c6c617861b1ba12c6e37286e705da48bc58d8d430b72376a857c3ed0c0642bc028524981fe49248c6525389d6489a91ccd93014e33da270cd570d1a1a146a585df24721382926c031202d35460818d50a46b48d414482871a6148d691a8d48a493492492652519aee493e2758d84a49b0234925c299058d4926378810106991d3e427874ea48f115c8c65245852e0caa921c42f0872469c6c752418a7236ea91fc32f035148ee91d8ccca383358c6a2861b1ad946ae8d591c11a8948f630d8d4ea477186c65952399aae16f4693523780ba018c2145235851a349a918d231013548ce0a3801b21ed48c605780b902e146c6225918c99c7060c0c38cc7218e338a617cd311ba21b9434686850dc6177c6c785bd185d429637190a4a35f46c48d7522d865e46ba30cc6e50dc6186286ad0d51ad9474e21791d2a457026419552298dca1b8c61e8c350ca230c2907d20f1ba148369069229245648b4918922f237d48c66c984471b1d48be37286e705da1bfc590522da45237242238db2a457353c2238d4aa453112c22a8da8a37f1b9437186e71b5e354c6eb904105da46fc6dd50138a2e08c480943ff86b60ffa913c6e50dce2c8458c851d161948961ad83f8a44705fc0c08d988463116c378819f0a7e1584118431799ee0a2467842318dca1b8c3738b19184a307c11883171a91488629f8c20a3731b943718061237224e290fcdd11a621b943468685074a177c2de8c30a43b21d43f3521b80c20a4c04d52199a4e463c64452178fb621d43f383f8a42b32448c78d48a427463c21447a1810a1e8407b52118dca1b8c208c0630821483e142828f1a51483622484531b51482e14a809aa3e736d46e4861b23e5325664a918f1a9d47263af878d0fce47228f9c3a50d1a1a1437186e723e634da8d3c2a3234d4636371918ca40f1b8c90350d9852a4362904c08d01320b0a8e4c17f00ae4722903c2a30ccd481622484571b91480e04c8538a403112429c51ff85060a3469451fd8dca47ee22b8538a3f316d459951f78dc61b9c59c51f59a7a375c34686850dc61b9c6d791f38bbe47c62de8b32a31f0a4c8c751ef8c2e3fe28f6c6b51ff1423e042908f0e7d47ae04682c6a3d336f434686850dce177c6d38b36a3cf36d437886e70ac233ec29f8b28a3cb02143a188630fba0ed48f1c5b30cc5470e12b91c2a3c31bcc21451df854a199a8eec6e700c21b8c14f8251003e1b942288410a3b7112c8e9c6e31b3f0a7c3334bef8dca1b8c6cc8cbb1b3e364c64884bf082a474c5f74129997a352c6c780c705da04a23a4c7490109476666384eb197d42e66eb84eb2171475e4318718a3a346948e851c987ee472285cc6e50dc642e28eac6e50dc6363c6cc904109d636428e9c61b1b2147466a4828b1b3d468e8d18d52a39f022404a82c2a26b02fc89a8ce887ff186c1ff51cd861606a24e8c6e50dfe13ac4e851a585124692809c53f2025472e8db8d99031a340a8e4c61b07f5469e37191a687ef0a241768007001204a41fb823685bb0b747fc510fa21e36cc21c8dbca38f36640cc8cbaa38b1cfc04251c3865e0bb453551c1a3560a0c6a4471f8e3e0a3c1488d308e3f350c1468d9e8c331c7c6dd44e18dca35246a686ff09d630ca1fec05708860b6c6c884eb0c360ff216dc6e50db21b8c37386ff05da2c8459e84eb09d2138430c86111a6a0b6c7fc51bf8c362c723c3c787042546f666686e50d1a1a1437186e7046e2ccc3c685df10ea41043a08cbf087a02128d0c6e50dc610f422091a0a377025433351b98c3635228dbc18f033633da8dac87b10b219e28d9c3db08e946c637286e706160c4c59051af8dca1b9c5b0831515dd2bb62908aeca35b025c04a90d8a2ab025404786e30dce073c0eb9154a3570a2413f8d5ca353025c04a86e3087210f46d78dd7234f174c33551a58522355a8d1c53f08cd42ee22190baa34333ec8208cf8a33f10ec042519d9aba0b6465a519ba1ea1d828ccd15115ed1fae00580850fd61c528cbc81f0f2509ae0ed826aa32b14fc21a9012a3271fc423347d790c6) (q (ReplayFast.packedGroup 6 0x33bc1978aef09d647ec69e412781e2049c8fe8c80990710c48974c81808e47fc0bf91e119060bb40eb8c811b8a10c405980571ad602a4042874110ea1d7c3c6823304a6445c0b38149194e030c0914c839aa632062758b1b82220b6e378834b235d049e07891ff0dca1bc41a791e123f602ac023817f00ae09ac17681d713361d0443a875f0f1a08cc129911705b605240938123018e47624cdc71f1aca33f46e280a5233d1c7e21880850152029c67942db8156444c88b426b8de215843728d4519e2354c6a7818b865e0486275853f16b903c637186e70242023c04a817301e2336c66f8cd300b6011c14691ad226a33a4135918f049a10f46688c8304a6009c16d809f199e062c65540f1824205cc04a808f0d1a1a1437186e700ae03c44cd8d31008e4554640871f1ba2452c58d8d49242a09ac1288d15003e47542eb8d9d201216dc1108d9301461e1a58dc99b1902452c6e8871f024234c48aa8d9101e205cc044861b1636331c8db8ccb07ba483402380571922027c042874110ea1e340288235006a096468a4ccb824203c46408685012e022434686f323c200c488e84250bae0d8c1ec83c2998f067465ec1111ae12c6e044818b033246fa4cdc99b1a6a32fc85f899b990203c40908095011e1a3434286e30dce266c128801f197a2c6a659c09f22352c6e4cd918f23c1266e0908cc7031e32cc64080f101122c6c1ee920d1335330630d919893371b8c373816d1aa20bb4660861b22a2266c57b881118fd2c6e58d91e0997b47542eb9008996704840c58089012a1bc4080834d058d32be275922f23e932a637f853f184932068d68120985f045c599c5630a5d2c6e0c780890dca1bc4018852f00a2279e26a85628e2b14fc58c44e185da494a078c057024205cc04b9107231a443c38f84e11b2234c46e88d8f22aa0d6c2de80f11976031c4f3861b1a9248541358d15004e002c38a88750e821f6c0429103013e472a4f3c6851a62025c8c68dd11b1e16f434685df0dc61b9c6178b3309d6047c6cc89e71ae2063c4e4c10b02d503c66988097231a37446c785bd0d0a1a342ef86e501e2062c8e38cf709d630bc30d8d49242a463c0a6816d1391138609084e11a6a32fc04b918d1b7a369c342868d0bbe1b940c581991b761bfc8f48c3305da047c6a689eb231e05b2270c4e10242025c8c6871f0d0a1a342ef910f220e015c0b98089012a023c37186e71636331c0c78cc1196608b4135918f049a094412981cf190234cc6588cef2432341c1ad80c7029a009c04f800b1952019a640c2d9197a32b46578c81215e16f404f8ccb04421e1a659c6850d1a177c37186e7215e32cc6998d271a820bb430d91f8998f2c6c090819d217206dc8d74b1b82421bc40c5819902020d3492791ae89c31a140908097231a1a342ef84e11a6a36f46d38cbf1b6a1bc40c5819919f615846dd853f0dfe313a270c121012e463438f86850d1a177c887910700ae05cc58d84e1031e4784032918f198232cc8c3921899670b648de82ed196533066a182d91999138658d8121012e46343798cc72426138258dc121012e463438f910f220e015c378818b03322c6c270826b02020d348d784eb1a423714681918f19823262270c4e11aa5330605180272235048609080610526463c6608ddb23c1475605a8011223b0f840284ddb817a111c04d4cc182420184149918f0de633046d9842899831b9c09086e300c20a4c1288cc1016a026c22c801108d201426d9c0bd19c7112404d4cc18242463c37991b1085132a68eb873688db006c07c42dba23201aa090c68d0d0a1b8c37382db08da44d40bf92231b2234c46a48dd1223a186c2ef8d8f185e16f40908b3288db11b466d924719c511b6923922285b742f437282db195244d46d9846d198236446e880b50c3635c40888ddb0a7246fe1d286e50dc6475430c83dd00a200cc018911118fe272a6edc4531bb533068f882ed0dca1b8c3738cc1237e2c7491d861b242f0b646a151bf8dca14e485c4cc1874a114c6ed90b9237e46bc91783411b1911b66d98ca9226a1a1434686e30dce177c6608d911a62363c6e880b50b7a186c6178b3309d6047c6cc8d7113ce44440288117022211b2660c2db198247c669a8cbf85b232fa660cdb3195244d416d9235217a331c880844919812656189899499830bb466086850d1a177c37186e7237a350c30d91511a5e0d0457b51bd8dc61b9c16c8cbd199a48ec8f84cc185da443c8838cc11a86461e69b918719dd330688381d705b232f46568cc1199a48ec2de80a72379331e1768b1b198e13ac92a8dd69b670b6c6d9520d8062014288ac4ed09ce1bf4869c6170c1e3fe2654c2db1952336c6698cab85b232aa654c2db1b66434c22a91b105321bcc05a8ca8a1a742f43729107231a491c21790d31b2234c46c78d9919760d6c25f84eb147a083c90b83b8a1a7491c8d882ed222a434c663d1af0392331a88ac6f10ac2331c869d1d921720b6469a4cc7a44e34f416c8cc6a17313ac8ec82d91a7936ce6a48d519a4e0b646594ca98136017421442db81fe35449249135195236cc88e83a5246a1b9437182db1b2233dc8ea8dd10c3618641ee9115249a272c0a68c908c33366467b86e50de21b8c2b08d930a7e307a16dd11d074a44d485e90b921a60b6c30c50d385da44741d286e50dc6) (ReplayFast.packedGroup 6 0x175c91443f5816e1bcc37186e707da43e40288011006209ec12742db9b32374467b817500ae35740528d31008e0a048a580850e8221d43f383fd1a91049e6cc8cf70dca1bc46c9856124410486698812702410a9e01a8050824f115c37191bb2201048667b817500ae366421d84eb0242476c6ae80a5008e0a04042874310c61e0c6a480b70896357414080470dca1bcc37186e70cc22c7c61a85b3045e441455d8275044643e46ce412199ee05d402b8d5d014a011c1408d99087602143a2884f103a1cfc439881909d6193c37886e50db21b9c6c985610c3214fc58c8c250a521ab438188851112221c43d88770f76216417786150c3a1bbc33c814f08f21452056c12115da02b407886e502420a9c8058517033e47fc0bf80570db2329c1fa8655024e0b6c273898522a234bc6bd860f008e02a464186ef0e7e21e4439887b0fe2208c2a29024930b1b9c37ecaf9062a2e0a32ac1111ab513b637186e705da33021fac1111b190ade27684e71ff10ace22985de854f048457682a70242320465542a78de203c41a581278222048605680f123fe1bc41a78121024e34d46b18cfb008e0cbc05282a71b76066465f41278242025404786f101e20d3c05686e30dce32140cc8127049a06b413786fd04a646bc27384ed23fe05fc02b86d90caa0cbc052915307ea0acc30b860f056e0b7465842b7808e0ada159cd431a4a011c10f82b28cab467469441278de20d3c09386550dfb33bc16c8cac8cab0cbc8a983b9a476485c30d82d91a4d08ce37286e30dce2bbc57b84eb0c36375a090c6f101e20d3c05691ff02fe015c37281211a6a358c6de8cfb008e0cbc0528233054e36ec1dc8539085e1bf21dccd6319f6029402b86e50dc6324c0b681ad029a02644d789ab0a6a195429d8b06854f33ec6de817f00ae1b9437390bb0dfe02145b08afd0e7e047c4398773035108ce6b18cfb065e1bc41a786e71a9a062e1768af882431bc4078834f015a47fc0bf80570dca062c153812104660ee46778d050a72011c8d080610dc61b9c04c8449049a33f4129826f015233b410f90c4877347fc372832f077214e46a1868d0d0a114c2ef90f287730294197817f00ae1b941dc843d0a721bf602380610dc61b9c04c8449049a094c1378d0d0566087c68d43b9865e05fc02b86e5077214e20d7c53b035d0ee602380610dc61b9c04c9205049a094c13790c1043e3492090c6f101e20d3c05686fd077204846408d3c87731bc41a78c811a05048605580310de20d3c372832f130a2d7c0bf8057014a011c8ff843d010a1d0c43187dd0de20d3c640832f07722c6c3468685024244742eb43b989ce13b421e80470d1a1a1436c86e30bbe36bc1ad85bd07722dec5bb86ad21a526166eb84eb245923c637f8b608dfb1bc41a7816d0dfa05b46828d0309d6274416d810b18fd1bf637286d90dc60cbc37e8c8119321c7e0a689a3135e44544d546fd8dca375c64d84eb029a268a090c6f1069e15840908d051a0613ac9144121865e43cc3728dc90242375a153c6f1069e47fc0bf80570dca34a486a8d6d190235ac1198031015614e4023844908a635946b0871f06b616f43a188630fba01441e583b484671b9490181ad80c21bcc37186e721d609320c5c6f101e20d3c05691ff02fe015c3468685054e049c642818b00ba02ac04d842f0892114c88385df035a0bb41198c830e8221d43c686fd03ae47246a146fd8dce08dc30d8d05065e2be20d6cd5719e20cbc879418b81e202b4378834f024e1bcc373827702da062c4788c850dca480407880ad0de20d3c093816d03163214372853903ae011c17691ff02fe015c2178453035a21d43a0871f046747cc6d441ad85da015c3c691c90466095c64d418b8de609dc8ff86e50db21b8c6ab8d2719e2322c023832f029a06b44d18985135e26ac28484ed0c7a1bf48f741278dc61b9c8e09183167a0c4c57b40ad8316049c0568aec824f1b8c093829f219502b637980f10dc6049c030829f0dce093412881db04f6062c056809b08ae044492782da8317049c373829f0dc6018412881db049a094c07891ff02fe015c0c58d351ac6345c67d8047043e0cbc05291d30565062e07886e3024e0a7c86586f30dc6018414f86e7049a09440ed827b039e062c22b80ab0135062e378834f0dca2d74055809b089611542b09107198e34dc677818b1a79331e378834f198e42e48d74cc780ae05fc8ff899b0e86218c3c186e323c6084c10f81011a252d7637286f10dce33cc6b580ab09d6026c22585611aca14fc5ae8b19061a3092093c6e3024e322604b91ba96370f7402848f199de470c644412781e2049c4788aed822235da478cd4d05da358c37286f1069e33ec19791fb0dca1b9c5778afd15da36ea093c0f1024e23c458d86e5201613ac655c1111b09329e3788c9182220d2a478c12708961b9429c8c84835b05fc02b86e50dc635146458cf1029a028419781ad1356268c3bc83f511e132363a28084990b03c464284eb217204046c24c858de20d3c8d74c8189d646ba4cbc6f30dce09dc0b68c8105da265c64284eb1a06470c64c4c858dca1b9c5778a6f065e095c64249978dca1b9c6798c8d1ad60534275899699031b946a28c8b19e2354c0a6832f09d6268a093c127190204446974c81824e349c17680f11a521b9437886e7069e)))) (q (q (ReplayFast.packedGroup 6 0x85216dc0310316017c86f81710156014418b82db1a010c5e217809b05460fdc1ee910e85b700c486f8149010a1e948d581430306011402d82db014a0cbc87042db810a35a20a1c143006108de0db8031022e050c16c8d3a8287431c6624085810a00c402f86e50dce050c0c492328287021414a87a500621bc43798237069a050c382827904d702bc1634237810a0a54018868d0d0a43dc10d80110036007c84e808900a208dc80391b107da175211bc031010a43dc00d909d023602fc044811702e6025c373805f0dca05146db8149052a1e9486390d923a248ec02282c7065a09ac1fb805b046e4382135ccf10c36341211bc4e1014e48f2119c05f032a36ca042c031010a1b94373805f0312051c00790f104631bcc8f0900d0855049e0938cb8810b02146b881b7822e365a078cd470c363632042c031016a017c37286e30dce02148c7829304a2006c0a2817110220b1a042c031010a03c20c5c03300be1b943738b1481e3046c05f90c7077247c2042d1b10de6484c018808501e1049e16c8d2e81e302d414c80f105860a643718667012e01f486f40ff83ee3fca078c0b505321bcc18b4085810a00c2056c045008e32c2042d14f012e4632018c0ad0f4a00c489a8085024e336c6678cd7065e1bc41a782a32166335c15187a519aa1bcc668827504aa27ec86682250b96339a042c03119be02b43d2913507ea33741ad84390546336c66a8289217a46c40c58ce119ce0f440428127199d021602486e302f2029c8f24031806235c40888084806303c404280ad006204440db80ff1b1906de15191af22664942018c0850062329a0d7c1d902530a8c10a4031810a06bc07881111b1a00c407fc4ed1aed00c604281111aee02b404287a501e21c14379823104f200c407f80b921ee073c14a821b00a201740db920b085e0efc094423181720a5416141af810a2bb405683f52362021405c8295046203c40d780ff21ee073c1638129810a0444144817f015a1e9485e86e5039206f4297911704a645fc3c9881f0eca1fb49279225025106be05c82950f4a1bcc382831683170a5437185cb0cc503c605680850f4a04446a340858316364405687a51a9242f407880851ba2186c37286e30dce2ce461a811f1ae227244f64085a48633dc0ba8d5d014a1e948d583f51b1e0124042874110ea1f9c1ad920708ae366427583f883171bc4078834f015a1e9437381af1ac633ec6a6832f031506be13580b705b62c6c05680f10de20d3c11b826b035e0b6c05b87a50cfa1b9434686850de6403402883ed07d617542d5823308de14ba119c6850de219f436782ed0466157c6ea91c10c360cbc68241af816e1bc41a787a5235635146ab8cf1065e06bc1ee920d19e21b9436c86e302da1c7c64541af8f4a3514678832f07fe354c052843d02fe42f43728d4b0092021439f88730ee606bc29743ff8dca13ac47843f7886210f46e4426b815a03c4378834f0f4a08dc16d826b07ee1b941fec089011a14e21fbc7a50de20d3c13586e500a22ccc37284d50a5d09ae1358caf05da35ac681832f046508de05686e3054644ec11b42db8de600c401b842a846f02b41fa82a301e21bc41a7817f0f4a46ac85e86e3240e024c046809708ae265c13583fd16ba00c44cd87410e8621d4431875f0f1a1f741fb86630f4a0fd41fe817f0b6608dc1e58050846f08c41da8daf1b5233e427580a9202503c611b80f1015a0ffc05a82950f4a1bcc161870505b609e2270d0d11a090ffe05a82950dca1bc41638c2f069908de07880ad052a44ca118c439086236a2078c0ad0f4a42f437286e3244603c46c88d4919ee366405a843b09d608c46e891d10c3624d430c91bf08b6363c1ff87e710ea1d04042809f046e2fba118cd99087633dc3d291b107ea364c91c8d8f046214fc02480850e8a213c40e8529097e32ec11bc1031b2d03c605687a501e236ec6a682ed046e36f437f91e7015a1e946a68cfb0de60b6c3828c9302da09e468b814d04b2264a11bcdbb19f61b9437886e7236215846da91e70a7e2c642908b0e81e302b407880b524460a543d290bd0de61c1411b82db062f09e416142db816a0a543468685006201441f683dd0baa086a11bc2db062e340c0538431046d0b6e6e28caf1a9d08de3788561234a1b8c37382db062e375c6a982ed0c36074c477871b046d0c5e37885610dca13ac6578d57195233c2078c0ad0f4a46c418b84e707ea0ff427080f0862f0a2418b8d531a9e13ac11844e7852a4292270c6f10ac21e942738dc509c2353a273c7a5014e33c42708d0287fb1bc42b086e70092352c6d78da919f20bb429f88e687eb11548d340f1a4461e9485e80f101090b6e37286e71a12348467682ed09d61c52078c74110ea1e3439f88730fe21c1405a91b1052a1e9485e86f30586094c13c8065006201441e590f7039e45fc64a91a319e102b607880ad024f044466c40f1815a03c466d8cd70de20d3c667832f130a336a090c0611fed02b60568cbd015a03c46c8805719ee05d4090914b05b6049a19cc6af1ff10b6e6ae8cf7014a34c402382811ba21bc41a786e30dce0b6c03083f5049a094412981db067243121fac0950132440216dc0a5008e0a04042874110ea1e343718d4903ae186c11a917114c5049e6e88d911b3213ac8dc812705b60fd46e8868d0d0a) (ReplayFast.packedGroup 6 0x140a69ec397209534ee2bd802089e7146c2794d378ff221bc3604d35902634ce40084a29a631a8c3604d27853a0c9a692c8670d81348607684b69a3715ec2bc802099df14446774d178946128406a837702e210b40cf845b0a913456245850099b3142c66c4d13a09a0cca686c1c3036a026a684c0e90965341e06d815c9a0b1e641334d03a2561d9a680c2410c6133f6377866d0d8133ee12082fe99f3076c1254cf780b6016466d4cf1a1861b02677c05700aa06940ad4ced8e8a339e4098ce190d21b0266dc5690c45336623d84f499a30a7417d9148999f003c1014ccda0ba026c665c05d02d90f5e1b183d7078126ae0d489ab00cd331e20883650859331601f82069983063c05d8ce2997f05540334cbd8d3a081a65dc57d0c5d32e6326842a996313ec30e4caf89aa1572656c0b5195700dc80a4ca9819606240b0813e930b190c4c24ca7827e43740698500993700d41f780509933022416143f78b0a0fda64ac4dd0a613216224853686df0dbc1b686989907016414490e6990311ec2774c7fa1fe1ce40344c2f817a0b1a5f7c4350fc92d763228634966715dc2d54b1b886e423a58ac5670b452c1e876877503512bf614b82c695ef0c7c04d499b852e066c6d9483d8336266a0e9c1d3046a20f40fe4aef8cd2199c576c57d0c6927461aa83b2939306ac03489ab8e6a1dd2004c21300120ed24d1c45710e5266e152902c932f114c1e349858aee18d249ac74d0e6d23c62be85da91df0d8c22983c091cf0b44443d07705dd221605b90229107007c1034881888e0f0243fc2d121261f24198487d81ee40f438e487b86761bea43cd03f042521de06f80f70ea21d2a43ac7e521c521ce152866890d74114101486381ee466c092474f81be1d3c38e453388aa14ca430c75d0f45217e1aa83b490bb191c13a485b8c8a1bea42cd0350b45215e06381750e661ce40428779024606a4175832d064121561b183a290a7191c13b48518dde1f3c199436986d20d9c34c484f886e118a426c2a50651211e17088418f5e1e8a3cec27f04aa074c3ce8234907b1df43c7483b8f1a20342a148398302435a3c3c0470f0d1cc636d873090671aa489b483182fa45b2414c6e720851e061438780904f1b84896481f8dc244f2192c6db0649207636d90868c4b1b7431246238dba188a310c6dd0c41187e36e861e89ef1b7c27b44f38dbe13ca277c6df09dd048e02b812280d70154035423580b208d2092c05702490ed602483b480cf015403343fb80b60fea1d9c04907650ede02483b68427011c10940f7808a03da1fcc05b07f101a602a806880db015403647018db61c02177c6e105dd13d636f84f489e31b7c278481b8dbe3faa17ac6e105e90bce37082f285e31b8417847038db61c0a383c6db0e0d2066435885a902b21ac41d480b90d6202a3f0c86b0fc11ece43587b2902321ac418478390f61e0a3cac87b0f291da643d87688e33218c38c477d90c61df23a6c8630e991f9643991c48e2321cc38847d190e61f923e7c7d10f9d1f0e3e887c28f5b1f443d647998fa21e623c5c7d10f151dc63e88770901b20a44134803905220523fdc82910191fe641488028edf20a43b747ef90aa211a3f6c85510791f8e42a87e28fcf2154419475d910e1d723eec88710811f5644388388f8b1f1442947bb8f8a1fe23cbc81f10a1122642784888f27213c40e4779909e1de2320c8750c811e4643a87d48ddf220c377478d91021bba3c1c8790ddd1dce43f86ee8ecb21f4377467990c219e23b1c85f0cf11d7e42e86788ebb215c33c4641909a190228ac8190a291c9640d851489131fec244400b8e4a002a390c72100151c7638e800a8e331c6400547118e22002a1ffc17507fd1d1636f917c8e871b6c8a647418d6e426a39fc06120ad1b5e34d86d68e3f1a6c813471b8d3640a238ac0b720091b5605d901e8b5b1a742d646318dc618c2128c06104a10926030824884970184125424d80c20932369c0611fe9093e030824e86031b9c18046cf8d361b3a259c69f0965140e37285028c6b1b8c31a45058dca1412283c6e50a0d1406372850080ff017403f45ab8d3a16aa2d8c69d0b6116be34e85ae89731a7c25c44b58d3e12d2258c69f096112de34f84b68c671b8c31946378dc618da317c6e30c5d1b4634d86d08cfb1a6c36a46558d361b4a183c6e7060d0c0e373830285ff1b9c17f461d80be3f8a0a0c05f028104fe02f813e828b017c0a2461986d640c230ac035202d13b605b90f889cf192437d44e18af20dd21ffc0570186052c09143f78b0600821fac70f0df50ee63d4831790aa1e5a16dc64d04e908de3868fec8463087c15a41b78c9a10920c5c18f0a6d050e3c88762817f050c05f41478a3a2a8a0a1d22923ee1b8c08f89ec824f1f143f740f18e660216439875c806302146bb8031010a35c2018c031010a050c0c4811b017e049c3d286e50dce017c0a3801b042a0a8c07841278062431c0428126828700c40c58085218e1bcc0db808900a208c489f8143023106de018818b010a431c02f86e50de61b9c86f8147019605c408c80ab00a2050e1f583e50849021608881b7010a045c6db4085810a08dc3d291ab0062042c08b814305b602540ca83b91a02060c6b480a5065e0c5a1dcc43b23510c5e022805b00be1b943738317028a052487043178036)) (q (ReplayFast.packedGroup 6 0x102c21549478aea251a8cec6f7080a10a28cdc5090a3613ba1ccc64d00fa09da1c4c389073200828ccc63f03ea0ab4134518f86260cca8c6c4cb1b252bb6031806115d945b61078f2ea15f1adc75bc70b0da13ad606a82d49d0f1c2c26886549c333d4c71882571ec1096e12d88f49ad3024c048806300c21a1c35b916c928f17e42d549438d6615bc7fc48af81b622ba45ec25f1c31096e12d896b0e1622f4048808f010e0cac161834a9247018c02f8504922f0ddc6b44261802e085212ed0af0a89096e75288bd11b2096c1308917115a3ad4048805d00c2005c02f850d023e1b8475b8df71d0e097437787c305e20b6410a8eb0923b07241a8491791b2096c13088ad122e248c31e85130dc242fa48bc8d904b6098445686e100c6018448e8917128e144c4c28943230718fc75fc6ef0f5a227248ecebf1bc2247275fc25b04c222b437085131bc21aa475f8cf0a2ab11bc2b14de180c601844c2805d00320034322918292a71d8c453c7f9094109868ae894a84b7017402f8de111b2254c130825a913b07e416842619ca2228428486e1217e018c030863d0c7e229c4c288a284b7455445e86a90dc20174030889d0a1e1b0443390930f060b44130825b1c3137860de816c92a723646f085110dc2254c8c3c63f217d45b6334863692a71aa428886e119e2018c02e80610c7218f44a98985123a0e6c2154de191b222f46f051038c9e1c0a6f0c51122da1fe424b81490dc2017400a800d01b603bc25186710d8237848818866a2db21bc7f04e5b90ce424c16948bda2da3a94173896b117a23d472d88d8a30710ac214846f074545fe16987ad10e21b0272dd17f0122005c10a83431cb63fce325869d0df5396e19b83411cb60174030801712a633147f982789cb7017402f8169115a37966ef8e5b05da37927f9c8c30d5218e4323896103ee15a446185f11fe545fe02e806104ee09cc325914ca2fb131c25851718fce1ea245ec8bd11e9457602e805f22b9457e06a816e9bbb39740a68ddca2730c541924e27918617c44a94de580ba017c6f28e5a917b044445e4df584b2095471348bd85ce25ac8aa8df5117a22b46ef811f22723ad6728893c917b3ad411788bd1df307cc7424eb580c6018404980910c8a3aae57786329d0b1aa472fc6c11cb343544334df584a6003400b8e5922be37d41018e849cb30244129808700ba018402f8df31be23aac12f82c31d6937d602e805f04b209546fa4e0b9c16095c77c4e038ad2167a6efc0611cb2377c0a681511cbd377e72c805d00c2377c0a58e02a2db02440478063065600c28afc253222d45760e2816ca2ab024c048808f00be06f4666515388f6128a728c06300be39428a8c4a31d5b0b4c753c7ad10093a1602e806100be37bc75582571d59394624585069be3003400b82029bcb37c416c8e511d0a05546f24ea5811e005407c4e578a2e13c22e2c5c50d3137c602e805f1d4a395c0aa8df0997b32f413c4e5980ba018402f8df31d4e055472c514f84ee024404382c6a29b003400b8206a2931b843c14ebf92c218f446c4e6392a618ec4b04e2d9c5a3afa72dc05d00be378e6f18e5a9c0b1aa48a44de39bc6398c0a88e04a0d345a43d84ea9a0d2222a72dce5b1d51452e89f82e2a2930b8c360913f8e5e21c289ec61506a144e600a800d01dd44de23a8428a26b146c27851338d520b4c42082e2a25f06f41a6512d80ba017c88ec1bf02d9446e40c888aa22f024404382c2a22b34cc3b251139b4e1282887c6bd10ce3b4641787830ce6167a72dce5b02aa37e26f1c14b029a378a716ce2d029a3b42882c2952161440e849878304c20b5a851c6db0c7a1944851510183ce07a434c50f98dea1bc416590f38d3207a41824fd1808e07443884ee19fa214fc77050f18d561c0a875c18f0135439e22a83c6a1c7076c12450e18dc246d286fce31004a39e286cc33321af1f2486ad09305a1434e2f78b9ea1a317a42f18b98a19b44e443250cb9fe21afa860c5690b4542fe8618fe0a17b1ee4278400b824e002a85dc4eb07f142e612b806722be45e2857c80d0f194296030829d0135426e3228630a10f03447f447a1808a1e8282bc0430041413615e864d00ea09da825c6490b5d410e22085b5076940f604c808d042e40c60088050a053064406780f89b6f11346db42c98c420c2411682fe85830b2404582c0a04f41843e55023862a407e7f08fe720f5266e4cd8350a02b135c36b4db5839236d24cdc99b0ac5404e2b3859ea01b11e4251500988f24022805c545101a223a804c74309462004445500589ae157a7fbc70b0df53fd6065813e9fd70e4425c4fe389621a4c2d54dd789161eda6eac29d0651372624584b0899313246c94dc588ae19a26dec70b1b770b9c32a4db786d60f0a6dac5630abe0d444cd834c9b5f1b3c34385ac9b531eb41684da78ff21e326cec19f0abd3666189915d0661365e28d85090a89364e24584b29b2318ec67b44f78a4213da6c7c48b096d363618682f29b0b01f409a816e9ae31a8c2bb840b0a0235c43174d7b873612da6bbc397097135c632785170e0135b618982e29ad320042504d638ee61fbc3114d5d873616ba6adc7bd1aaf41841694d5384820c126a8c5170a05353e69b84a29a9715dc3174d49838a0d326a3c3090601351620585009a87208c2a14d41826a) (q (ReplayFast.packedGroup 6 0x11142165301812e0ca297fc01d08214bf628e8bea9a430e746904ce18d46338297dc30b25054be61899282a3ef47dc2d852f78526094297ac01b003a094404c8410a59b025404b92cca5e7064c1934d438e52350a978c0b700a14bbe08d82f4a5db345c36152eb88f22062974c30905c14b9e1c991e8a5cb11c404d52e38d361c2437d5181a3021b0266dc63b19b54b8606a8c9ca5bf1abc1898702a5bb06c404d52db81aa046c0b752d9825a05b268bc86710de1ffc4068d16a58b1b742b786a5236a4b1296bc47917e149b693682eea5ab1b8483a52d385a6425486d52d188a20a7c96652cf83d2076c2d652cd84a2007c2084ce78d46339c95652cb89022ec2964c86105a54b1e83c8702928f0e4c4a340cf8322033c0a04ea79d4e128a3d3c7a705a54b1643386bea57f1b6c95f52c390ce1b0a95ec5f70aea4af2960c0db13d10fa61f484a2a41b17dc90652bf9ff64ab295ec6b70ba94aee4f680db17b94ae683082d6a56f1e8c16852b58ca22e7a959c65118994ac63288bd8a55f177443352ad88f6466a954c0db25514aae25084c3079a150a5fcc52117f14aa60d282d3204e0cd2953c0a9211d4a9631d92a38ad203fe2f880fe9a9f11e46a752a18c762d8a94fc2d7253b4184409529b8026081a94cc2bd04f53fde34d8ff6a52f0bd483b82d0a52b0eb42df52938ade19443125291861a2c5a947c80b09854a362ef85d70bf60f02945c46f09a6156a6a7c0db1a9d4a261c985ae9a9f1a9c6a75287808610b2942c3950859396e72d8fe0a507344c7f05281873e08042d7527f93e6036c5f1527d873e10b293dc30d104d49e636d878310ce436a93bc293058d0fa675382d682b306940ac43db87d20f6c2ec5275819603ba939c63b13c149c631d8c44a4df0c5440f926da2d61c0a935c309069d358e36e863b0ad2358a930c6db0d4633c2861d0c30d8542e667f853f1b95408e35790229ae319146b84c8382fe320a419c6e110651df62f1877c80cf029403349c9813e272265ec6f91979382e05090b89beb37d4705516d8bd645b2418c6db106148b6323922ca427009c909523d837e4012869c5e321a548d60518068997f009465f44f7890213da279c50909e5078e0f18218a45f10c491e51dd852a48d2860c195245d3a1e0ca92248ec300943b04ce98c76430266fc2e71d0d3376189881c99ab066c4264cd38a1e40323d2c0570dc61b9402d8cdf2082337402c8cd50f4a334c8ee8ce90d1a1a1493041458dca1b9c0a2801d0dc6437404b8411032600c26a5c6431a95034e0ca80d29963065465846d385361b4a934c1350a09499e09a85030d2e0c12932c05700b20bd2931c457053e026a930c5bd0bbe255292fc45307ad497617d834ea4b70aa41a7525983f2099a92bc4c70ab549560e285609a0b04d49204cf78c92254431c805500b21934322895f11ae33dc0fc8d051095494e37b84b10d121952928c6ad0e01493e2f381f50c7e404a926c2950435492600d800f040d491e0ec8218a4871a542ed4fa18aee190c2d64f539f223e8430d8f52973702d41634b9781b6402227dcb9b21a22e5a069c0d309f5490624585029feb06547fa45818b020082856c6a3215a1c0291ec35707f148ee182832a8e7f078439f523981a613fc7f452358b96086a919c02f07a616641c0522f889e13f429a497b8c8a160c204862e8cc7198c0f981f71315198e4b981f912f5198633080990cc548b61208274a35700f403f477d8d4a159c8d586be80cf055403341fd8e6e1df40fe52298a1611ec25052278e023f9c36049c9804a27228e0c1d12381489627e8140a44705dc05287a0a443080c2d7521f8d3e1a6c26d45558aaa1bea4d5c155013e26aa3e6c3350a9220343e65219830a12fc07b406784be019a232c7bb08c91d860aa809f00d11d3606f874d0ec103c601680f0939305544e44935804a027c49a52178b56485634984b6a427097c035520d8aea16aa1a1c3430df5481e1178fa68e5b1cb436152058f5a0b5a901c6a70d811e1e0eb8786a3ff45c42d2511f850e447a866d0cd21b5470610f91c0a247448c16951fd8a16454a114c7a90f1208a28fdc5690c76167a8fcc5750b5947de30486070aea16ba659c057196547d62b3859c8bbb424c16b45d98bba1a1c2ec493582aa24d28f9c6a30e0147c6205862ea3d3193403e842ca3cf0d6c1fc51e583ee0b428f1ce5b0d85478641781f90c7e169249ac069126a037a8edc7ff1046143c2a24fd988f242327e5c5090e613f2643082d09e8b45c41684f3d9f923d1479e85b51e8d3f267ec8fc90b6e3f2a7ecc5b90b7a3f628ecc313103a475e19891d58f9e22428e9c13502d547462ba85daa39718ac31685d4a3830a043c3508582fa05fc84241818d261a5c0f540f1814606040a884eb00d203c48e051c98fae1fa28e3c57d0c6d471632e857d0ba9470e046808b0cd547060618151024913ee27d8fe8a37f079410a50b984fe42e28dec045030a1d1a8ddc3730d3146e60438365008200828dbc3a1007e16ba8d8cd130d85072e0e584730ac146be0b6817101963fa28d6c7dd0f4546ae433882f0b39056e407815aa3531b9c37d51a78e1a1bea3dbc4cd0f6d46968b882d2995315a42ce45578ce245422a8c48b0aa2155c2818ca91b25468e0c690a4a3431b8c6e882a50cc540262879008a33f) (ReplayFast.packedGroup 6 0x1b3a8ebd1d70e0549462909250a69f16ac9a785b0a79318f456353c788ee12c29e2c5db0bae4f0e22a83c0a77b02540cd9062928f19244a353a58d3a19248d4539da5be0c4c8eb53898a121b74850906f0ee61fbc28d84f32336046c33b86710c461cc4116939ca6d31474856533d95fe12da999c1df04054c2608d84f4a57f120498452ad89a24cf28f0c52117f5457e36d86df1871351e3b2877320c20c5c16a826700ca457a5ddc0d506e7067c0b5415987e605641b993c118a22f742878bba981f136438f4bbb98f22eec36d81352142140c6078fe50d2e351c3a1510f8d6e04d493384070806140c39f8d9f0d264a3281bc1f305a1341636f936886e731441b981590c9234145ee8c79206e1b9c63b8ff713da4aec5be81a523b6303a81bcbdd0dda4aec9994d0598a205641b98bdd0a1e4aec63c86db0eca20046698c0e86e70dcc324935086e705641b98c510d3a1b9c32486fb17ba34143858c769a0b31e41f98c3516fa146c9568ce79006223c66e4bbb93e22f7461a92bf18f10dce0ac837318a127c6287850917750dce1f98bdd186a339c63c415986e634142458503023627c48878c51206e4f0434f841713da31dc0ac870b2351443e1cd903786e6122c25889f109a231da4f8c3731a0a122c9de8c5127120ddc9e08391278a27c428891e118ce2b840fc90370cda443a8f0c51124f127c64c789f123c2277a9c4d3c1096e4e2406a86bb274a27c29dec373265a018c203848b073612dc63c80eb004215ec9de53898a224f0a1b9c3732712314461a93c107e614249e3538987364e229e3d3c70902303a9c4cc51186a19241f99389096231dc63c920d099a146c6378ba1181e1aac1d684811fba130c4058812a713192434f80630d2612342d785ab08220234222842d007601fc7ef91a9208a059425c86c918ed0dce628837327824e241c88c350dbe142498690e9278b318c2f78ba0a3c3478486d538998a20dcc9c4530d8d464c329c4d3c527124f049e15389a78a0fcc23b8697186a4f1c95c8ce127114f1e36f878d10063f748cd8c12a78b142461a53c3896e035487c53c198c618fc56e53978d4e33c287cd0750cda45fa1b9c649073643e4208837106e612dc2d785ab01aa07b42f093baa1f30e6c3248445085a1004046869f00c64f0425b80d500724e5c8d4807f01ca059487c8020a7830e6c3248445085a023422886bb2082018c34486930b5e16ac01d807f1fbe41140ec81650bbe12e42678606a77f00e403f53bd873619246ae85ab03da178499253bba55e1b0a4e5c5110a12272a99ec0e9097147868f08866a5732b8431f8c6682b3144495c86db0eca41840ac8b7127724cf454341598a221b6c3c6876f2772056295ccb7f15c2319c0fc93b9257205629dcc0d5276f13446c952b9a5721daa9dad171202505662888158a767277c31f898ea74b277c4c793a513dd4ec624084eea5fb146c97e53af86261d0a500c1f903ee28029d6c89d15794eae07484b6941307e40fb8a0897fb148428d8bfc93b74eac611850d13b54eae2848511139d4ea61ce842ca74f0c14180829d04954e9635181f926154e8e2848976a7431a943538c0ca73f046c9cec30906054e6e34a82fea7331d942d1d06110220b549c985a2a72f1a1c3508d5d0d8207b495753958c321762526c1f31499262e31d863d13154e4e1bb939181aa12da9c7c0a523814e360d2918ea717010c01f84b6a713146c409888b09e64e1e84b811b1a8d400e1899002a70b194499d90cf21e14e0e5ea9363154126d65498509152926ce4d985090a1a26d24d9cbb70a2226ca990c50926411cae39586bea7030c4c43f50cb8c76432c654534385524d0a9bfc48117654df699d90cf26d5229e31f8782906b32a44538834a6f711e45f949fb83f207dc4fd53718a264dc298ad3150d7940d681a8ca8a6f306f40b8458b8b163fe29bbd37518722b8436f9182a6eb142c2878c1ea6e70dec25053718a16143c4e2536f8c7a1e329b6c88f26d719443558700a6d311ec8894d25a36a34929b3c52117ed3096285850f18494d960d287a6a6c707e498e53618a264ce2777c20f1ddd4d7e33d867f0ba93ab675684a8a66b4cd4674535d83ee282a9adc01121ed4d6628e8700a6af11e475353558d661d7294ac56f0ca24a5269dc5b10b5a0e7c69d5091861242429a9c5f114754aae40687fb0ff21ab423c851d25554d46201813524ce140c349869710520c042d7841902da4d148d1534f8d2a20a29a6cead19a5454623c9150a69715a436e86af05a21ea43d187e70eba1264674534983f23a1272fc1f91cbd4d1e3608867105e424c674849f05ad4d1603981bb02d94d0e0cf8334a6571a9499553418392157a8ddc37123754cfe90286eea67b07e416b533b8ade194430f533981b64cca99bc1a510a14cd69028836a667155c8bf47a786261e9a998c7af05c14cbe0f682d0a65b124c09e8502a657178c35f53298f561eb43fc86ef0cea129a993c0db05a5476e28e91db19a5369e6d384a8a64b396486d53238c761e0a990c4811ff14c7e17f819302814c7636e85690c764c6e81a859ea633358c4a8531788261114258848d0916104298ac8670e523f72989c44508e94c4635b85dea61f0234208530d8d4e304a985d2af0d814c2629084eea60f204467453058d5a148439853038822))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c9c28baca87f44dc6ea543da78218f4568543b8a1e2f42a1cc63b278150de2878a9ca06b1b7481a5433826a4fd46ea81b1277a50caa1ac1350a0e350420191370a6d50ce2829431883605b2a07c50f281d2ee62878509177150be0fc942d83ee281aa15d093267a46d2a14c6df0dba2ae2a13c1f928333d1470154138dbe1b7461354119ff61d12a04c20f0b814b961c893d088d311a497253ff83e629629fdc1f915754fae75f8a8ea7bb0dec6824a7f890247b250fca7f03ea287a24ac6e7274e0c1400d801f092a44029bec2a3237d4dbe2d5804304054db636e936ea69f1b047f3870299db1a9c67651e188ae14c2840d06f09e12d36840922892972a8c81b8a3c85f31364173871a85930be48f082c88fbb40dc54845a78b4e2aea164c2c90fba04d49a747dd85924df49b682c912964f748af934f02361f7402f93fb06ee2d341c6813127d6457c3248d3b03da40025a6c5090f061e344448803169a34145f24b4d8a12146c89a936b25624b7c5a653fba8161924a0885aaa7d74f742878bbca6db0b249b6894aa793128c5dd825ca6fb0be435b85750c92502c4a3934f0b5a16ac22c812d071a4faca0481d9109a175a9b6d3dd269e046c9b689f1281a4f649eb851b226a1ee49fd536d93e2457c3c6880317ba30d489a8c78a6a34fcc28346d5820e19522d3d03714910b2617c85fd0c92116416481350b4e4d4489b86d510d616bc1c693e91ba91b5603c927d0daa05b26eac3051baa0c02164c2f9274a1b2c36485fd0c9211649e485f712964f74a05936d02360b2434a82cb040616bc1c693e8a6db502c17c85fd27fd0b2616487dd8dda50349ec93d70c7a44d428d8ad910064db2164c6dd2826143c3c6880305922b94287913515750b2616082c917064df453342c98dba143c85087dd0f1a200c16491351861504ea078a9d17ca1b7485087dd05922f62a07c50917794fee66e8b7ca7930be49d286cb0d920b0456e8b7d14c64df61568f5e92970be44a591e18e164e926d3c6db0ade4df440c83f308ee141a4a5cc5905f247849fd8c510dba4f243c188891b4e169c28b894b0d5e1c026d3d1e1269e502c17c91e127f6314436e864927921e0c44493510bee21ac95985af071a369c18490f118994feea0c93fb0b4e145ca098c58a69f19249a78393073e1164a07541396d22b1c52882ad23b1252e32492b3129617dc906839f281d4786a13941918a204d4a0993c90f1a200c08d8c2118b211ec8f084f0a84f04d49fd9418a84b023429b54238f062224380515981aa4562a10c32920c5507e36d86dd18f50dce08d8372a83b15942d650a38e221f4c1c042c9a14619442b782c8a837030ca0b5419a7ba2f1a69bc6a91a6e48a2a0bc12321fe1c72827d04f0d81505623d881aa8271b7c36e8c1ea2bf1b748af4cfd9b5233f289ac47b226950462bd857927d5503e9a886490b5616b41c6904527d550365ee863d153949f6324807924f9502e324801300f20e7c9815409a312080ca03c2cb05fd4fee2858c20a7bf1cb425253db8d520b829a8c6950af64e9a987c50f0a16308a6d3c3011b4e0b2c9f55221855a0cc217cc2f9026a169c89b86490a6e024c201845308ae40ac283838d07260e7c34486930d2e124c01083050e7e4b3c2ef8606a26f023c9de502b8892100c21245a78c924d44934445980ba018c0438093226d0be691082f927f611640de85a7199b017c0478091012633322d3c39f07260e3432493e927d6006c69d93df261e0a9a17cd3dd24420e7c1c693a527f6116481581bd05f20cec6d394090d161a84180811b0b4d369e02f93ee8b4f116406a922106ee4f742d393db27aa4f8c5f1850f1b4d4f6e9ee86c110ce1ffc39493db177a1d145d853db8a1e12a22d3c45901aa45fc62b42f9873e0e342d382f927ea4faa17cc2cd2072502c18e831f05f233322d3c5a90b4e0e7c1c982cb27b61ae42e781eb280e502e6568348a80f0bec9ffd34500a111663249221071a0e7c9f38459280e4fec9d293ff06760bfc34a82cb040616b2a03d2cf27d511669f393fb0a5e48841cf838d274a169c2d4940b068a0cec0b58171280e04b40398419083e503434586b90b8e173422c940327d550369ee9408a81748849fd93ffa7ba0e4c26d93fea8134fac00d849527b5501e39f9405a7d20bfaa01c1eb0486026aa00c509177d4ffe0de816b205204629fec05f011e024419493eea7f71c3c9d253f580be005c9d353df8c9220a40b290a7085148869ee93df0c9248844a386b90c924c0c9fa805d00f24f6c9f553f98d464e829fbc51d0a362fc29fac6930d2e12542d7813110514f7e32493df2443007c009857924414f7e324871326054f761cd93df27ba4eaa9f9c44f0a6d4fc60c6816aa7df0c04181806127d14fb602f806106054fae9f4802102624e9a76dcedb1f5a14fc7d753e985960b3401053e780be01740b753e5837602ac0b853e38dbe1b7461b4cfd90e233f2981d30308554f76324848d27a24f74208905508564f860588474a7bb03a425c86930c9216ac9ee8d5ca7bf122c9d553dd811a326a9edc69d0dce0b2c2bd8698a7b331e431e8ae49a8714646a18fdca7af30d431e8abaa7ab31dc31e8ae2a7a717dc33e53d181d2133c25c53cf83820d3a9bcc0e926f14cf623b933c96ab14745aa53cd82360c029e5c6890956) (ReplayFast.packedGroup 6 0x145c9e45115828e0b2488a8c68a5d74d2c8005115828e315c0a3911515c520663578818a22b44540a391ed0a1e507c75f52b38d2e50d28f6c63f0c762b7a88ac14717c544460fc889d0d5e41e43d1875d0a2e11dc6a050f385923112867c14718d133f62878cfd0f0634142cc92c2a0c718fc6d3505d86ee109a7fdc7d10e653fc6054828521893f2636f90be9d6f11ec692c6a91a49369e0fc8cfc887b10f41fc4c25a7c647b42b49411186d300e9a48ac497ff18fc31d8a9a8c2f141c031861697eb1af47f88e02954742043d14793a79e026a15bcaa3158d051e0a382c9188a051c15b8c508a5332343c98528979730945e54ab58d5a120429090bd20f50ade0a382b7156a2b1a5dacc210a162f1a583c52119b92ad62b486dd154730845fd894383f21204430c6b51f91206e35a88608f3301e40b847458d2e2dfa383c0630135185e09a840722224fa215bc1350ad218ec36e8147056e50d423b86930d2e41749fa8301060a0c2418f831d045a1cfc04d840324d2145c22b845326220ce4383910f17fe4e0c42242b7826a50d434b93f506020c1414e82b728410ce69598c58856f04d4a1a8697060a1cfc116830106124fd424886930d12051c31d809703624ef4879816d0a0a01941f98cdb10961e6492c8acb270a2b0a134c5091d7d09760fc935c828f051c385869b0592052417582690672097415b8c271806142440d8aa2856f0b240a3826906720bac0a4825d0d5e457c673869b0e16206c97e8bb90e8a4e243c188890e02185c15b8c048e8b1c2c55a863d219d09768af832d180e30b46338ad509021464284863d2142250c8378c610e8a1adc12e8cdf17a90ce61348147059204d4a1a84770d261a5c245815927ea0c044148305274e4174184831f0e7e500c20192690a2e115c229931106723fec357850f20f62f3c5e68da711150ce66338bd518c21b74287894284d3051c673814704d22c1ca078ce70671252e44e8aba86731c2c34d8339103718e48d4433986721b6c38587830eca2224830894b0a36206c40e4aa38db61e0c444851b103a0c24850906f0e161d14551811b00c2418c14982e70695252e44e8ab886731b6c31d87650ad2252c9c482b7176211ec19c494ba0c215a44a586db222a2ef2583c2690db6051c09a943508ee1a4c34b848b27ea0c044148305274e0c2418f873f160e143c5da905d175e500c35687430806222c40c92690ace115c229931117ad2ed609a83050e7e08b4180831f06124e9c41493f50d361c2c8d4863920ba500c20192690a2e115c229870726224ac2583c135286a1a5c182822d06020c240a3869b0e1646a431c82690db61e0c4448743160e2d545554b07826a0c0418486db0d361c2c8d486390f062224182822d1ac60fcc9348517103909a60a382c91d6e339c1758bc122be0cb40a48159214241bc1348c3918262f843a2851904b909a65e08773062e428483787650e160cb40a4856925d62fd417381bd06a20aa45da94150236097455881f904d109763b288010f06208c669825d0a860ffc0ba80a7160d2ed65da848127071ad440c4bc18a1e14245e052eb8ad21d945fa91a38a32305a5facbf51782445635a92ea9d6f051c164943508ee1a24245813518f23adc2878be49d6f1b7434d870b235218e43b2880105ce06f475b816b0bc203542519382a19f1cc440dc3091035402e08d816a9ff70b240a386af0e161a6c09a9435235211dc34b848b06020c240de816d02d6106c06a92690a2e41ec44487ff09462f426a3d00b20f5339e66f868916fd206e173912e8e0f443c8678706856f1424850906f0d5a0adc3a246718ce2206a551c745273e1d0a0a3c2c9028e05669e0863d0c762b420a3c147023605648af82c91a8e2a8c97e8b731852301467387449547301c5518c2c9a8f051c08d815922be351c88a93f7234614247fd85090e8a44d440d8bb108ee2dfa8d1d3f7157607e483c511596b22a8c5af4d47828e046c0ac911522be42848378b5b987a1d1460b4aa38a1250420a3c2c9028e50f41648159028e31ac5b992fd0d5e40241898730828f0b24a1c815916b6457c0a3830906020c0c34b822d16fe0c4c5514b5583f2351a551ca8903f2503c6a3414782b22d6c5aa91a302b21a6c0a3943f0d2e2dfc55185090d5e1cc2551c14715462a4c356850f0e6150fe0a38dd5036205ac07484950d421cc49a2c50f1369051e28d8146a34707e49fb907999ba2d8683c82d096b705648af8b5b06120c041818697045a2d840fc8d470a1e14245e08b7f81d213442594b61a2be2ac455f84810d6a14247fc856915c12d6e8af8b5b16fe1f24199819f02d603545b0934496ff424c3c182d10a1207e455f426984d201940b64b6196c207e48d18abe96c30b5c99a87ad06ee1bbc956940e96b7457c5b08b5b16fe1ad42848481283315a47fc5345a34630d25aacb5516b22d7c3568fca96ab146c5aa51a38a1241d288ac5091879443e2b48620a1e7367c94650098a1230a2699c1f728312eb637390f3274d056609a94350d2e50fc09a94350d2e122c9a2830106120c141168477059214141f9910f0806468c0b580d502b2402469980d5026a2eb42825009a7b218f4a069009155934ce36e8d330a1e4452699cbd5270a2f325d6c3f30c76336c5d688450a1e34ca5d6c3f317ba336c3f7888d17ca)) (q (ReplayFast.packedGroup 6 0x51c37392e30c7221845ee8abd22be30d4285847b106909a60a3868b1562051c37392e30c72250c4f3826910c22a32134c2c5157607e413481f90dba4bac5c942c5858a30f2546cb8b08f6142c2b486dd1a0a1d941bd938315192e2e2858c2492872af454e8bbd0ad21b744a18bb0957b051c4f3c6e725c61a5c09a85070836447248bd11d028d21160fc86af2002227483c87ad09be19e241ad11306f64faa134c37b2695058e0b18268894b04b489b42dda1024282134cc7718fa507c8f68be305ba30ec285826918290b765f18147026a0c04182822d053a279c29681b51a8249a40b5816d08ee0fcc20a80d519b6211440084a506f632bc5d34163828e058c0e289f105b9058e0b188350a162f742858be5169e2a745d886ad0a42120448b8b8919ba380c0fa8a38922f051c430c1bf179520d60a386e725c650cc0b18c35028e1b9c97194330dd615a45de8bf108f22fc44308aba858b0b14328858118610b16384928b1796063c29c845308ae113c217846f09a60f2c29d82c51fa63f5c7e380a906b611841fc921d0fe50b1638484d325162f2c0c781c30a72026422b82c51ee9160635b8c0282c7051c2c084dd02c6071416ec2dd025a1c2491e84d70ff714e424ac46b0ac50b760a381c50e121b9c971816d0842135c2b141638b02056416e8147092a058c3fd93dd17491fee9ee86df04d22e2a24ac6df175e09a45f042dd828e05642c08abd092a1a8416e8ce902c711ec26e870908de4a2c5e58517031e375429c811b02c6113c2788427122e204a16ec47b0ad21b7c3848b83182e2b94629936d25162f2c3c187fb0a2e067c3e484c505ba0cca24ac14702b2160455e847b09ba1a6c24a812d106a314c674d3dd0dbe09a45c64c53a7ba2ea241ac70909a611bc9458bcb0d9e14e40b185e1089e417441a4c038e12134c2fd86ce957b1b7c5f28269176124fe3568521090242f43804581828e05642c081c513e22af435b8bcb186a2ef45f88c31172211e449f4bcb8e12134c8aa4abd828e2ac638484d71b7527c609a8301063a0c7c4f3458182b2051c37392e32866457c2c049e7a7ea051c09a905f0136100c2959268903722742b4881a9297206c9d6493f86f6179441a47738ee61f9c8898ce917bd234623789e68b031bbc3d6894a859311ec9bf42b788e611ac04d42698a422f2a0a3c26921e60b240a38269056e319456793ff1d090ade15b82690592160495c90088b0309a4164943b056f0b2415b86dd06fb056485f42b78592433c134c14704d20adc6018c52856f0adc468856904d24d24559858115490ade15b813506fa1a5c7a248d1828e09a462b437da22a09a483185690dba4d2454a8eb7156509a61be893f056e09a446889f10a1227fe9a48ab893e30adc1be826911a20b240ac8ebe91a31a5c09a850713e215ae06a8e5a84d324fc0a38adf23da15ac9f18269186d15ae1be8abd056d0df688a893f261a05241758ab120c6457c9598ab915c2234c4688a9b08f6146c69286c10ad615b443388650ffe1ca47f29229094644d484b837d01b227fa959d15f23052ac62878e5f153527fe0bf941693fb07e499a493f927e18ec15b8697286a4d244ff85690c761b7455886a301fe349424089fc95632ac42408d2493ff27fc55f5063a5660ada55ec69720c524fe0a385690c761b7415b893f155e1ad49599321157924fe0a391150ad218ec36e82b7059a0b2c34b81f90b461d942849353127e3484010936387164eaa9a9c2b70d2e4454831c1351e8b141c07489f1896e10640b742b793e20adc6284bb79e8a167a2c0c48120c50ade2b486dd176e4ae44f882b68aff15fc2c04e038c762224445882f1016380c9a98ce8979712043c6930510060c249e684f0976f27c45db8ac503f2445462a93250be2293a5dbd3630ad218ec88a89f117961a8c07f8a310c761b74678850b176d2f2e9b1911513e22f2a9b1d43508ee44542b490638dba34925e5cacb1796418a5dbcbb7156607e49a351878a1611ec290901e9f930ddc9e34a7f871612da4f8cfc913e229fc16485090dbe418c5558159272d3f264f88a7f0c7614247e4501f90ce21943948fe5270e13c25e0c0a7211d2d56351901e93e329fc16489f1257205649b189ff8d462d54351856901fe4d244ff4b559cbe2ae24f8ca7f17822d5436d939f13e2461c55c539f8c761a8c2b480ff273e143c517539f8c7649825aaca7f178204d41808305286a0c2423b8b55273e2aac670c74319c2222a9cfc6db27112d56116943508ee1b6c5aa850f17ba4e262b48d24a6ef219c43288431fca336c84b83f30a2e1412985d0d917764c2a5aac63f026a1b6c5aa5363978229fc95c934915754d2e7a28ce89d7f1aa4831942919e1309636e8ebe90c307e44304a7fa696051c53f811b26ed29fe28486df09ba47b46128a7f26c530968f686770ad2309460853638a121b7c9b15377828e4d2c28486df23da0c1411693890ad24ddc53fc1f914fe2aba9c4d1ed16aa2b7a9bbc5090dbe051c9b1d1ed20014d76830889ca6a70f3c261534ba22a051c61d92b9891650d25fac63b17e933f62f88a669783445495c915f17824d2c9bb863b19fa418c55f534b97822a845f0935326c54ae688a82c917ca143c9a58ae12572369a9a5cbe50a1e04d4182822d0dba18ec3b28d6310020fcc283926908ee) (q (ReplayFast.packedGroup 6 0x7a431753c78aee18c29e0d37f0f914ef679582d91ef54eb6353917ea74315f4680539f9f1216e47955397842217029c3c13506014dfe8b482f0a6f711e426153778236207a9b8d2df174a41229b7c6e10eb94db684986e1267a1d729a9c30b05c14d3e88781ed045a09d29a3c86726831ffc82353219a0209049cd4d018c8e3402033c02500cd4c3603e8cb88c3f18ec30f510f8c76443a92ac70d24a926ce9b889b2a503193494052d18c564b42654c63b195135763248d5ca4270284909519f8c8a467a91ec709247932fe04f8cbea3db192c8f64b218db62c8259ec6db16791e163738784a10b05d48424db58e1a36d241cc05710714c2e0bb902ea5bb0af415d809aa5af1c4c13952cb899612ca689cd130d7d4b1e2659340a533146c40e407180e24a6295cd0bd05854ace02e80630855496e2bc838f0b55492e0e28170a46b145c2af52278916123c7f451ff9a4e06340c9816ca3db15ec0ff85ac9eeb3dd45c251ad804204c49f740d381d206fc265855f02d2034c2595177831a37528b5c30d258e0b428aac22f04c9367628b8d9d066518868d68620a29703a48c65137873610b276bc1f31dad447612a8330967b1b8436e8b3c9a8714246a14b218dbe1b845904f4b871e123425b4ef38dfe3bfa778c05f00c20c1245ecf4b117a3bc26facdf51e9a386c12f8ef2a0bb018c82e511583360c02888c30b05e143ce18682f09f7b143c2a44fb99f721bfc7de4ae782662b9a86bc6fb22ee05b2867c5370a0942f614982990c61369e2bb85ad1b4e420602185aaa0fb00a491a41dd8d2a07749b7506383263fa2667c01b199d327e0b6817100be1e140658c9f008200c482ec36500412f16518820f178940be06080f6a0130a741284785803e006c3728fe90f0a025c7e9d2110061308e26584b8838715dc0e14bf397fa2fcc28e8c2289d345a48da84e905e119ae152866a9adb1abc6b64f7586162d0a7a2c30d06653b5e86b92209d7f101c2124eb79ef63e5c37f8f9a977f0b249bd8bbe90830b444208d6c9cbf04bc2814afb8d46452c6984a2b86262bea50dca1b061628aa72bc1f3055a098a701c1f3044d36a60458089064d369e2bb8635231216b20e1c1c30c612836189831514193416351934e99d31a8c9134afb862a2bea179c30d20f645ac1794cc7825e06c40b54c5385d23e62612c17102de06c47f44c118a2e42b2601c07d08512f9e0df855c97bf3dec7af832f1dad2bae18a8aea97672c2c7d38b52975f04bc2834ba58f66222a5d1c1bb25b92e4e168830d110d2d865b092de9717083c8244a9f86162d020e1c6470aee18d40e185ab0b5a010c0ff836500c610641cc8299058e02e40108c9d07eb032c0b641c38c8e2a7c0e186470b522e2c90686e30d3a191c1fa4b8b8aee191c31a84510cd20a641cc41c38aee191c31a891703852d46038816c95ef343404d8071235d2b9e2498502957b1afc86d93a0956303840b541c380fa0e642058299058e02240e191ae953f09e413a807124952a36185887e922f245c2bb8647048218d4031863100fa4a041cc840904f20a640ff82c701720084098816c922f09042bb86470c6a245c031928108124fa24ffc31d15ed27c6096830293cf191c37191a6922f0bfc9d2833f07311fee03882bd04ed10062148cc7080240ba3a2c5f1140d06d623d850b05b9058e8ff82d082c3051c0b18161099606d2210c481155906d637381470d3e1c3437d81c50ac6157c20e8421094a12c40b6848b03691cfe0fc93248c4708b43114617826a141a0dac6f70ff6185a0b0c163122e058417481b520fa40a40748118836b06fc0a3416182c61d140a381630e121b9c97189170d3e06d430b8135025a14e404c846b08ae114c194856305fe058439f824b096612e40f4839127964c44301462387e6188a162c08b01120ca20dac1470dce375489b81b50589252e30485d48c2f185c0b0855e922f058c26581468c3f15a430f470788a21c1a430c5e518e5206e2f785f11459185e25c841d0ab5058e30b816326922b7230bc6e7028e185c38688610d061bec34b81c502c6206c2b486dd1fc2219c35491b5122e4b2c5de491788f64b5a430c61713e215a436e816310c24d2475b8aba906b0c2492d461782c620d44a581590c2e27fc75f850b122d252e4a5816313ce18ec36e93491576142c85f49e78c2e20d24a5c86102c5250e14b8328922f4d2454d4835906a05640b186a922be21844a58917128630d24a5cabb1287142c6784917a2be07e49a38cf090c31aa472f8a9c906b05640b1813506020c1448b8309045a019441a8861128634c443393770f2a496456e494395ca31e460b81f90d4e4d1a430d2611b4e2b9241acb4f17ca2a740fc86a326151dce18983308ec717c451442c58ec605b2134cda91009058e0b1826905891d8e37d84210ac10b168f686830d2e051c37382c5038a1c3437d8be3283e206c3b18adf182230dc0fc84790a161dcc1bd88d117451d8ea0f81470e1a07142b48c7d0d5e30ec164850b0eba1d8c3fe8803094603540b8816b0842046c72b9254903704d4a188506858b47b4a0f82c50c2e206c2b48c769037206c164850b0eca3fe483086af113a2b9a30bc697026a185a162d41f153e2f7c5a882c517ce15a4888481b97e611e44a542c5a7c62ecc54f8bdf177e120440d426984d2) (ReplayFast.packedGroup 6 0x24c047806300be433a0b4c169012600640e683c884c3017403086f704f10736049801902d20f042f082f90122023c0e685e1099a229435b81690126021c13085d70d260f6425841cd91461adc45080930122023c043806300ba00540068061002e017c2f084d90d9e19f445285370dee224c28282c704ee080ca6288c5184a07346ef88ac918b017400a800d00be03bc083816c9147178445184d9114b1adc049809100c6018436786f715dd228e35b809301220064030801700be0c1434a8215251922860b48093003225ac1e085810791227e3238aec9127018c03091c68cd71a2c34a85d48bb3144499b44d39bba39520a8ce011d46054472e42178c9211641c992b282d305a40488087001a014416385e105f225aa0b4c8930bc205a426985d9012252a40478087001a01441948017001a080c048821701260be4335896311b625c44ac88c503e6194477745d980ba018447644d382d2024400b85e1042a0244047806100be229491d41699126176447b85e111ea4fb446c88c7061a52a475280930122023c043805d001a017c028826109b2134c36790212982530c35b8111021605a46f288a3113e22842908f34918f017403088c711da2372463c30b29522594030822f1e9a0ab446348d9a952024c048805d00c21bdc13b8667257a25bc186806111b2255c7aa896091eb4fb447a48f791ee24122ecc8f70bb2241a47bc05d00c24fb412d88ed8c9609da2ecd3ed11ee0c2c196808f0126021c04882610bc217644ac82e916f51766043808f0126024413094a90cce1762449c89312d5229634592429147017402f8169114a256ca3388ec91270244047808700ba0034030801700be178402884d905f20ca416394cf0d161adc6b494cd060e04440858169040e53146ef88a51146179c44954cf8bc2021c006805109b2018c02e86cf0dee10a485392b289a7024c047806300be533c26990cea99f018c02f86890a0d5336031805d0bc21b5c81086f708524acc1f184589eab19447aa54cb862a1cc2a64c14d035512be25783a2a98f024c0478536a98b0174030827311b323644b0822f11e9530e049808f0a71530604980910ccd34ee3248d3a845308a416a54bf899a3faaa5ec6490b55522e2ba948aa42b0e6c90a8d5c9a6718ec69954bb803a1244a5cc50728a214024d0cb490a222682a5bc26d052e0c140c9809aa90b1bb42f89484a96b144428789b6a96706f40748c9ca96352b4a57c23d280952b6010813d27dd497692e8276a957193415d92dd056e100c21454a980c2018c4c249d78af607fc6ae49cb9396275c2868c1e81af035c16954a7854a18c2a52c45110e5528e34186f900c20174778827704b5482e90585d6958307441684a4d889e115c31748838d524492021c04311060e8a500ca01149a2b02a50c69d0d361822a4fc1550cc5527634e8035040e076c10286f90e26185413b4793a5ba1e4a337c63f0cdd526e0e2855e905b20b42ce549983a2084e1408212a92f1cd43b050358c7640d29f3c19b0abd215601b8854924b4fd462448af81aa1a6c34f93e7115e2492a4ac5f11809524e11782f4a64b07dc99254098d665022701d01b1c051f56359820f206e17043ea87a2a923144c83a548f8dba5062a46c69f0df5522e14d85de86e30dc427c8410a91303548f154878a0e3fd4280466f83f219baa42c1f70cdd520e32585aca9030e6c2585269881649a289fc3150d5217ac839913f21b551fe22b844f197544560ca9114a8fb1b9437d547b8a3647ca828c6a70a324142a3cc35707f647241c049f994e607dc4fc4fd39fa60d940185477808212c2832d04708f24192a3ac31505dd477e22b91dea07f097c050903e8f3f1e7c15a4f778c9216c2066c0cb019a140a5bdcf770b723c8257acb7b062a2bd2a39c179014e1d22a38c29f04a151be359820f26a551b622383c68f8f3e9c18587c6a8d751ac7838f61043e3cbaa35d46b044a088478e546b9dee088c77446718a363f9483786710e0147568ea918ea8d3144c3c1529196b24a4460b48f18cce23c433454659102004c0285463a8ca518c5325465a8ca296c2f18a60a8cf0c546f154658bd617c462f5333806a4ccaa31cc690bce31ca0fec5f318d1009e013825f03fa484a130c2610135518606380f6a8bf17c44bf545da2020922a2dc19305f6329a84ad095206d516626e8140a8af1aec3045455851a1f921dac35b08720ed2a29c3f30a0151460ca813ea89f132c2b1544d80b2015c6f9544b82aa27a2a24d0a70ac5511e01a82070406192c2d554458c8e4b8aa21c0b707da11d43898445085551063848562a87f15d42fb85ac8537078414d8214a2b702d48ad543d889a0dac1e4543b888610dc2a153c78c864f1a172c045008e0b92a1cd0f50e32120c81754358816141aa19c2a3043519be892866f176d50c623c86db1a4a163474254218862118aa0bc6f72419504606a84b2a8071a943288700a237446c83d53ff8dc619147fb53f5862a2c8a446c7ed11194fae207850097cf13545f3534f8a1a1e0a2cfc5690fce1fbc9a7859ea7c7010c82e44d38e12134c3675071a0e213c29eed3471a61210635788409d531abc754881c8e2f091411c81468177062402f80bb0e2d4f3e0c4813e83cb079410c53cd8792007c10c4ce38336338a9e4c43906b60eca0f4c24d0492)))) (q (q (ReplayFast.packedGroup 6 0x19cc2ce4ef58c8e3fda72cc5ab166615e49814e2b81960502710c635083209e2707cbf318b521862f285ed14b513ee27d88610bde17a462f486190c231a26a8c64523e1093e00f8249049e0a7c4bd4b5383ee307416b472796a611043934c7f8052027c0a68c7f02493526323824104f1307e1ce84b6983b45c42d04bed80c6113c8754b199dea38ac70782551c412c3e237842c90ef2fb428e8c1c8f0f30849fb8c3c8e9b1c346a4474b8dc6477c6e845cd850e1e1a2c9c48b0d4612dc1bb90ca898b144c06d8eac86bf098c0a1c3b905a103ce32585ae81bf2fec34585930286125c62c86db02921a84698886710ca424c39487af100e0b942e684810a4234942628b55098603cc184835f05a20b4c18081d50056037c08d874b09ee016c38845cd8d121a2c2c993f31841164e0a18c590d42164c58785cd0b9f396469845cd892e052418a8b551c0a45fc0c2802b018221da2c9cb270286125c62c8149062a34c47028b5510ce03d40798521212645a49d682f105a20494015874c82871a243458c590b9a4fcc69888651fca050c2c9881c82873164344868b0b9a4fcc28b81430b270c5459341438b9a1a242808c591a6221943d7868b02864fcc2e785931a0a193c58c820b27b52c664a393948b9f2c8c9fa8d3116aa219c28b91690a06046c17845cd97f6050c62c868b0b9e306c2908d3116aa17349fa45cf8b261a1c2e7864b0b5a28c60f68e848b9f173c5fd8c590d1634c44339093146211e458c8ab30a42142c811901f14e12c6662c85cf212a34c2518d0371529218e81990368b9f164c5fd8c590d0e34c443388650ffe1ca47f28a31148a11e428592290a4213bc1bb91f3212e0fcc2d5864f062a352c32581471421164e5fd8c590b9e164c52286890d164fcc2c98c590bc2436c43391691aa228422c9c6890d1631645fd85cf0b264fcc2f090db10ce45a46a88b268b9f137429785e121b6219440385cf0d6e1a8443183ef09b5164e2c98c590bc2436c4339093206e2aca2c9cc590bc2436c43288070d161a242e78bfb02861adc350859327e614bc2e685f909b63084431c4810a422d5426282d91e8117365e191871835164e62c85e117f6050c3448b27062a2bec86684bf0a2e14842c98c1b0a06046c41945938b9a1adc33d86850bf2192c26d8fa51f1221ec19141438286219c2c94831814a43122c9c6a10d81050e62c86db02921a848b494cd178e2c6418a859308f234c457d8b551a0a46d443280f501e614842b4856d0f5e0b841479475103e08d40a181248b27316458c8315299a2f1c8b481490d6e1a8433d86850d122a942c98be9103e046c28188310a2e3aa2418c831018e218a2c9c6db0b252c6662c94cd178e1b6c35b86a10cf61a14a678b19154a2fa42c9c50b08f6307c3ff909301aa129c8da859305a9307e64e864d0df606f43874b19a99e316434584791a622c645598a710a42142c80f4b1988f21ffc3948c590db61a2c58c94c326ea14849c48c1ea6eb34c423c86db0d421a2c8da856926ea407c60f4b1988f22c64290850b245213bc1bb83f32619533e62c86db0d161a24a67847927e652449c48b24a99f4fcc58754cda1262272a62c22f28e9354640f8315023635445aa522186264882a61d3a10482193c17f83091a0953060708c9ca923191434494351a8a04bca3f53f39a824fcc30b547fa8fe14da9f9d11527e551c60cd8536a8cf191c1208634a843467c1c5940180421614123935b88162d72829c07f011602c4829824aa61f1914326814697934c3ca008bc8a1a702c403f4f4f8dce52320dac6df0369300e3268c029deb3bd47a782591df93bd612f82571de92fbe0538bee89f713ec8698ba6a66f198433484510c694a3602e80792359490e202923b8c8a32ea919c08b042947560ec8368a39b152c80e503d85361c1413c4ddf87a6508215cc0b51bbd0026140843307a216e46f287f522160ae400445d187c2174481e83c6a0871144821485f88660f3442f51c78aee16ba7bac0bd1ee946563159470a25b13741fe45318892152c2985129865a3352867c08d0781415e0bd9194a0870a647514f75853244a27aac3df0c313d361e689d0846f08dc23a4f35a20209421dbc4bf076d3bbe218835707f53a961ab92329d4702d404d4e5d82f20a0c3f24e5586d6401a1b4c36920ad389e00f83c09c030f0404680509bcb02a42334ddfa6b601421b8c44f06e137761ec88dc8f0f01643c345c7843e09543c045c58b8e17125bdc6dd16f52bd657a830b166d35a65ba830b16612bce189831515e534d61898af4951734d45358315151534d6189830b14f128ae5158f74984b0c545784b7b8dbe1b8458e4b5386aa410a4b8c03901dd259602080ee879311541e44963a2c6118a3e6c5110f99001e00383b292c3135c367495b860a064c17f49598372157a4abc1ed2459241e23d8d3509dd14d629a81cd013523de585830b16a523d64fd8a228247031c3998739010a1de48e6812291db02d446ec03700a1236e1e98fc091b31d3409248a38022007c1d1416982d2228c71348c78b1a3fe2461d12d028d228e451894702d2230c2f58956914724444518168860f018c030805f060e1a5c28348c581b65242452c649114922b67f0906d1f4d22961cd92b2914717d446148a1a3aa3372449c5d728c505a60b4896a839b) (q (ReplayFast.packedGroup 6 0x192c971458b8b16444aab5c50b22a54ef69de8e92aad31adc32a55679aa21a4c6a24ea1897e3a8274bcc551d2d2d460e08b50aacb091c18255638482354c181869503362134680537d89161872335c6950d161a4434b85db26fa19aaab0c6090bb551763178635053e517288fc29d223d485e324839b242d557e1c994bcaabb07b48f95329a6520b4a7f1c5fd072e133436786f71fc53f6e2f38fda9a7b1a242668d3caab715ec0ec85ac89a700cc028415182a2134a6f7c1b721f505460a88155029637baaacc1fd1b0d02860508e2f01523892050c0a101463d72aaace3102aa3b62700ce01002255520fec1fd2aaf206c5cc85f514b507f65d381fd14c9555610a809907813826104803084ab095470450cf8c9247e27eac36307b2433a46dc3cf11b53eee7dd8fc5079a3f5261cc1d9006a30e49194441879a11026fdc05500b637ea75cc05900ae3ae24e7c9f7139e14844e15553823e2ad2aa8cae5055a2e0a8b1c2ad15c501ae218846122c601aaa23c6bb0ec5443626384b8a1df3f7c25b444186aa11027d7c9d927ee27d262acfaf097e3e9261cd24721de511a220c04908824432609cc1318aa31ec6768c38aa9f532425a50efa1de491a82bc0a720ad43be01a90eeaa97124c2488020a88f552c0ec8035040e15d4a2350ef83b243baaa6c64d161d1d8e5b987631701552e0ec80350726081aaa4c035040d547e2fe951eaa8f158c0c7855aaa8b15dcaa1d50f29ad1d2e3a58030a40b07dc9028678aa83519c2288d00aa7f00ec10349578552255a5a1c6db0dc22d0aa9ecc45180a1474635553ba6c22f92a9cc1d7050e08d2a9bc6470b0a08fc3185535843a18c2a99c24110a554c628980db267d498e19c8c509bbf02a46ef49af80c2498a231c3cb08c5267e044809708e926564ca89af133d16862b381f70b414d9e9b38c48aa5f160c2c294c89fcf3f847f392deaa5b1b6c8004e8b82f606147455233a4660142953c437254d02f605e8474a9bb537463e501ba03608aaa95c241278d48460ca844f213a007490851ab885246ac21253b583ee47942f393b4aa53102c91d45a18bce16829e0c11b2781549e0f690d8aa4b133c7f55523899e375aa90cfa10726181a841d083066551be888906928dd41de169907722213dc602880b5016e3dc2a8fc39316652c0e1898b02a887429ca21551d81660a9aa8dc6a50bd61afaa8cc5f923f1545e7818f5f043e3caa9e0d3c10665455e2b79408a2670e4c8e3510985d204623acc5172a2d03de354830b22660b4c3d187ad21261ebc89588710f924f6c178915706660cc41409085018e029407b91090eb1545e0cf88a0aa2b0a94193551383da47e2a88c63b24f1543e32f8cba9547047c55182d2a0e341c41784995932a26be1858315135d54360cf9234934b110c142817b034643124d0c9a10a26143c4d252a197ca143c62c4b67a5422d9aa85cb0901b62672a84cc790c7631aaa83cb732a0b18ec5be55038c5a1a62146c28d05123c6a93dc1ed24f5074e13f81d2aa03052c7a253cf93c22f4499c8c689ad32f549b089e495e72bcc6b4511f8d161a0c34886971e691d5e17882ef02fa1d5c88f4ff59fea4f3c2ae54ff8902148426154f1862a1d0a525c315103928f65228a4b0a3a28f261fcbf3187d532607180eb004151860ba94608b831aac2e054bba99e53c2004c22300110ede21f83b6a6e7143c9b953598d5a4d62483c50b120d526e20394baa2ab18f48aa53258be24c9264fc6e7193d05862c3816090331b6c40c4d078a26341a8f3c43923cd4b1e38692c69b771c2c6dd54458e1a526a77ac6e31de93d362198f4ca087018c82153fd8dc6511200cc01927f94a2e384928a9667190c599544d80aa5132864c191219113a637084e8a5d71b6c97548458db621127f8c4371fe136d62658db4a84f18f4a1352598c7e49629fec00d27f94d1629d9344a26b142c89a41cb8e1a072a8b0c61922c210a2844c03f2111518604f94c882fb05f4a3053118c064c4430454fd8ac61bdc21254fb83264292a7cc33f0df553de324846f07261092a7ac3ed07ce47a29c9c2a1043543e63618867105e21a487c93930ce535de2678d76a9e7150c277845b07e610923e6c1a50f9953c6a708146a9df1ecc17054ed8a3a266aa75c6b320e5532e28e94ca867b0cf490141af8d6e4af48e881af23f153a62fd90aea9cf13346eb52ab8a1e4aaa4cdc1a511411d36386899b0e990e1e1c384b085bb143408f82dca9cb11bc212515388f6454c278900b81aa402aa71c5751ab936ee35b8dbaa9c319348d4528386160bc40a59282a6db083c7984c0f8bf6303a3bec77d06ee4cac433936d10c9537e61e811f13e95376639865118ed536e3248407071a10aaa6cc44b08e940fe10f903e8b8315bc32885c0a9af18d431794d5853e19a23aac0590ea912be02084aea9a7086c15082fea9a3091c0f55083a1060b82a67c6452351471e32191c6a98707dc80053f58866118a9d6d35b0d2650d2393c0490e4d4e560bb81aa8cf3159c3588678a713122c2059487096d414e2bb935b0c92471c8cf81db007609bc82953758b9650ca8f9c3931eed47c62f186a52249461e032825711790dbe1b783c0a2e3006c00f8d3b074543ae38691a8a1770c2c18a8b46a06710ec85d501f82da00e40b54f41807e00ec0b746738eca) (ReplayFast.packedGroup 6 0x26a57acd3515e919ae341866a9317262c9b08bfe90ef21dc28d8bf8944b56ac2f185f114493b167628202a76700fc010498b93164ecaa5ac4cf1b912ffe5ff8a970c7a2f3a868d4b521a22f0aaabd5571dc94d169a28e5a96ef143c6784a8596ee18f454255b397b256cc99c89e89f971aec7e555db81aa4b2aaecd4871b25575e326948cabab143461455d398c62b445968fe716e55746a6f8b4088bb3f8443887cf10de2034354907f034a144418783112302152422f845d2189524e08f9492ab9b1a8c3815557aaae1784ae68e84ab9f051c6288b69158e3f9c59355cd83da433aae5c6a9217e45fc36e80db13d957263d187af209119d633a84a08273552c09c85069fcf08bc4564b478d523f849b08e8522fe21c44f081ed01aa2d1a418cfe110e21f3c7f3844325f21dcc0bd8830a68b126c692506da0da5312084c109021e0d324dad345136a142c55955c7871a52f2ae2c075085156d6ada85eb18162f646a789e8ab8728e42f58bd8ab8300ec01f8170ab7f15d48e88363278956be32495aeab7b0e6ca5e55bbaa961402adcc64b234d514e36d86dd18f14cee99d851728a556d6ada925aab6f133c258525ba4b628e2adad5b10bd656ce5ec850f189956c6528850f14713ec67d88a06ab1f31bc31e8ad8a4b74ce44bf4ee59dca28b42f58b9e9dcb17d42f48a609d8b003c1d095b10bc2496c34e81690b561a4c34686872b1d39267248ec5029a3b92aa7c397099e553a585c6e1161554560c99514aa9f178492d81690b561a4c2bd954eab6305a42f085b10b5a0e8468d41dd8d2a0772ad7c1690bc216c41c68d3a83bb07742d6502ba05614daad6c1690bc2496c1cd92170b5615eca6455ab96de17ac51150b1843a42c413a5367a6ce306a0f4c1e90c654bc608c803325e156a62659144a90f122ca43542581125092ad3c69f0dca122c34c55a5a6822222ad1c3952b4301ec981559fab3a12cc258838b299156762468fdf29920e7425c559b8a6e0654283553f84ea54fc13b55998bea17bc52f5477a8ee12caacbc6a30a12146c827558fa11212daaa9c19b013554362408aa2a8630e142124aa38a1a2a8a9bfc50d2aa5353e2898d4ea64b0b44813916e98cf1b6c36e8c6687d311e406d83e8a5f71474674515997a23f6c868d4b50a26274a7edc6bb279d3f2e0fe90bb10ce424cac78b98977716448614b9d862a4a6408f937f1111069e18a92990a36222445091d920f245a40d381f70f3b1e747d34b8f90a25434398459f8c76167a5c3c07d02d9231e4639000829f053c5d34833862a3f94895881d0a2e20cc1784b478f9e3f6a41cc51b1f9520ce08d92408f03146c450414f83fa053a143c315023e24742cb8826829f0a1c0a78b0117520c5485d90cd10ce145c8b482f1023649043c0428783fa0a1c580883917520c5441992d30e7e046c06a8a9100fa05ba41ccb9d062a20cc969811b22b10a1e0a48ae92176219c43291690f5e2c0435482f105de0b8c170811b050e2d1c89c90cd08862d148d8872b014a20e25a3c6a9168e448c5dd91b0923b047c2868b868f0326c408f8b908eaf1c340e2834e829f2e9c5c48b0117522e643ab814f17521a8c4d880db224513a6386891c829f2e245808ba91732053c2748757a1a217c418a86a30d822bec433886522d21ebca18875727b513a65d483150d46436c866886710ca145c8b487af103e51d408d850308ee43842b38569264a4d243c093da829f2ea45cc86a32b0613a45c8847b0a16053a2e6c3150d463f9c7f092fb10ce2194438902302f645a43d787cf088651d4170916f014a17325c3d0a12256207a274c6a90d7a2e1c58084e9062a2ea2274cb890d522ea48118b910d7a219c3ff92290a1613a42c79278970f219c39487ff2b062e1c5c7850b08f647f491490c301aa0ddc9848ca68e9b07148ae874d288956560df816b2192046285dc6a90d7d329e6538b989607197432f809a95d32c0c85d8ae8a38b19748e2844d19752c0e1858b028efb11dca0846a58ace1a943be415b82b613d2ac9cfdf0965564631c948cab1f4794516558d825a4b729f8c2d105a607b406a8fdaa6870ddc99e8d24a0a314248285307a60e1ef27edcc9d268655b23c5c19327e1034e06980e9099606fc25c841f0ac507d60fa924f055a20dc3c58fdaa10b18ec5d04ca78c7e2a422c5d4e1299e058228acca70a0902ee03e8c9d23d24c3405d816e829f162c2c4859512a5031e198822d05520e62042d111061638148428333018e053c09280850a29562e3268ff6a56f07dc2b39355256d562626b81bf28814c2603e930d02de0fcc9845587845a18c2ac2c64d00fa09e29cdc2412736519a8dbc3a1236e12daa10d421073a467aac1c6db1751268e4d182fb2869268e322840b26b618cc2be89a2a8b73514934869328b5560622b8536a8b7102c9ad945b0a0955fe2bb8d50a7d7552c9f58020a80350d409e9400aafb0fdc34c557b891635ea3eec7dd145955e632386fa9ffb1b7c7fe497180ba25c40108fdf2aef0e2c25850dd85f64372abac6472a660904a3386330d2a256c7ba5277817249daab9cf891e5616f47cd557188f24382ab7c0db2699351e35783151a8d454e287851b22a53ece32386309f571c340e488d0876710cc1d94f399f663ce42dc8faaa23b0c2c88e8fa6aadb01f4326827aa227))) (q (ReplayFast.packedGroup 6 0x266453dc309183e52c2188ca7b13c103d618880f505c5284e3548a038d7e219c84988710f9e4fc24fcc6a90d7e21943d788672126220c4fc8fe7061657c450149f993f240dc50949a7861644440a591b08efb0b4c3be8d24934333bc22e41bb83761d8c54089a7134206ec5b18a2309161234324839b16cb43ec9814b6389962d2e45289d72b3a5202511c4cb2901269e97481bb0ec61aa435f88672126288c4d3932716952d5e36e85690b3a3f243ae49a183761d8c4d08a8116931aa4578c6bd10ce424c16995f505a12a160f69214934306ec3b186a90d7a219c90389a095031aa435f8867212626b49938b4e94d7133c1cb8dc90c925204452848d2b3a4c0c4eb90fa934326845358a7d8dba4c8a535cb4b26c2269a390c2cb047a187e182895b1c5506ee3b181bb0e4229ac0df86a90d7a219c8b49489143a187c38e86a90dba474c874850b16bd29ae1d08b4e8e431d8c0dd86a92912287435e8867105e424c3904a1d837e3272311c1bf09aa4424814816a891319248fb43a181d2132c6bb84b907424f9402841bbabf61b7435487630d7a219c84984890c4629ac5a481bb150218f43549037143906ee5ab939716ca15d4940856b193a06ec0284a6b8ec61aa4afd86dd169e52dc5ac863908f24bb438e462389121d8c35495fb0d7a219436e862316922d5c23c894716ca15bc9aa462389121d8c35495fb0d7a21bc40688670dba251c2b58b4f296e188c31e8a85028e29f469a8a6a8c474b9c64e845b033e3ef21c4c38901e51226afd84890ec61aa435e8867108620bc5a48b5716c62d9c23c8569195247ec870837703da2bc43118160891357ec24452ed80fa4bb2244c7630d521b742448b4b2a0e52da244c6a90d7a219c42190930dba18ecae394b7091157ee97480e92b6b28c490a52e98ec6481e9a18b72959f3f7c34b9207047a082c97482fe942b0b443b18a152be240dcada4a15940a447450a4a5994b240dc56755f9979e479451b55f78c920e3475f55f583da035490a55f3929233bc45555f18d520b44395821f27b557be1568aac944328e481b8a9c943b2884a5b8a1cabdb3274af5d56d24ee561297bc27925ee09eaaf4c3350552087c13a829b1d95039607680e51a35579690a8d5d01da03944528d1aa32f47a482e8c0294f714448614a238d521af4433882f23f618ec43286dd03ee42fca7e8a1c8e431c84511903715051c864fd91fa8e3b18f4544461f95122e0ca628af889cb18ec7f088650dba1aa4a7e8cf089c7227414544899696227453d428b805e36442b486dd0d520b4c0f88d2505ca0d6406287210e3a465c24484e309ca187c66d9111051645e2ae3c63b17ea15a486595a983da0ddc311539788f24b12329c56f0ca64e5a903cfdf047a06026bfcaad240e2c5a09bc4cb1afd005600a8136a9ff1aec0a751718d5a53fa88fc01722e134ee6fd8d3aa0d71c3483550dd8e1a56a2863c19321b937ee2bc95c699af015c6fd42f785ee447a53fc48d14fd32d60ba8cd702ee431c65a54f38a1253ca976c50f25d950e60649438a07f0a0481f548f8c76523a88dc6db22354bae31d92eaa96f143c87449618e122582953c285254d52b602e94b6824705fc09148458c7e21120d7c5f7035d39663248e58a30f0aa48c35171802245c272ec0a51cb92fbe0bd8beea8433944a104307860e52b2ae7c6e12001369e3218da68387191c0e154b1a7da52c2a02d3ed2809188eac28623261956d61858a74a6871b0c4339093105e1b742b49343195156ae7c28f8b079a3e52aabc6490b595256009807b00824c0a984d5cb292a4c22a7ec569219612643ae5495828e572a984d5cf0a1e2d3c5ee8a9d1fce2c228accbd50a1e31224e3c5090a22271a762c9830a1a29ba5e1cbb917850fd60e283f52495345e50b85f116592dde1bb9308968f2dcc5a38bd0933326642888b228ec7557476287632aae56aca7e86dd16ee18e4376815922b24b9403e8bd11fc2345c23c949496ef1aa497295ab16ee56d2af1c6f704e91d8eaab8ec525ca1d8a6bfc70d214e41aa3b1c6bb1d8a5574af186a92aae1354a4a876305d256d46bf847908de1b047428d2517ce21942c685171fca337463555e39f56555aaaed5570bc2557474255e183364912aeec95f1b222542a4ad49514810b76240852105b956d65e885f1147156aeaee8c44a9fb318c2f88a62a2b317c431d8a62a28b13548a24ec58bc256ac8ac95571d8a131c1c88feb1bae0fc4820810529f956aead595c326c257a2ad5d557128e56aa8a2c70d228956aead586ed0dd6579c2f8897f0a2628e2ad6d00d18094566ad691592a9e56d2aefd047138156b6aab95e32b954566aab95e322b217c492d554f8c9256b2762d5e12aae0e4c2f094bd0af647cc324954f1d8a577aaf0d5e52aae11bcaf055e992fe17ac4f455e797a223144f0554faaae11bcaab95e70c96553cadad5572b6a579eaf095e5aaae578e72d84cf01aa3faaaf0d1590be2572c92d55dfaaae11bcaef95b5928e56d2aefd5ab2b97572c4dd8511178d572e287851313b156aead590bf0dba572c5ee48f7961223dc1868aeaabbb17c452855ab8d764f3c2cb8e84909b064c42655719fbe0e1e26784b3099e0e1ca645367a5fa4d9a69ac56f2ae12ffe09d8bf90a0a1a5c88a4bf98276141a09bc01d001e50149f78239026e) (q (ReplayFast.packedGroup 6 0x1d8c35f912301aa219c84982d103da051c22e90370ce61d3c017814f04c21aa43b186bf10ce424c16881ed2246035422e903712f91d3e9938a368ce71d8c354912301aa098435f886721262a14168445d931e4d8490a8a9a84c31aa413087630d7e219c849814f005e220c89180d508ba19cc3a789df264e2f3c8c69413184e14340ac90c28e9f1d8c354912301aa1afc43390930cde263c9938a9b231a4b2c55c942908ee14345dd91b48ce719cc3b186a90d7e219c849816114b11176017814f04c219cc3b186a9224603540a38c630d521d8c35f88650f5e0b9443390930cde47944698ac5131e4d8454d952508ba2a3a339c6a90ec61afc433909322d221943d788710f9e2852130c02f1135074e030805d229d053e3a7802f0d521d8c0a780d781ae4aec89141a38d521afc43887cf10ca1ebc43391692126220c891802b06163e9c19895f103a5053e017874f0d521d8c44d86bf2246219c849814f115a036cafc414f8d521d8c35f88650f5e219c8b4882f22460354434888303da5494456814f0996463496584b908ee0ddc1ce87e9236a068c130877d0b224a0c59542618a1a054c8888b1c83471a5c7788ace829f1aa43b186bf10ca1ebc172886722d2424c3b4912304a61aec0d1814f25062cac59291e51341068e3548763224624e43398c630dd21d8c44181ed0d3e538413086a92246035453f86bf10ce424c12986bb23ca07c42c891b528560e749f481a306120c4c18094b10236304a0d1c6a90ec61afc43287af05ca21c43e78883224600ac83f833306624f6c70289450346068414094390f3d24e606a8a7f0ec6272c0ab848b14f646c2339cc630ec6220c0f6869f29c20984354912301aa29fc35f88650f5e219c41788690c9a19cc87c83770916568456748ad8ec61aa435f88672126277c8f2897c91372dc435487630d7e219c84991e5144d1fa636f8b3d12722b3a3bec7630efa430a3f1c71304f51df633994128cef19dc253474f8d521d8c5018623805e2df2309d2150736275c10090ee8b3f47f491480d516ed139606a81ed2bd9138e2b490cb2b5247ea21ec56f0ca25022145c39f004107965e18bb90a16306a0ddcc1b0a1a274a017c1e5005e0a2c35481bb0ec61afc4339093087a138c9b08991206e25fa271c7630d521afc43390931441120e324839321f62c3a21ec6a90d7e219c44181ed0ffe10f49b084830aea4a040798377071a48a435486bf10ce424c16988650f5e25fc4e695f106120c2ca58950a890727049cb89e8887b1aa435f88650f5e219c8498a3917ca0c4caf84383954240dc51d43598d76181a0f2c6bb03ca1aa43b186bf10ce424c16980d50c4606fc24241e586b20a2c01781bb0ec6572c44186a90d7e219c84982d3005607b443287af0ed21b7435d82e924b657c4184830b2a16079426d8489071a0e7c9f7940520520a6c74982d91e55079635482e50c92251c1c991f307de07921acc28b0d5206ec3b186bf10e21f3c433909327e2051c98486a90ec61afc43391690dba33c431e940d1afe29dc23c88ad0c2634920f2cd8105a61a742c385af087a3e0c34985650d0e34940f280c506b23cac1c18ac1178a1f4c3888cef113510f62d78f830aca1274692437f8e2632b413d431189960e84187c649073652045a58dc9091a2d92145c02f01af1aa43b18af0810b12049aa402f862206ec1bf84e30a761d8c35d802f010a1bb49e740858dba1d8c29d95e7005f1aa435f886721260b4c441802b10ca1ebc17288710f9e210c8b486dd0c7615a48658d91005e509c0f884e519e2349406b850d02ae0a2c241808523621c64187878f0fd245e4887843d19b5138e0a4831103761d8c01784e3168e0562271c37f0d5206ec3b186bf10ce424c16980d5029200bc0df831110e21f3c36e8cf127e22f4428595d323a630a2242c71302e10dfe24283110d5206ec3b186dd06fe43446788b4713150dfe44186a90d7e219c84982d3005621943d782e510e21f3c43687e3108645a436e85692196364401792a5284e07c42728a7d1a4a144406b850d02ae0a2c2418a95010a46c48c080f50e221c64326830f05521f4c3c787e90b3e0dfc8bc8ff107aa479c66d44858376121435487630d7e21c43e7886721264fc40a389f8890b05240dd8763005f1aa45fa90cb005e1afc43388431b2215a431d88650f5e45a484986dd05a607c46788d2509ca0b942718483090a1d3a188c6a90ec61afc43390930dba0c44509877d02b2430c5408a13062206ec8a586a90ec61afc4328fe5180a30a45838c6a8efb284c18881bb143a132c35487630d7e21943d7886721261b7444182d30efa07b406a84b309722d9c6788e630c260e7456788ad16592d9e35486bf10ce424c540c2d301aa4634aea89e0943b03a450e4a138622132c35487630d7e219c84986dd0ad21df24ccc0e91de21c84a6443118ec61b744cc815914260c445098999028e574a509c763268526663b181bb26861aa435f88710f9e219c84986dd0d76220c16981ed01aa266417493f10c9a54943048f99062249c493981a5022657a2188c3111889266635481bb0ec61afc433909305a6035443287af05ca4d0c12987690dba284ca928fcb133249c44d0927293331aa435f886721260b4c06a8a7f092e21c43e7916919e20c444e9850d02ae306c04291b10916) (ReplayFast.packedGroup 6 0x1b8c875948d0d0249c4608cd511a8a193c60852eda1b6219c8b4913928ea193c116909aa5d31b6c86d8867254a1e0c8b4909325d24b9c28982d30cde03540a9881f1d8b29b48c68ec4a5d31c3432286e321d6523433f8b2524e14b9e2c392e6a54b191431f90db10ce424c43286a320fe4a9434f90eb14ed4b9e3318882a57709049d0865f0651466e1f9919aa4b70b2c92d52b991224b7a952d2a505a54ad61bb92b189963722952c2d101aa16449b7847725954a8e67d9091245902162b38084959719bc5655283a6922b924c9d27924e62a8406d8992a4e741d43369122a4e319bc4c3525b8b0a5342329c6b30ca504e60078138a3e3190c8f842458b060912567c583159d3f8e24695769a7b34f47f14b8f8db62e3a143c6df050d4916371945ca4571ab4a655207808a50e24b8c0132b45056e286815a8e4f00e44b843cf879e1c9a09cc08f02710fa628983e8a403248c9f549a39346516a8f8c0992a893fd60658ff498ff05d463f40af815e52b28d8cca923ea31c28d1c20f1899427e9c98601213e51aa8c0d1f115ad45ee323922d1a9201c402e8077229627fcaa0869507ee04c46a951638d4625fc95189eca2bf1a7c4f3514fa22a14da8a5c24127360c0c99084512b1944f632382411a02256c58189caa24f18246c34cfd99fa31aa3a2c74515a1282e505866f14bd29ce89f8a72a1f349e487c8782a21f045cad550fda0ba56ea87dc1f31ded01ae051806aa1f31b7c55f46758ffe19d2072c69301ca12da46cc4cb258e4374aec920082ff478c16882f505de00ac061817f11b143ce61e922917c9438654e94b7158d434654e92291575155e06d8557224541fe54e932713213fc651c932712fd3f9e593883318b13f4e2058d5128ce535c22b80970a2938861208e2095d34a4457483ad15e93d6e77f8f21043e3d6a7e4c1f311052c962058d5129ae2c9422591aa8ceb19d43c14fbd8df605c40df870e9f771c34a3e4f9f8bc23e843b14f8d8dc655f27c1cc2f09fe300a7bcd437158d3d2e7a58a64942b28545314f4ba2c62e02799c40501353a4e5248a4119da2942731c38d0911002e1ad800b23cd383e11689a187e626122fcc5f913413816349862e945f54848e340b1aaf602c222ec45d0a1a144c5174b338dbe1b8453749c78bc22ccc3b141bb938e06ea6dbc2b7085135fe120861e9aef31dc31d8c689a6b11c44c54d25802201fa64cd47117bd31ee1bb917c849f0fdc1278020987f0f9c2584c378aca0922616c45729ad309e8698424952718fc56c474f8e9e144c28589cc930f261c289850d15253096596863f14ed26268888bf31f4d261e4c3850b13112c8e2878b2298272c9c2878b08976b503c5da4bf5951218fc5b94b2996520c4c6124bf3845a046c9d641e9a356022c59281e8978b145c327956697871afc43388a715c92eee67c832985fe256c19445339b6e14cc3174a87950e2b8a5dcc63f158d2dde2be950f21c618d25b8d31308552db61c28645081253925b3c09926012d6e5ad8c5896972d1c2879262968f2f949588bdc967716dc2da8f329657160c127c24f159d2ca6594830b16d92c96045808d0cd12c76357870329de222a547c6db284521de43b8a8e848b091456748db9f76236c7db83d11f690eee1b583bb29ad2bae1898aea849319145ae82490c5d216e371885a960f53747cf4af1a2f630b2567c40916b92a6e9a88502952b0d1c0b6487790ee30cc28c8c0c951f21dc6274a878c7e31a2542cbf31c1e30fc28c8c18950309cc13d86471e6929f632289ca94f71bcc7e9842c94b310244c24a458c8a11641fb4a3b8d5252da513ce911ef20b647944a21852a46fa50ac63b14b5284e00e83a29407191421549ef8c32439c6a5491d96f631ec4f78b3b123a30da4a2c945174127e6385956893bf277c2db85b91f19277e79285b51e61272e99b8630934318642e48d4a817302e495c4249853e09224c7c6310c66018c1fb498b80820e8a4bec705216a0d2a4bcc2a521f925de04c90b292731924a46478792721e1a4bac5f7215d251695a8ba88f0f2fec62c85210f0d24e69fb91a30f0d234e23c8c169187026489348ad833648aca38489b80c6109a3f4c10522791df61a8834d248a0a5c64c474f977a14344dd46738dca3fca058c0b124290ff61fe855c816322941cd86491e964c0c01d90ef13ae01fc04680b108224152311cd0d203d11764bb850b12e909864bc850d1489068e0998020829f43cca8082d281af229490a8d5d01c603ac68d402f81ae1174130802f0d521d8c35f912310ce035484982d103da4854311814f0ce62f720a7c7630b0e068c354912301aa1afc433909305a207b490a81bf1672474c5ee850b1869035e130802f0d521d8c0a780d68ce74c9c4f64523931e036c54d414f805e053c22e82610d521d8c33986bf10ce2194438909322d21ebc3e78a150d521d8c35f88710f9e21943d78fe510ce1ca489180d5110607b490a8649037e230c8e9816b0f32457c08d81311a36430c2d793d727b250341bb847b19b20c4c96f8d6d0ee64f7429180d900b60ccc14292228ce72a1c35487630d7e219c849867288bb1174017814f0d521d8c35f8867212621c43e788650f5e45a450a874e83471aa435f886721260b4443887cf22d244740d1474f950e19ce81b8a2688bb00bc0a782610d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x219ca6687290ffe00e40e2870d0d76161c322885b1ffe26740e585171306268a0e5c70d0c8a416442d915d24aa072ca22846f08d618244ff8d870eae043c8e790bd246126968f28a06933b1c342c381c50efa267408b944493471a0c88a8757270e482429c499d8e1a191482c885b22ba209c3ab8fab239e482485e8609246204246e64993a99a161c0ac86a914ee2a7456e94fd2291260e18489a3219a2a84ab58abe9303161c61292ed15c9209e0cd832b053a0a9484d47fb803e4a6a2f8c7fb13fd17be169900b05e1178e13091ac8a47102caec4387864a2f1486642879f5216f479b403d899e56741c34039807a161c01c82870be2178c01786a90a46173405781ed05a21e8c3d782e519fa094c189938110822d8483c90d902ee193c1428443014a4e844aa90c48b9b161c9a487448a4700f42c38039288d0a1e354803d0bde161ca7f8039005e148c2e6857d1302260c590899306160a1ca6f8c3d2222209c28687c30b2e1bba143c5f1050e29224c9c5871a2d260e2be935b045a345c7d381a10f7a548c830932717c9260657c8b83050e0c545af8d5126b61e76327822d24d9173601c803d0be2178c2c38a2518ea173459a4523a8be00f20d0c9891aa21f0c32792b8823b29fc2458c1f280100f601c802f007a047444181ed015e148a08ec03d0d5200e435f88650f5e0b9433788710f9e3f944339093005e220c8f281ed015e4b9c54488d719ba1dcc96f89a5231d02be120922d1a922b3c02e807b27d250145b380ae807b00e4017803d04a61aa444191e30d7e07dc433886510e245a47f287af0f9e1e7408e89a716821aa4172877325be463c66e9049014a0a0422181a111e6431208ec6a90d7e219c43287af23c6220c0f881fb15f22e0c8b492650dc21aa4305831525da51d440f93db05c61594a9c811d236a481c3c7479d80721aa435f88710f9e219c8b4888303ee00bc3058995135a0ccc19880a50f3a267201ec039005e1aa435f886710e220bc8b487cf0cde2a2c8f18a89066626044c889a702ae00f453c4981a3c619bc2c38989184a260c0ab8a03132520ce6a492a300f64fa22e7d2df178a33721edc56726a90cf6120832884c3091ca0240398d5200e42f787631302161c0b48fcb1f561b8c2e7869f072209843c383db04822b3c19e857d060e1a5c34582cd27d212dc03d90891a910cf641985e3189a30c44f48c0b067a33b40a5917e87b700e42f787631302161c7e58fab0b9e0984419852f0f0e2c8459983db187a574462c8ced182d0f6e2f785871f960e443b1857d0c8a33c46748b550b2a165c3278fb91e1a426c137823b085a42cc1ed4b338bc631d46188b35050e27a22e7c0390bde17c43b189810b0e05a47e58fab166615f409c85cf0482550482689ff0606046c74945cfab962c843608cf110ce16542cb87ff0b9e43ca09cc57d0c8a1d3c453840b2936543c91d935b047e008409c8b0308d25712599c5e32b6526069418b330072161c2f7876313023f2c13088331785187e123861e978749842cb85ce930300e42f88bc32a7626025e1d5cb1a624984433863f212641fa599c0390bde161c9744ab38dd21bb45e14aa588de0e4492b84c722fa44342b1837102ce109a01cc039110607dc5334a938dc619346f091a70d0619fc1834a058cde50b44414a038916102c9c494b906ee006c61b859c8b2719bc570408595862a940428ab28a47097444144218a46478a07fc7831da207e45994039a1b6219c50184210c9a424c01c80ff0d3e43aca88883315fe164a07fca030c76436c433856921261a8c07f8ff0807300e43518a0321960ddc21090db0c76219c8b4909310ca1b6c93c94690a2228145498fe710652a4e3868fef0ad612da502cb09103e054c1694039940618ec01c9162940700e486d88672126479453144218b0e00e40ac90db10ce1b6c39f8a0308421e0a501c5870072056439f8a0321b6219c849882f10ca1a8c83f84cb16ad280e39f803921b6219c84991e51409229e03d8395233d1d3e205946727361a4c4d14307848233ecaa0904d13fd0986205864509160e4468a9435032a40aa01cc74f21b6219c8498039060e47941308511274520ce41985090a1a2762419cc210a222732210cac70a222642183c03921b6219c84986a30db649e444191e50b2246d45248481148100f693c90db10ce1b6c45386a31576220c2c88421236900e632290db10ca3f94433916921261a8c2058039007a122c68a94350a2e046c83d90ad0612193c9908633045a0bd48f28a16807b00e420590db10ce424c01e869328ce4bb4a8582d2807b436c4328fe510ce45a435194351a8a046c28b881f20f642b4184864f264226749b08b0880731d3c01c857d1822122c762403988161d3c32290db10ca3f94433882f0d462c9434985650b061614a1a8d450a2e41ec1848ec5007a1bb42ce83772712280c25b8039060d00f686d88651066219c84986db0b0e49e45498c2526aa04f41839421007a4cf2762d5cb21b6219c84986db114e41fa3a7c6450dc6436c43386db0e1a3b148d3915f1fde19fc60892710e9e1e0a938cec522be436c4339093254a49c2974cfab1f954a9684986ed0aae479451c5271a3ca25fa762c6db21b6219c952878321264ba42be92712602144c97682d30cde03547625301a5da2672938c70d0c8a) (ReplayFast.packedGroup 6 0x157635d85870c12206c7cc43bd81be00e435d85870cde0ef4972855c877b037c33780850d76161c1de846f0abb182440d8c52877b021406f802f0c8a0ef42048b6d0e2610a21dec03901be00bc042866f037e37842ae80e7077a0b0435d858705d208142e68f991e061b0c30088670afa1ffc338832b0b2519c60df83232b2a3dec5ef80d511ee47f450f466f810a00e40df80df058214ec0a486bb0b0e1354304881b0cde152c17482051db23d847ce8f07014a05ec0d587750e6a484c3898e308cdf00e406f802f010a13542c384cb037e1c4c272459d847e56122c9c5e319aa096a272c645085210b40b88409131511c632284290c5e2d7403989ae8847045c6c343bd8c8a102c295852d085201cc04d95430d260fdc0999434822b30b4317408581be00e408a85cd01090e1e204802081ff01f432295eb2b0a55b464e816d047608fc61780cb058e10a48dc842c810b00e404286bb0b0e260c06f86bb0072021417480ff1f31045674284e51cb503fe0868113193902162c3820501be1aec174802f0c8a00e436188672126045407f92e50c1236247838a010f0614249fd848b081635145d7947f010903fe06f86c310ce424c08a802f007203fc35483f5070e108a07fc6c310ce424c07f81158c7e269207fc3bd01fd02164328fe501be1aa435d870f005e045401c86451e9e1a7c35c80850916102c6909435248a04cc522442399e249e4370866f14f1045606f858702290e1e06f8039005e0fd435486ed0dd6230c1c38aeb296e2ca21fac6170d261d5a08ac63f17ea2acc5dc93af155903fe36188670cde43e2042c86510ce03fc33786eb010a142455b86a514dd043e08a810f19390ef633789b487772b9c900436f88e2426206fc039037a037c2b58c9c81bf173406f424f8afa093a195c131156109360b8816d01c2418a0bfc645080a112c2124109a5fe3fa206fc039021252cc01c81bd01bd03b620e841f193e469a06fc0df0e1a042401c869f0b16034a06fc039021203b4666832b01be05842f1848d26c504be1de83ba81db03b43cc40df821200e466686bb0b0e09343228b2b2176219c432909322d21ca43c5817102d601cc08d836f0afa0fd41c88419247618d458193c30da6065409780df0d12558206fc57d0c8a18d4116923b0c9e1a7c24b8149248a037c5ad867125f605fc58643f5849a00e43c581090b0e108c25c809716561aec97294ff133e0f04304910e86df00e43c5816b0f3205c4084869f049a42ec433872922d220bc3228ccd0d761ae41b7837708320fd492294d7012e489a1fac11b0b0e15941fb859d0266309440f8b5a86df00e43c58109049a2cac2c38423115a12e2126c10900721aec2c390bb10ce21944178fe5049a1e2c1fa8ca906ee0dba1fad4cd158a29d455594f10b250dbe972869f2756108c344868f0d261a5c04b8c8906de252a126d0bb10ce20bc0848039199a0fd40f6878b0f321cfc1bb842321de025425b824d04360602456c6bb25ca53fc2ff83c5133e443a39fc58702b247d465491b10e7e2b5a3c5c10901d200e2211c9a702d50cae35481090072333407492e526f2039c0b5878b00e622b4195816102622914127432b80720424074878b02d64de4184832b0846489c25b837708321af4a878867212645a486594cd0bde29d2456c039021203a40b58cd101ce4b94456816102620c745228a7c915b00e408480e902d633443c593790d52161c19588ad0846489c15284b706ee106435e86330a02219c432815921962deca668085217e142455c442381d24de40b58423134f489c25b4109807206f408449818ff64222084c03902121aec2c389809347452ca994981993a26044c1d4f50c11260608581cb821a3e62084c1cb02122602461cacb1476230a4c0c58702b200e40a38b3d0d5219bc87048c38cde2a8243dc0b721310fd68fd866f2301072e01c81bd0396161c10286450dc6042401c86bb07ea1a4c33f857d1326185c43d860106120c7484f8f0714162804866851b27f50fd601c810903961d5c4c1425b92f6426c1238020849f2c0c4c041cb807206f412d81090072072c2c2857d27f21afc43380e7049e03840b5813307e9039e07387988397096c59581090072161c0e589a3134e230c41384009347268c12d8b2b0b0e191408480390396102c6a8950f134e0b0c5818cc702160d224d3c40b0c8a01cc0b8919f1a6a10a24d1c10927f21afc43391690c8a072c2058d5126b6535c22b822d0a0a046c33782f514ed267620289fe93271a5477885850b064a348d68993008205c24c9c5850b061a5432282ff251a18b421546178816185a4c1c0390d86219c3ff8729250619bc54e8ac722a62aea4c0c645213618bc38b8f328eaf102c6a8926917fe5602200c645081635440978b0329ad072e01c86c310ce1ffc394866f136a26048a481ca825f102c097850487eb4fe401c87290ffe19bc4da81cb224a45242cd90d0839729bc5388a7922a629b2084c03922ba071438681cb00fa19340b6810907ea06543ab91af0802497415d82b68eaf071403e816d032a19348ae94ab09fa0e643ab829d1b6d0fd60e28c9d021a5112084c07d0c9a1c3482c81c502da0fd464e8fef22ba2a4c0848195104e3fa4a55875682131c346a2944520c604220e5c0390d86219c43281cb02c22cf44c941cb8d86)) (q (ReplayFast.packedGroup 6 0x51dc06a940106ee27f45d0451585d606844d88709029e2e645d49583121a145c290855f0ab625645c8819f0aa214547a28b89082610543e49469233e4212486c1a113622ea466e85bb995e22420d0c70909d2053c5cc8ba90d36162c58086af0b762e343a68b4509ae2e3c069923d1712145c23c850b22362e442b2856903422e823a6c2e709ae1d322ddd08527fa329a274c14f17322ea434d8313062a2d14580870b0b1616ec5d0814f17322ea41898b4509d22a440fc86af122226c44868b95128a2e241738db4928b15a4ac180db05aa1e8c3ae8479171924360a78b9909d22a440fc8ca72b06144480045bb97520c4c9ff8b4489d313a44d88ba906262d14516814f173207dc18a8b010dce1c2cac185bb210a54c4aeb8b888b772ea41898ef5168913a65d48313168a053c5cc870b062a2c0434d858a86c7269c5c4414f971a053c5d4836316020c542dd8b45121a135c2748b95173e14742fb8b2120f21bdca89490d86c62c042dd832317520c540a78f7a8b772ea41b18b01062a053c3858b21171a2e7c2748dbd20421a1c5168db70f62424c168903703da2a443258d8889d32ea435784d109ae2e245ca84790a3a1d0c487911b111616ec9474363829e24341b186b70bee2c8437b91f9241a30e4adf4363855213a45a286e7173e0d8c5f38ba90e12380c5ca436397520c4c1b144e9829e2ea4385834b09d22c845c68309172a2e7c28e836386c6243a486c14f0d3634843858b21121a25f44a28643235124364868a91029e34843858b21173e28b40f9820f1dee4934774497d971a053c5d481ed05a21e8c7f29359172a1854274490d829e34843858b21173e38ac4be8a2d121a083c5d28f1d0cc240442bb954096431adc5904ba5829e34d45d28f309c57192c0a7943f173e243471086611ec649349b68a2c9c43192c2bb8e21238d34865d486af168a0c4c9c091d7066207b432787c921261f74325952b287e25125d2c20f173d243e35782e1174a2072486c64f2a562512293c1f32701053e0a78b8c86c7083c516414f86c62e7c5d486af121e24341738a2d168a083c5c5831321061ec439787b31dae424c8b488910f962a448788cdd275e0cc432786590cae251429382b12a5621d40a78b0086c717dc86783630c9642a42ba85f70d6e4f14859809905460f0495e43638d6e17dc71586cf0aea48340d783631a424f12715cba90dee1c2c384943f168a2e540f690791c0714745c64de1841e40dc1568e029b6f0c54a7546218c7a08bc31082d287730ab41dc4d8986fe03ca69ac64b0aea1c2c35b92bd0bee30dc90686cf0bae3486859809907ad0ee60f99155077240da68bc2c515f9345625f8e9e99db2c345b94cd595760ab45244ccd891a1a243498d3d0bee4f1424786970d1e1a7c36784b90dee4754a1f4ccb816632aa657c7cf0f5a1f0c0a74c89840207fc0104a838dee10b2109c1d1207e087c10949fb8b6e088c53048f593f623d40f98a8298a71c2c1a74c3f8dee0b048b3921b04f130de2fb9482985b2dcc4f081a51889309e54280df1437286c9b38c06964b19147e98b2497ff445429c46179aa61a54a33454f80f2081a238c6e50c8a102c30b926917fe1a04349854f08e130964c291f121c5307e1c98577128e1924a6b817f1a9530463249288962b07e458a4be78d3a139a5efc0e9037e05c25e2c0e918451f662638fea8b9317248734751879a4fd2003c7510fb212fc21f800724312bc626c871294374d9c5784a0d941a286a5e1ca41177357bc5ac4b97813247aa4c6c20f13192db68bb83009427003c509486196da21842f98c5e96f70a5c17f4b6d90c229825adc44b0cd12d2e1cd8f7696670fbc61f4b078cc214bc5428b068567115c1594b2b9e4a10fc7964b218bee1b42586ca5b055a2b42585cc2f07312bae13c927704f52b5e6fd94c115ad075e297866129ba2a1475c8fbf1d063b1c7ac8f47005a030c02381d721452b5e8f68021040234ea565c64b0af607fc2d74aa58dca562a235c46f098e495c552954708d614e21e2d37d1c564b2a1b6c997287a0f141b68500958b50f4a3690ab08492afe28b8be6957319242bb8b24956f1b8c32191a695670ddc0f691c6956315dc4e54aa1954215ecade488d8d5a4dac446929495570ddca794aa19bf6532490b4a7d8c9e55fc5a54a6d880e29b253ad2ab111d1c7638e8b7c94e3192486b49e593ca036c5ea4a6fa0ba10a2536c4911d7e32142804a4591221d0a51dcc570a1e2f8a40dc63f103528960fb931c943f2da42878b4e941718fc503446b8c8a0234202846b23550dd6322812f08120dd2501c409261926d60de80e6934f2e345d48b971361269636d8b0a933f56949ac498b8076434a4c1c61922c210aa4a5c4790a3a4232461cc27085522b66a28d5126b650d4a128195135d04563228d450816045240dc6db0f1707e499f47579606426a39fc23f07751a96030805d04ed19c638982a7016e10b2337c23d280d17be3719578872b01ec1ca954c8b9b017c66545938c8a1576204943089cb00dc1d143bda12645a42f7407980f24a1a087c0792509021606f802f00720ef4042810f01fe1aec2c381bf01ce0ba4103855d130654dc2378caf1f32193c28b8ce919f9043e01c83bd00fa021406f802f0c8a1b8c35d8587037e287426a810f1306139440d8d870aa9) (q (ReplayFast.packedGroup 6 0x75e5e9850f188d070e18580c6835b06b47bc41338266124ca1a41b987ea051a0d6cbb52b9607340d6805f026a2e1caf58b6d0ff63d049f440778c8e09ec42e80770e7d06b6ae58a1f182606b428782f118b106b61788be483472f442878c44832f1abc18a8703111245a4a3a8bf3103d06360f68f9e82e71bb499d940281c3414c2bb935b047e35c41cf954a817f08141608efc815b1adc367400b8092016c005401d8d1a4a04325801d0b560e4c389805111da022c0d68276803b192c00e80ad0b5209bc07040ad8d221a34342868f0c962e5452e401d8d1a00748258cad05b5007632585a901c2007403a81111936360200ec07500be448400e86e30c9613b4056834f0e26251c2fe80bf005e537205fc6e30e26251c3308dd0815b1b9437185a9084a410489081450f4a05cc6e88209241e02b46b08d6519e632d46af8d290b7a029c22040ad9ba21b9437185a9084a41042f0868d0d0a1b6434785df015a02fc3cd86110e262ccc2fe88d11366430ca6e4173854a1c1a056c6e50dc616a42129041220e05143d2871319360f2c9538dc0803b192c2d486e50dc6025c056801d082213b421240ad82e6025432585a9256607fc2f0868d2502017c0a287a50dca1b8c64481a32242063427681b9069e065c85a819b015a24342b083cb128e17f4ab891a129ba26cc05f93f90d7e0ce4437880d0f0e150c9538d6a837344840c68353028a1b9437181b9038616a42c3871301f630e41e589470bfa00bc0eb41c3828a070c37383230339070e372852e8373022464d8562831b06340dc86e50dc60444017890d128e17f4583418d831a32420d1c5a90c960386276842c80bf1a7403e847501c232745c380cb0346017ca708fed0ce629c48318785012a025c53d82511615017e0708c9d170e032c02f81c32b0a08040ff8c89232e13b46fd41c383861bc40708c9d170e032c0d1805f00fa1a7410b8c89071a536c98691bb05fa4b34843421781c232745c380cb0346017c23a956d0526502c68d80f3071a008411e8216852755b414980e1170e327406581c30de2068c23a869d026a3e0c79a41c381c232745c380cb00be1a1c0e1956d1a7632b40794515980608cc2804217a2ce3fa20e1c1c301c232745c380cb0346017c03e8c89071a536c9868217259a3fa210bc0e1193a2e1c065805f191237ec362807d29b6070c23a812d0a2a1c3a0e1c68725021a2c0708c9d170e032c02f847500fa56141cc81ff1912459c8cb94db185e2dec7f441a3834615dc94094a91912167401041a3871a280a070c0e103861a7442d847503461c3a0e1c0e129521a7442d86e308ea01f432585590386467411d8d0c8347038423a951f2a3a57aa070c47500fa192c0d8821724fa47a42149237071a03840b795eb03fe3224098813303464bd404c916507310386325821723d20e3491b80e115ad085e5cf81bf00fa04140b7821708ea01f432595eb2886429c64481331cb12e7e6fd838d0af213b40794ad788ea3224af541a38212536c0d1447588ea2b5c2d484ed23d12e6637392cd213911d656b84750c9606f464e8b87019626d468d85af172b0e4c1bf4ad795ae11d6031808701264574601930d072611d256bc1bd15ad2e4699387a320de44ac66c8e0f05e92e3623d80db25912e26ab1926686c308f4123816083ab1b7c7fc86ef214241d47fe83610f5a41bc16884f103aa00aca0d40c79712035416987a3212644ac3e480c705dd2e2603e8c9d02de067c9e042f1861a01f45c487c9212645a416992db05e12e267a2916f033e0aa45c3956d023649ea234c46918052d163d691e490731abc18a88388cef1fe433b4ab78d3a2ada4d0c22d134213d2580c6db20052a461738c0e94bb1a742d786f30d312966515808515e528b633082a3043a272a4fec6092ab126c67fd8068934f137429741c18382026a4bec2051222348a4a2d5c1040524465048a5d03e62b4a486c0130dce1c4c028808d016e42dc53d48878d76398a3eecd031a0d12260cd90a483431adc9e9414f834217840a78ba71f961d8c5188fa083432ea42448b45034226c40a78ba721b6219c84992d301aa06f464e87dc8a2b245c11c823d28160adc8cb4489829e2e9c86d886710e21f3c43287af2126366451641a1834214542449583118a2e220d0c14f174e1d8c0d08b890aa3144c2ab41a1829e2e9c3b181a11732052405880d50aa1162e44382d28aa306845cc839b0912053c5d392730a1a14445c892b1172912260d08b990292053c5d3858b0ec615441cd80b101aa4eec0f684888b1714542a8c14f174e1bb499c8b888a2b06845cc8577029e2e9c6ae95bd09d307b42f0888286c715dc94082411a02519c52c940527d2529418392ba834305240a78039174d053e5d484e903422e545c6874311120d8c4d8814f17321a6c28a8b450e16339c9ff858b17124214580850f229114565d484e903422e545c6874311221f3c444909306c626c40a78b99113a4fc45484363829206845ca84e906c613440d08b950a222ea43578515168a4d940d280d51142364c28d8b908a2b13445d481a1172a13a43858dbd171a1a1428e95910e6106860a781a1168a135c1738dbb0c061b5a0d0c4d7171a2ea435781a113621c24274814f17321a6c4888515160253845488ca7171e144c2868b891722122c2648fe31b92) (ReplayFast.packedGroup 6 0x14ec29f8f2d089e43047588045019a39a4012800100d232cc091827d2aa63c8212bc43302ee0114051802500aa0d6c034893513921cdc399854121ea1c643e8930b07f612f4260857312a5085e00181131d96040c74681771e520334734925f1e5a14fc4e440039e523c8c0668e69004a019479580031e4a0f7c30c8426800710cc1e6800283af03347348191a616525c3a9417d87e6104c20a82171e46384439b87390e6a015404f90f50ef205f47588e55032105f60668e6908b6030ca308c7f1a8605f40eb41918322065427e853083233c9402480cd1cd200047968b2b02f606b48c2902f04fa3a340c88c86842f033473484150ec238420f2c0a5247d07360609218835b12fc0d1c1d71e55065e0008ddd1e56044c7958ecb07be18640eb8f291e4e10c4053853b019a39a40bb89c91c2237bc0a4939508ca1dea0a6d0291d6103360868f2a80db5724169406b950a021450d4029a29a2602001c0a312c601a2000cf2b000202dc794809d00063c940558e1101663b2c0368f2300521d443f9921d0e6a44b4035406d87ca065c0a7406b813a02243b0806923ce068a001c19707be053a000c0b71e523cb4000853f0005000679680011e4a02ac708800300aa012405b8f29032e415c06680b71e5210d40cb80b51e3a0a0c13f8f211e3601ac3fa87f32216487439a806d1e4e0d6c9e4903307f212fc75884dd1d1a0bec864406d813a022c31592131dd2076c67c919504a60bec0a6806c819b3cc410b8055009202dc7948197050a415c0014001835a3cb405b8f29086a000439e87bb03990006796800103ca3c9c1b58087016a02cc78e8ecb050a09fc7988f1b0c56410490987611dd239a406681db276505360a68eb083cb02dc7948435039a1fcc90e873503ca085e05a8f1c83cb02dc794828304fe3c8478d80ab1c2207947ea8f2283cb48bc83e84dd09d605248638eb0839b065c05b8f29013a1182000c001035b02ac708406b832e02dc6f28f2880030004001c0b31d95000602a80b71e523cb421a8197011606b43e88bef0002000c05a8f1d039a3c9c03583fb04a6097c12b860b1dd233e478d41cd809e18620d6c197016e3ca404e9192832f065c79541a39cd2068c7934197816e3ca40468197035a3cbc1e981cc835b065c1e585c9035a3cc20e6c3d71e4506b605b8f29086e065c1e5809d0c323c9c02d8113016a02ac0818ecb1e3a384474681ad050a01140bb9118832f0f2c05b8f29013a3c9405a80ab0166012421983cd07a23c747088ecb1e463cbc02a81ad0e6a065c798828503c9065e05a8f1d009202dc794843301663b2c0558e1100aa06b43998e5d1e421f4439a81971e5a0734793835b07f6182c8ef41cd816a3c740598ecb0156384402a8e5d1e4202746958d2f039a3c6c13f81e5a30a05dc0ebc1031d19065e0598ecb02f6065a0e6c62b05ee0dc42e291c2835b1d840868e68832f02ac708805501663b2c05a8f1d016e3ca42198049013a06b47938365021a040c7348e8d02aa03040cb87370e661ce487a8e5d0ef2486479081a922523cb20cbc19700ce16a477441ad816e3ca4219804906b602ac70880b71e5201540598ecb016a3c7404e81ad1dd2484c399873d0fa239743dd83fb1e42182c8ef8f2d0a7e40920d6c5a90c12134402141a38292053475880cb2449065e25787611cd104a6aad812880e301c40cb81ac80e3572c0388253032e051c6094197839a01c412995cb176a06e40cb8c13143e068c4c4935d0f790736ad88577032e01c437681f3206e1ea418b8bb526b608b413282ad143d06b6ad881ad032e01c41dc8a1e832f2ed40eb95cb00e2094c0dc81cd04ce1bdc10b840b026615f431a8b77045a1aa40cb95af0d7a219c84991692b9601c412981b9206e0794a3a8a550a1e0e0a0cbcbb503ae085ca94864f039a037c0cb9158842f07343b1807105263a140f982168527572c5da807104a606e40e68c13254241b486d4267839a037c5da86e517ce068a0ebc2672b61065eae58bb500e2094c0dc8293062a0734ae681971112075c8b494c484cf099c0e694850345099e95081cd00e2099c62685eb212a436a133cbb5254229f40e6850f2b8608ce9b48bb0839b073451d8bb50dca1a7438584e6839b07340d141d79886143c5e741cd976a1b940e68ff71475073651d807103f22ed412995cb0372191460981ad045e073418488e6839b01c411795cb176a07e437681d70552314c0e681b326964a5c3d4837702360c5c3f7826719b601941f98427190a141210bca4f0a1e28da0f2ca110a1e283a0ebc07103f2050e0a19154839b227403841ad97ba143c62840719ef21934ae581ad03ca075c20583f51806073410b844b00e21a0437a867f1a8a2ebcaa188270f2501c62058c0307ea073410b844b00fa467c09986e50c9a51f41a9935b29ae08fca488071059e0da2038c64d0816550c601807d2ada01c454a823308010d4e34a86870b0a18a41b49584842f01f48cf813308161b943268d512a6e18cc34986950cfe1a1c11d94350a2a0da454041e5835a572c7bc8475042e2f2406f81e483af085c0d681d701be28ea13bcbed1982300a0ebc1ad2b963de423a821703ae1d8c13b429396462c1213bc217035a572c7bc847503ae06f4a448c9c842f3de40d68aa5176908260b7822d25dd07fe09a82411711)))) (q (q (ReplayFast.packedGroup 6 0x3274af6819f2a4d033651488c1117e281c505942f0199145636f8b8c851b28e42008a5114820a34ab7897e89ff25fc51c80db148210049a68a50851b0a3451481bd09090a3651c814f14ce1004528828d1481139e404880b0e522094a79446b942e44745034401948213fc5338401145214545248a4109ce25fc2868529142e0c4c235930483af11c40eb41e582f207922e4c6e5173104a69ba81288b5718fc58a459fa2be2a4a2cec69f234d16562858c808b1f15d461b447188e20fd22bcc8a50c2515ce4528aa08ae319749214369828a1bc43c2894522e60da4103456d9aee24722abc63b16ad153609b88d886ff0f9c1bf454182161fa216ec6df05b914c649190fc825f160c09740f58d6a03d2294c4e712fe1454524850d080228a408f830b14821204838852114cd145653384e712fe1004514851514724c9c06d87a31cb61e9c7f28a65033e337438484d72469145653384011452463426580d505a6396c3d387a314ca067c7f28709246a3372273ca4109ce06fc25784ff94ca299c2008a29005e3f84189886516aa3f9429085cf149112be38484ae89fb4b943898bde89cf299c2738401145206fc174870927fa48f426b851720f207b4a178a5b2892471a273c40114521abc18986db029214ec46088bf14c600bc532923d0a2e41e466e91d9121e3aa4450888903a205dc0529093272a0b4c3bb80c10056481c38c8571236904de09b8bc488031c340e4840105ce12be80a84d72882157c1f6888525e2003c81d440194ca12bc51c8a3101ae1002257ca4108f212bc4bf80db09c7144c7539326895f12bc3a68a64895f29042578d4f12fd12be35484af0e1a139c53187630d7a219c417884314ce49e42858a490dca2f9c52d94cd09c6281a273d3ff14ca037c55b8a5a895f12bc260ca5b142a1b8c23a44af8c721a748d386e3003a3ec223ac63901be3fdc532446b8dce18e49714465a3b62902230d11b1112163c9a043fd85ce0ff222ec6a927020c4c0f6845c803b1bc400e445d9f3e1caa220c2cb2a7d10ee0388557178d065e3ff8729032d0ff6385912e855f0c5455a4167872211bc8be84c7055e2a0c24593bf02ce0ff221bd55114cd10d60f9901b206d10c606d8bc6883731f41868b80882310540b8440181be296a1ebc4b109721a5c246861f29910ee62b4885887670e5c4e340ad8bee02b21d8d0810b590dc651a903715310dae4c38fc908b90da600e8ff286cb15e42d7435b9de63c121a9c11f1721097612e8a5f03e62b5218ec6631402069447a431784f6578c03d823d00410bde2be9586859f2c0c9d040e5ab7a0e6c45280e4855f131c6eb846a852713fc30e428d94ea4eba133c6b107624dea12bc6bb145d092e34e95b8841308e418e830283af1924372869d00be06e48d3802e835b1a9c1cd89c720a24c5422d83f320a906ae22d95f68347083c000419788f6167a0bec07d041256120bac1570ec904960ba812502fa2b447e48a5a82fb05d4502812482eb0494102874505d202141608ced21f6296a092c2c11e96081448882e91ded033e9a39202819b227484987c90d5e1b6c3d1875d0f5e2114a968b612702210483c9049231e0a3c15781850976110c29e8528800f022c14c920a800300041338eca80070bec8044001800e00040014007800e3c941ef8f2a800f0f2c0038f2706b6033c0008f290a7e029c21d84610fea05d488583b280030004066812502ea51947924175835a033a092c3eb1e5503360d190a71e46033c0eb8e110e26033473480c1000e3c9c21d83cb07ba095c79240cf9e563cb406781750007000c09241759e5a033c00091cc800703347348155000504963898e10819f0f9426a83eb019e0fbc79180071e4e3ca405383cb1e4a3cbc0928eb1032a1d443fa87f32216487442f922f13be13748f0412582d2001c7938f29014e0334734802d06b610e4024805b000234b4061814b000638440928ddf109e05f478e8f311dd20a6441e8ea50b323c843e9947919061c443058f1b039e09b41254125829605d406180a7005a0d6c024805b0fea1fcc3fb910b0fae1c6487687792792217c1c0856d024a12043588595035615047fc417d800e3c9c0008ddf109e3c7479882992281033e1ef80ce829b566c29740cf88a60f0400080cd019e497c003842714fe065c57884da819f114c2a591b2800f001c70882671d9603347348155000605f47954007800e3c947aa8f2a800f099c76584151e52053479182931d62015c0ba82cf05ee033c0038063000209f404d819b1e420a4414682831e623c74315826d1a4a092a17bc0cd04ce0a4c0b541218c560482167c3cd086601245e04293819e106c7958d2b1a5e1bec2a690c0819f1054794814d1e460f3421982671d96029c796853f08c21fd48858292800f1054794814d1e460f3421982671d96029c0668e69089e100c79682cf02f614fc0d584610292052c3f88eb1000e033c74642cf9e560b3c7aa8f24859f0534791877722163cb4149c1ad1e9909fe26e841084cf044c7954265879a10cc12bd219097e085e3ad87df13a1053679580cd1cd210647088413000605540898eca80ff003c1668d5300fd000e0668e690006030474680c30299000e795800306ee3ca40668e691a5a044c76581031d1a085c792843304ae3c9c1328177139109960318f290146) (q (ReplayFast.packedGroup 6 0x2e8a407c7d311f1172603e805700aa016448185c91be647fc6fc896d061a23ca405c8fb12620c344714807879a053a3fbc58f12a917264a4805700b204d4481896d11e63634186892f0f86291220ac69b0e1210549fe85c91fd91fa670b8e4f0b7a38fa3d2d2cd25ea3fa22e4c05b00aa016437386e50f4a01f464585c919251056384805b00aa01643f487a5228e322c6a69143082a48442b047f18dfe25b23f4ccf725c51e6e3cd89690fbf135c0e445c9a5ea17220a2c1450f491eee66c880f1a0d17c6aa08647048217c23cdc9490f361eec4b447d39ab649923ddccf70f760724268891509b2242c494870b0d36250495587c124ca46a447247bb8392134467b84d905ce1c2c34d87bb102e1f0c93291a90f76204c405880111c2238c46f847b0a324dcc7ec88eb164225523ddc05700b633647ee89128f3725a4385869b19ee51f23c9c77b08324f8c6a4477b8482191c9cd8617109a18ca1ddc6bb024901dea9b80772b820eea3adc06100c602440498eaa8ea701f45b891e88ea3464413d4745988e30ac6368839165d1cfe9c58206870f018c1c3473d8cde051a39acd7700be4f5238dcca119461bea383c4b9006e564a0c7c18f205919ce35786b51831072617381c88bbb27fc18045cf843602649e644d38536493413a44b583e607dc5684375808e51520f1c21d03c6534a1a5c38506e907261a581c886b73f047eb85bd1e7d07264fc81c9189a1c2c81089f90ce607241ad85fd18ea302c28e8e771f2e5094269435b8e16195434481c90e0e12d433989f906b6094c10285cf18c2097431f8d1120e9173e36d85cf188218fc83a45cf8db6094c10286870d12206c6008a570a3a07cc4318f050c7a14bc4568c5c896b12c4038435b87d20724339870b2042178432a86a10d0e1a2c4fc873503ee177416a88890f521e8c3f3912b23f60d6c6278ac3189612d4593831505de08b48818fb2896b5504680887319f50d6e39a870b204217840fb867305aa1ea43f391fb0f561fe42ee88890e0e072432a868b0d1227e439e8cd306b62b6c6388bdb16fe12d46e489eb10ee173c6198d7f15462cda1adc73503ee1c2c81085e10ce6177444482d50f561fe43d487e723f61cf46698707039227e43a1935929e20c2439f820515321c6c1ad473f8e1640842f081f723f619544fc8c6f0d1633ec59a473d83921c2c32a868b13f230345548c090e7a207455288768e7b0c2418a8cfb16251cd64fc8c5e8e37372429747078e161c1c81044e3981a2f6c4f5847909c519de4f580db17b510c621889d48ce70354339834b13f24b044fc834b0cee2f62383ccad19960d421a5c70b13f20d2c36cc001095f083c1b941c9839212ba353c20f00020d2e9c9924d069519de38586550d125042339c70b07fa06f41a88119052e02d48148b87058519762f2814e8c5720f41a7454da1ba4c5c2a641c7838e11cca2746299f5600ba30fc0930afe0aca30ec2ad158d184e83c831323b2087c48745cf9866120460643398672312a2c8cdfb0ff515ae0988acf07ee1914a02884d0c6114a642382d289ff1a6c384885a81c3017c070418d8d52418443482d1031a1afa260c51308eb036c200c1f705ae2d4c33b87aa86e711d41b943e988d60754173870b051a10045288a4108ea28e40d6897f07d250bc52d8b2114c2069c06a8cd30ffa201c38d8a670bfa252c0a7447588d607541468a07035a25fc2008a510a22069c06a84d119be299c344881b2902296a235ca6507eb15ac0d34373835a13fa146c1a701aa0b4c3d6887103aa06b44bf840114a214440d380d514ce1b6c83a84c103aa299c326801d1fee34c453241d594ce100452881a701aa06b44bf9365145106b62008a51034e03540748a39269a29020d3c401019a1a7c0d3828d03aa52ec3858a6501be06b452d41d59482100452881a7051a28a41fa8a490a121b7c0a482eb118222fc35a84810a320dcc0ea87830f6203d21b9c28d0dda28a42008a510a32299c18988a106e62ad2232c6f715d605c20d6c401034e0a341fa8a49019a29440d68a4087eb36140dc428d87ea0a3453243f587ea03342688cdf0d1212ca1fac97f080229440668a2909a2364c5248a410a32266c53342f9a42a04920d3c0cd142e1004528828d14ca290435a82f9242a296c1fa8a2909a212cc6c9847714921424a4781a714cd0fd6066921519be296c06694bf029e1a2434286b7096e562c23a886106ee50bc0b142f983da290450b840114a20b443d18fe529e2299a146c0cd010a56d452d40cd94720334532936112fe0a34514802f1fc23a14433887103da45a43e795ed08d610049b0897f010a0fd452d8a49238e0ddc69b428d819a299451c936112fe06f451c8401019a299435486c110ce1ca43ff916914a24d844bf8a6722a605ac524811b026a207c50b40cd880201c451c8a51118222fc14683cb14ce1b6c06686af05f22a442fe8a4114c2296c23c851d0ace446c8da83190636202441182670a862f042a240cd8802299c51c8a51145203344bf81a501b61192066c28d019a29842fd86b71452299c26c86cf0dee290418986af080201c451c8a5108f2147488d90790e6207b42c8951914b50336514840114ce0a340388a3914a21aac0668a5b0bfa290423c851d062641e4398911b03da18e4a0e40cd8ace28a45338313019a) (ReplayFast.packedGroup 6 0x43540f68057007e05bc0a2832d015d00fe86a81ed007e45a400186a90d7e3e7c03c4057a1aa000c0f680571f3e00fc3614057a1aa235c0fc8950807f45a493288f321264cbc01f40538c8a10140bf862e807f014c0a28003007e424c19686bb05a6035417c4053828a21c43e7909302de014c1208acf265e20ca02ac0d50af100fe4328fe522d205bc029803f00aa4994470805706c6246a02bc085000501564328fe5007e1ca4001805700b6336402a8109010a24ca084c16f0e9e45a40018079810a057202ac03f00be05bc2bb805306c601e201fc15b007e07b40c4810903da1e540a280030d76015402c8263055a11aa0c4c795028a015402c88cb04c60ab4459415b8f2a051402a895102b6232c8cc88b282b725443ca805500b24964084c05b00ae1ca466c88cd22d21da40b7805524ca341c4648471112900fe39491690ed2000c02b805b00aa00fc3ca814500aa01640848e57116504264b6805b00ae1ca466c800302de471c1c6839f0aee45a40a2832d00a624ec0848d7127d21a240ad416f80060514196802e82b7000c0eb95a7125e22ac6a78920828b000c7f08903028a056a0aed26511d5056e00180df12a1051643390930ed2000c0a288d7206e0fd20a2c05700aa0b4416981ed01aa017c90a88ab1a0e2482098c3630cc101e68b4926521261da402b8055112e0b4468381ed1aba238201fc8cb24ca341c66c88c9112a075c46640038f36240c01f800311ad00fe01f879b03a901060f98372807f015402c82ad03e60d7a001c0410006015c02d805502622504458803f0f76249a01fc96900f204c44a68709000622c402089410a1a015c02d80551262120427a815b102e067c3b8815d01aa00fa098c079129204c49fe8968826325a438481310082016c02c8145109621243e1880302de06240d5850d263106ae02089690d361e6c02b805911fa3634a7088e48313192c4b48709028a212c3e1869b0f3646a4084416f80ae016c49b84f712590516aee895f12d2016c02c929312aa04ae35b85f712c101e6098879b0082015c02d805500f2250448481a502b61204498407980ae016c03c8cef0ece41bc279893b0083051402089690f3624240b7894d0e1204aa0b7ccef0ed64184169932701aa4edc493412b8256010447c89690d3653820a2c003008222c2095c13112d204ac9dc87d28257010402b80550256249a020c79b0082240a095c7dd24c9010602b8059025604c4677876722563634020874f11e504c600188aa825701044b4879b025613fc47f412b80821d3c479805700b236343e0876f12d2000c02b80551156252468389210992035483b40418082257a084c05700b223cc6c6890280830424020926511e50426020805b00b21efc3f78d9125262554479895112d2015c02c864b287e07b494b40798f36240a020c79b120625a400181450c9a4b8c03c84930922010203cc079021225a400181450c9a4b8c166813d222a2a6a084c0790a2e25a400181450c9a4b8c08480710082101c1c58bf914d90426001805b00b222ac4a4895f2be601040d287711ac620ac4a881ab0a8d01e64b48003028a1934971932d0a02101c020c9690006014c02d8059115625244af95f30a221db46b187ef12a24a4c64487f6807f513c2658c232596107c209855f1962335a001c9690f3610544818003007e253446783131dae22e201fc003120600fc03c88cd00823b5c45b407992da0c4c02b805b09e61ee494c40418626250201fc03f000606e201fc05700b200fc4b6890311e60bcc356892e807f25244b6851d125d000e084807d007e335c02a805b00b2387400180411c6a36a4a7d404180b600fc02a807d025639142e48003008201e4721412b80fa015402d803f0006335ca8a8e35021217248648de90082390c40584bf1c7604ac02a805b00b2535470e412b80aa016c2e982d91c2504262e4800300fa00fc020805500b6026466b90c91bd2390c9798e35021211542328e3a8213016c02a8e4300f2391201fc0410006172403e869b00aa00fc04c809708a21134193816f025643243d2908724721b8c31686990d6e04c44aa821d03621fa201fc0030b9201f401f816f289a04241cc91670311119625f880a83133fa406591651939042604a829910a604220b7c0030646015403e80591c46010470f80030b9201e470d403f8082000c2e4807d00aa4b4401f86b706462554a1e821d02561fa48648464807f000c2e492d10d3600fc693812b210e48e43d286e32a0504ae02080030b9201f402b80551bfa37fc03c8df8807f010400185c925a201f402b8055259a47fc01f8dfd1bfe05bc6fc86ff01aa203a01fc97b2a6e01f40298189025605c4010803f01fd119609881b19016015403c8e41097e37b2098c0551c6e38cc6f384bf125624c428d892880f31bfc405894d0a322502020c5c90a5d000e001812d03622e1a001c07d00062e1c0b7805700aa041c6fb400380060bec4a18398800719bc098807d0b92000c02f930f0082022c38b958507324f8c10382990ea64c844b84041826201f42e4869b29764c3c23491e9232e01e4020846488d3000c987841310f6321a001d30f00a6016c02a80590852387466b9575047a08e40968003227611a471a8e45201e1fc472145c980fa014c02b805500b2172409a8cd71be608e409a816d0806))) (q (ReplayFast.packedGroup 6 0x3eac00140578d362cfc3e88aa31875000e001867f0df205f485e869d0cf61a6c14883bf28c647143dd8057239e081448880b91bb614dc6758d1f0a7e346202bc69b0cfe1be485e8683057a44f45a18b3f0d3619cc34f8be300e219fc34088ad177e231c2c4805683271bd4340834d0336064c3e38d828f77000c34d869d18d10a4634d8c568007000c34e8179810a3112001c17d07960efc34e8cfd0d3e1aa434e80850d8221bc40680710cfe1a04456879b209e15146748b55014e0a440bc894f000505f60be8763077f0f7c6e6417d8f7e0efc7d5817c877f1a7434d83bf0f7505f63df80b502f91f4634d89f282fb1a7434d869f17c61f0400382bb013601c46bb867f0cf61a0c333941f0bae42cc14d895b167e4b5446280d513e61a6ca0f869f00e21a746bb86ef0f8605f23e3c5030f351f0634e869b0f75001e34e867f0cf61a6c8e7920905861e5400394628f7f02d43decb9722ce1a7433f867b0d36026c00387bba8c61de22e9c097011a026433f86f91eea174a3dcc67f0df229323d2c681081a14023d0c69d0d3601aa3cdc69d0d36309a0e9c79b172e1be40e991670cfe42f4751479ba2ce1a6c174869d040a343c47a894304ba0c4c6b745258cfe1be429247958d3a1a6c4be47798d361984a6e8dd88d4f318c3288c6a8ba7321c3174525a17a00ba25ec23b217a214a147c64d00fa101c1c2842a81eb0c4c23c82d30f56424c3fc87c909460ccc28983130f621f24444904901ea0cc466e92df051e0294292844888c31e0c37788890b910d762d986a6818b083c9c08b6104aa184c420846100da0aac1588657018a174a064c1f70d560954107831306ba21049c084612106196432b80c907f10d7618986ab0ace43c45b08889111622440fd81f10b2e424c8da87b3102a1f3c2df82d3018a35b4199835d097a05dc22a47718dde1eb43c188890f621aac2b38ff925be0b4c1898d6d19ba214458080c50cb2195c25d83f88edb11ec28d8aab24510636038818d0ec9039630380e4887710ec4e944e98aee557c2bb84e9182113fe32185770d76095c30384fe8ed701c401c8fda8ed301840318b5c8ecf0b2cab2475381ce178a3a4ca9d0a162aea3a3c59527622ec239cc117001d095695b86e92769008e45e802304aa3892210c62d03e6108238cd0370e311cde2a8922913991c6654e855113211c4636f934e8cef1784aaf8ee486fb01c41be466f93c215445e845cd8b9a4b72084c10914b518b631e907e850f3a5c60582871e7117c628e86128ba706141af45c9a5be337422183130f9e1eb4397833106660b4482480a502f610122a3d037204e45d2271c67709c50a1e59d828683cb05e414181e50ef20be2270c48d09c113fe1d8918889ef29dc31e8b38803b007412544f58a422f0a264cda914f511a60e291a702d61e144a244658c9244da230c613108212ec95b400380062c6a22ac00310f9113600188308893000c43a443980064e3a1e7c003079d10be0019472883f000c903441580061faa202c00323810fe6001922286eb000c8de435f80061e821abc003211d0d260018710864f000c3a442f980063232179c00323090afe00187e48543000c3a3427d80061c62131c0032189096622b947084a31434895906f023e268417a41d7a48e134a0eac2a1052a0d220e6c6010096180a0e5c7c328e906e65b394708363044c1f841ab862a1abc23c851d0e86118491541898812307a0c3c4d1039105fe59086f7287d05be31f900082b718fc0fc8bb682834c9c06d9356824733545af40f1810a30a2061c08b011a2bda051c73d235901a606d8528809713640e44023917a461c12c8ef6801f072c007804b01663b6405a8f610e2638c473c80232aaa32fc39c877903ca3dfc0348e95023205dc0ad832d058901a60818f9880473d84718825304be38648c48f06801f000c3898e3100a20a9c0198f071cf2003c7ce80231f1610fc0bf87370eee3e6408181131d2a3a2c76c9555018212fc04f8067197e06a43d08f6104a60cb413e82be80473e640078f9d00a200cc73c88dd1f0a004c00887131c62044caaa83c10c32401c0518f911f2a03c4760400f8e2601440198023001e3e640898798804739e40c39554801f0144009816f001e0f047c5400f80a223747c28023001e1c4c7188355030e3b6404f80691d8206540a08e8709ba3e4421c89b107f101a600187131c62014400888dd1f0a00cc73c81871db2027c1aa82a71e0e008c0618f9902063a54034873302463f447bf90e5000105be22984491f1605bc7ca418782263e620bfd0f51f32040c0e68e9482df23744038f848147000c21780991f0a38c4226845508a6111c7c88f9d1f2a0d5c051907d0e661f441fd860b1ea6094417d8f7f030e0dd414d800082bb1d44aa4415b8e26043471890df135639e20a2d4830712181a084cef915a1020e0d18a4281031abc937407980fa492a02dc2410afa0b3c2f889f080b32acc99440578dc24dbc4a98ff90f46166c168403f81aa05f2002c57d26b5000e00183f512da000c0a2803f10ce05bca8d89550afa001444487c925be48843278d0111ad00164798059028a3e9c3de906100061f1c01f88670d521afc3d8935304460204002808300ae4cac44e887880af016400181451f4e1ef40c6803f10ce1aa435f87c70f624d4c11188ba807f) (q (ReplayFast.packedGroup 6 0xc37a86811b9e359c661855b1b9636fc6d58285088601140c280a90f0e140430c83cb06ad002600383a500124d7c02b8dcf1986372c6e684bf0b6a302a02bc009009e0f9408b80070006362c65b8d831af2361c6b98d59050a061405483ce809f1bd434d869f09b6044c2b040098d3a1a6c004800d87de1822004c6f51986156c6e58dbf097e2fec85c81111af9001e003800d0d3a0814085811100121a6c34f8be3193a1f4406d8178801b001c08b800d00120174457804f000e000c34e869b0df234746e683ed07c20f9c6df8dab1b42244413d82750156040414f8cc3018209946e5883d02fa172c858400d8012000c34e869b0df217840c78d1d001a015c488418f809e00241ec869d0d3634746d0859918d1003669c8dcd0cfe19ec34d8dab0bb60032027c0030df252743f18007022e3474004869d0d362442004c0070222002402e80d5031e013c0038101022e000c37a869b2212528c315418f8012145c327869d029e063c6749598831f001c001869d0d36045c6b38dcd0c0a1c4ca4e85b30b96325c68e82131a7101760c7805d000d063e08b80068013001c0048179822e01760858ca48013017406a81710e26001c08b805d01aa05ac004817907960f741f19029198636ac67f8dcb1b4212fc985843f042d0176003805d0216063c1f58ca5000e042c34f864f00061a7437a869b007204044f2910924d634120c7c007022e00240bcc69d1b7e42e40bc405d80121a7c003869d029e017408b8dcb1b7e063c85c8da1178e00dc50983a312ca007c652853101b63eba0c7c69f0d3a36fc85c83d3178e0dec21d4009800e1bd408b855e800f00240038d7d07be361c0018d590d3a19fc33d869b28c60dcc2ed82251872343a02ec0b729b10026004869b0d3e136c6be40098d3a1a7c0ca8d790012053c02e83d307a235cc42a8d7480bb002434e869b224d002600480071b0d00261e580031ab206546bc80a90a761a7434d818f07be0f946ba8d730866002423380010fea30e48858d0f10be16642d9805d18d1063e0018d59032a05a437a869b0ac6156c059818f05460004111846a832b06541f58d7c832b1a7434d89fc83271a6c34e9558819f2f4405cc0db13c1018625a837280bb19fc37c8763145a54d202bc29b04e900362dc8c728007015c00182b9000619fc33d800d00ba4f140099016801b0184001869d0d36439c3028db10e261854006844b20210186001869d0d36018430284fb08463732030c05d000619fc33d85d726be02d402880131c01017600194a080af000c34e869b03f900360a7869d0d3e1be46e383cd1b4a284c88f803714dd000e001800d00c2005c02e8cbd222d000e00180570416178433f86f90536477431881930172033c154869b0d3e30545f18c7703ee1ad423c86dd0ad2089c3c4875e819f1a6c34e8c6901731be433f800300ae477414d86310e0a02e42f0869d01be06540ac9585019d065600180570d3e1aa437c867f23ba0a6c31880b91f5601c434e80df18ce33c20c9c69b08d5015e02b80b900061a740e640578172015c001867f0cf606541f083ed0bbe451437a834d04b21a040c98d83208614043cd419581720cdc001810107de05f66618d3905b2365205cc0b9052a1a6c34e86f9024a09ac81e40cf8d3a1a7c33740b997360a6433d867f00061a7434d860107c2177a02bc05722ca0a5c341869b05d235bc93b916505fe149451540578682000c003c3ef1af9000e05a867f0df2001c85e82c302fa19fc37c8007217a033c05c80030d3a19ec341869b28c6176c89e87050536001434d869f17c62efc0ca95850fa2036c02b41959f561e6a0bec007019e02e400183cb02fa1ee42e98dd30f4a45143cd417d8f2a094c6d8867f0df242f4305867b0d064b7489e817d0b66176c382829b21ee348c6aa81cf033606c46cd828905da08d4672878f032a40a48858dd3076e33220d8c3371b0d066e34e869b165e07dc50c417d8d3631cc10d90111a7e16f46ec4007819e02e400180070f2a0aec0be87c10cce4d7a0bec0b90f2a0aec001869b0d0205f410d935f0896114422b91450a022a146e9417d8172000c33f867b0bb61de2003c0cf0172000c1e5869d0cfe19ec34d868128c616cc2ed935f000e112c2288457228a14045428db91b5a370c1da87db0f2205f461c8d1e82fb3a946d183e51b95001e001869b0d3a518c9af80cf0172001c15d8666819f02e43de867f0df2033a05cc0b5000619fc37c80b91f5600bc067d0bd058d02e634e8085188a02e41bb869f0d521a7404286c110de2034433909300e21a040be819b08b6413c2a485170f42067c2808445019e28fc9b09037137e2a9c72f85cd03a600ba067c69f0d521b0443387ff00e2033c806419b8cfe1bd437c83f10362045c6c38cf51af21d8c29f90bd1b061ee4a388535069a459a067c0d50d3e1aa434e80850d8221bc40680710d02116c82785490a2e1e8428e819f0a0210444f240b98d52021436088670ffe02e40be869f0d3a021435486c110ce1ffc8b480710d061a0406792290952301c5f580d501b626fc9f98cc715364ddc588417d8d3e1aa434e80850d8221947f2886721261a0c5d58bd514664bec67094f1206e193c1848b05152e4d7c67d8b4681731a7c038869d178e411c5fb40038cfe1be40be90bd0006459c5cb8ea28007) (ReplayFast.packedGroup 6 0x37644189570e55034e069800f005e0c245798cfb0d2e0b2c16691e30f264e42069c00f029e00cc0178123169e24045ba8fe11cb6219c43280d901ba424c3ff87af01a62bcc9ed8b551a0a2bec5608517030a052a069cfe110ce2dd436d802f01a611c4003850b17ea1e0a0a5c64f029648a4290837908a9052eab380068247048c1dd412788861122091c02f04a6191c0918af31fc2219c4328871212645a47f287af0f9e0b4419881ed055209d411682ef11d22cc435485c927b62d5483982110899048e1298fe110ce21944388fe50f5e1f3c069891917aa1aa46b685c90ee64b7c97c8cdd062641240c290730422195c06fc0a504c5034e01781ff000e142c0cb40c58a36408c284851b253251ecacb8d9706360c64a1d845f085e0be409390ff07fe13cc278860f090e0fea03ccbd1264e2782007c6bb03fa003a025c003038a279c386864d02f201e47f6807d170e3eeca4a8785040e4bda007c6bb001e045c062400f8d76034c3899457001e0404088804a81a7042c0fe80c58c12003a04fc7510041012e1968e4b1d3e3a047738155013e05dc0d494970ee9001e06280df000e1d3406980df000e012c38581bd05ce0ff4242824d0efa05945c340d38006001c06f870b297503160628b5e8097031406f804b16bd031609180c501be059c61e80070336064c0be84d701a6052c3a4417d831e30f2091c0df187a1c24091817d1479066e31f8aba8247031461e832d0245031606f8167187a001c062819b034e1c2403880e902fa28f4450819f1939069e0d38313029214ec26b923d02a6145c16891e511424764754890f014a4e543bf94988337031406f8167187a0c4c35780070ace066c0d384d7247a054c069851705a6446c24d8bbc834f01c47f78b7e8337159c384807116fe11dc3c3911a818b059c61e8587000e064c0cd80c50359066e0b3863b0c72001c196893d186a30c40e1807d0afa15c458f84bd174609045c380e70ad5064e36d819a82cf30f400380df03264ab41cd800701be064c0b380d396fe1a5c2688709037e034c91e849517fd059e50d81668327064c61e81b1039a2ef45f88787269a184c06a81a6839b30840d8c0df065a001c91e805f0a2e048e09191d88327064c60d8c3d25fa059c61e4193987a037c003923d0a2e059e3098a468297054c44e414186264362078ced706e5037e07880df18762d7c0a0812308ba30f2078c0f11875037e61d80df187630a40a584e91852050455d80071876053c0d681f302af17d4441414b987630f43b190db10ce424c61485a70283017c00340a9a1b6219c8b49139028251d201cc1b325b1001e01c8c3b0326135c38481b1000e30f418986af139a2e3c054815305a6052c0ab908282a70c4c3d190931fca1f246ce8cdc82970b4c16880d5043e069a054cc3d0db6001c4e688c5177a064c26b87090d5e06c41898b8f1fc624f419891d90f921f2c28b90930f66156c4ac928b05a635b444083c5056e2fc40a98c55052e3af2003c0070152048c5af8c3d1576149c1b940078072064c00387091875001e0bc800681ef083c036400781522d7c01c8c3b01ee30f40a5828d0c7230a458f8c310c7607dc18586af186a4c945c9857d000d052e61e828d018b1ba461481f7018903de0c984d7015a30f44e68b1f051a30c4357830b28de083c036814b2105035e1bd814e807302a45af803902ce30f466a845c8073059c054802f295200e41298bbd139a353c06d836301ee2c7a01cc039032630a45b181930c920e6c06b84830ce106c60548b5e83371dc423041959f3e522490a4193987a02a45af818f86e605f63c3861282f3000ca7041418c9e0bda054c0a9028230ec0b3c039185105060548c3b139a55745a48551177902a60e484d7015205045f8956f139905060c38bbc8153061c03889c5178e05045f4405d82ce1f62027c5850036091c165876726b64c7a019c03300722dca019c03918d600bc01c804f00ba05e418980a9231e029430586a907ea253c11182ab006505e63b980a98f9621a47f0405d809e0c4c01786a90d7e0c94866886510e21ebc3e78331050a110c189860b231e05ec052865b00af1f143cb832706ea011c16f404f8b661aa435d946307ea1afc43287af171500ce58e9083121e110c32d817b0f2e0a82006c0a5001305ec13140078c1608b4318864f22d6171c58e40038d3a1a6c0018609000600241f781011af9000e00480030206359c6e6800d0012040c6e680070d3a19fc33d869b1872224a004c69d0d360024019804f03fa3732027d4a10067001c00480030d3a19fc33d869b0df200cc1f0860107d2177c61c8d1d053607cc0fb827515a100ce004869b1b9a1a74a3180070006359c6e6867f0cf6175c61c800d9a3a08941f44009801a0024003935f0d3a1a6c08b94631b0d00361f794a08013002437c83df243e497c30c854b08490026006800700061bd40048117022205e46e78d671986372c67f855f01820a14221871507f212fc6d5400d800e0034004869d0d3600cc1f583dd00ba3732019c193001b002405b83ed09da000c34e86f90e26014413d8033009e045c08881791a3a325c0068cfe809f1be4001827b0d3a1bd46be8d0f0e36323c0898cf5001b05c4a4f40098d3a1a6c0048057001a013c003869d0d360f7c6d8805da6be518a02bc009000e))))) (q (q (q (ReplayFast.packedGroup 6 0x65a13ec501000d09c6920800684d72dbc2e48c6084cb3b847e7424d849a06f403e86f30dc61b9c97b878502d909360de82650de206f437286e7069e01f4126426584e20da40b6426380be012a128c6db1ffa47bc5474237a64209043238633209a267211ac48126b224fc444811b0e52466c30b4233a3a6001a113c7632159085e326814a8427036c54e420b931a0ab44d6403f85a20b4c0f6803e81cb00f40724003800611a20ffc0030bdd00a6001802883cf000c7dd41df80063ef20e9c0031f190746001885a839b000c51041bb800642220d8c003299d06b600194ba8353000ca7c41a7800643aa0cdc003046d063e00185c4831b000c999417d80063fb20b9c0031759059e001855482cb000c1a1414b8006469a091c0032351047e00191be822b000c88040ed8006077a075c0030ab10386001901881bb000c37d405d80061a6201ec05d007a13343db8689297e1c2436a8bca80bb00f41c892ad00b901ae191828725222ca457a85191e79017601e84cd03921edc246869708ee52fca738d3d072201749298c0f256601ac1eb899901b901ae06a87870a5e001c19186df1efa4a445798a0d240a2bd202ec03d021652fa01ec05d25ca03b4a9180070722133ca9284b101aa11dc01e86390c921934322806b13b61b7c85086ef0eca44ac3d680e101d60b5c0fc858d27062aba075c78b01d61ad455740eb8eca2044850878b0aae2b7a070cc6513c62cbca498ad280d7001c36f8122807b549406a805d25ca03b4a918115007a1aa403583b3224501ae5938085000e06ec5fb89d3023e31244928ab4807b01741c892e52a4a03ac01e88c307e6133c258847701aa548c0038509029601ac070414b822a0ecc5a44115822a548c972805d13b60e44a9280eb007a230c1f984cf096211dc06a80071222052c94f84ee82970174a918a84822b0e44972952501d600f446183f301da133c258869308ee035402e9523000e0c3c6ae8c1503da27cc16b87a320de09447ee8b26807b0e44959803d1596133c25884772a4a035402e92e501da548c08a8e5b000e1b7c33989db0ada35dca0c8744822b0174a9183911596549426784b10d2611dc06a92e5047e54dc5ae864f07e601ac00381150ce6276c2778803111e1c0463e4115800e02140dd80e189de355c409405da5ca0e4426387d908de038408a8acb00b90456076846f098e451419182e914b23dea076d2e52a460e4407684c70fb201748be954d0e42123c39340edaa46001c36f81150c72192432280ed024702143b181bb21850456a9180070dbe0e44959811513b62a1409184cf2a4a03ac01e84b10e4211dc46183f309de200c543878c8247548c1c892b30722133c1eb8a6a822b1aa404283912566548c00386df022a1d8c35e886914d606eca92803d0e4205643b2411587224acc027803c81db548c1c880ed0c8a4acc26783d681db548c4ed80070dbe0e44267952509623f8c18780d50d2e2664543907481c33f8c07194c90e4e226a06ec4cf1fc60e44a5a93d116c903364c1844727c102a603b839b0c9219c401540318bf227ba015c0770056579405480770056017c7cf803100e2051c3618867167a00bc86193d909ee06f418a83bc818b50343c14031800600bc3248f9f21d6469c0e28fbb0d1e1a143468691000e29741bb8c9f01da037420c925520d600c43a5925f12f257845a38e090bbd02a607080771f3e15dc6ae814f238e0ddc066800701ba42ec437880d10ca3f944338729212600ac0548115178e063448f80c523c5045635185771aba471c7cf8ab7169e4b7c189864f1a26352c0cf841915fe05c2070c0771f3e15dc6ae91c706ee03340038be501bb1cb491440cd80ee1aa47cf86bf00ee15dc6ae935b005611c46a8864f045a3e7c4339169019a037455b8bc704662f9206ec8f7064a2eca066c8670ffe01dc2bb8d5d1f424d6c205802b00be11c412481e701ba11dc36991c706ee3e7c25093df00e2035455b832310ce424c35d82c105d2033481b8a8b1eb503760018d510dc6171408a40a98dbe1ba433686eb000e1afc23888670cea2692015c0771f3e00ac35486bf10ca3f9443387ff212615dc6ae91c706ee52a47cf80a9137627d439b80e10245036681b837281533e7c84985771aba52a4324855117ca095c0548a39161240dc1b18a9c805701dc06e94e306b22d2a005d3f90d7a21b43f688671086514c2a889ed13d227d4454888323c615bc32986510b824b1401580d9268a16fc89c81d108fa11ec13e90c300161e3c31e91790c49037603b80dd0d7619248fb83771f3e1b0c43387ff029601c482385511381052e7cf86c310ce424c017801d02471c641b940dd86e601dc7cf86bb0c9247dc06e86a90d7e219c84991f9206e0dfc54e40dd80ee3e7c35d860727f2555c2b280dd0d7e21b43f681230aa227b2091ca3717ae2d1ca0440dd8d7601dc30395570aca1a4c06e80770d7619248fb871311da09ea06ecf9f0dba4fe435f8867212618b43c180dd268a26ea06ec36b10ca3f9443388432126144c1b881730705034e27a843680ef0214007c00f16e6003c1dd800f0066053c03b85e918d63f8443288711fca172203bc6a9001e00bc35f886710ca21c47f287cf01a6344c0cf80dd06620aa40918077077a2cc203bc81d064a145c290864f00ee001a091c3bd1621) (ReplayFast.packedGroup 6 0x2ae46c7831503ae03542b78620821f0c641508319007a053c16480030bca04740eb810f06da0acc330832d075a089a087c0070a1a043c16b888d0189047619383191ca20474a978b2486370c6401e864d06362b140a782c903ca089c28683ad000e1d3c159866105420cb62ff84fb1f990c6e18d8327800e0c9628681e4863704cc0ae831b03ae0c64187864d0dca167416486ed064a0fcc16f9384864b0c64187848b290e4b2a18dc319061e132c29143198186144c0f243158c9e55fc15942a1807a0a82187c1e50a22059a185c30f061616d468a430f9d423f1a185cf3b0b6e3f1217ccf651d7613ac7b442f7940223d42ec8662851f3b4c3668ede83170fc446d814e81971acc28a407f809e018c03d841900420a3c065807e824f146c6a341098316049c91581088007000c63440838006020a176c0030ce50b7e001841a85af000c4e742c9800631ca161c00314110af6001927e8573000c54342b780062d0a159c00329b90aae0018a2a852b000c164428d8006507a135c00327a9095e0018bfc848b000c6bb423b800625aa115c00312cd089e0018c14842f000c5b5421580062e020f2c00313e5075e0018c76832b000c529418b800629a20c4c0031591059e0018c5682c3000c5c2415d800631f20abc003183104e60018c5a8267000c59f412780062862087c00313ed04260018a42818b000c4e140c380062f8a00ec003003a35da05dc00302c24e9463440a980061cd2042c00315c501de324838d06c90136573800680671a9c62f402b8916001a014c0a5050a049a005c16705ad000e0018033005200ac00580850d76518c6358215165900ce001800b010a317c0198373212a546a019c0030052002c1b9808515aa29cc56640038006002c2bb8677157a219c849932f04ad00a60158003006600a4899804d122e0a5455b864329520e4c2378b0f24fa462c2b5404d800600cc01486bb005652a42bb8643036206241c9805306de1c3c4ff89b50bc500a6005807700520b0488b9209202200ac00181b112f60cfc1a387528053002c01581e30d76180403b803300060dcc05482050c8a06c43ad946b06760d14026832b0bc600a44c9825b048a2d6a054c6bb024a01de00182410056002c1b986bb28c62af4436878900ee45ec1cc81ed055208aa03bc6bb0016518c0428abd10ca3f9443886010006191c0eb837305d245b4135403380ee00ac00580030d76190c2bb8917018a13fc3038ab1278e0ec415294048057000c01584e900161aec303800300563e840f6837302ae053a015c02b0066000c371821701521daa04fc0a503c9016e389861502b900ae0058373010a016c015809f0bd627749b08bcc813f00ac02d80850cdd00ae02d803d040a00aa02dd55d06e63f24001857700160dcc35d825715b2264402d81ed2a36084c957405b807a181cade400f95b20ab45bc400b8016021400740298c8a043c2c985e2801f04240058085001e000c44f809f27420904327803d0e9e00a42cf904d1436016c6748d688053000c2be809f2742197ca33800b0dc602bc95d92490d2e1a2c16593e3005202ec019409f801602147f088651fca027c63580c3212d027e00580850006027c37182172a79030e18a8b2c813f04cc00580850006003c37186bb006605f4387807d031615c444f8647072a343414680c3193a2e1c16380cb013d04ce001889f00160214007857d26b6229c0998138831715f43b4808b012a08ec3ab40c5a152221a001c0a9000501e6aef89ba800701e4001800b928e28c40154003800601c43b180c5167a062c005958f2185002e005807883170314001807906e6002c3b18abd10da21943f687af032a2b740c58db715c9065659e93f900e21d8c0ca8b3921d244fc9ec419580e218f4861418b887a29e2062c0790316002e02f80c50ec6002a0c5c0030ec60dcc55e88672126051c038876303161e0c2108e848317424c36d8226818b1d8c55e886d0fda2d1c1b98bdd22ae2f62017c08d0dce1322001c629018a0acc03c8649005e00ac38685410005031605480c505664f641b9818b032a219c8498783044f1b7481b8ae0832b1d8c85d418b8ec64b0c37593d913ea51a45f240c58566089c3b190db10ce424c36d807906e6062c81b819525a6031406d89908317089c03c82ab0316001a155c6ed0ec6436c43390930a161c4415542b380f2007401742ab832a26ea113c0790316001c05482ab29ee251c23783f3157e089a155c07900be19243b190db10ce424c017802b000607b475a42278ec6436c4338729044e16545a3418b80f21b94324814b005d01e615b818b010a003c3b190db10ce0214849803d00f1085686d8867032f45a4849803e831700bc042800f0316071438688d0831702140078c67031600f41be418b810a318c0428763056e436c4328fe510da1fb40178373032e001c155843d165a317c0c583092a7a425a0c5c13504124e1c39e86970d161a5410a8d410566062c5c34197810a3114042800f0ec60adc86d8867010a065c01e8bd0856f021463542ab810a436c4328fe52a7a292a0cac2d103da0652054c03d01510a863038572852b3d04435429181aa077e6c7800682cf03540ef40c38112030a05ec42b085a111498b816701790a3e95990ee82670a3c11f813300410a36237855c85130aa43a841978a12)) (q (ReplayFast.packedGroup 6 0x1bc001864b0dce01dc7f9809b03524b7417f8301068a08f4136813d051632e204dc27b062e01d409e831b01360d141a3406f8016001436d81d70c76530c1b940638dce191c1208cfb0352217201dc22b0016018c07a806f0482191c3ad8003049e48b401d804f159e4fa40108d53257604f4164856703ca032c061424f8456002c07a9121015d08ae11582c501ea2bf4a99422b81ea4e6c9908627045654cc18a8b9a8457090417f82cb059a4e6c03d838680df0904323875b04561a54166863504a20c0c131824f011201bca2c833b27d1098e16586970e7e3522128c24104561a547d995410c8e18d41628873059e093c8b39532849f191c03f422b8482191c19e8cfb12b6022c4a182a52a6618cc03fc40900fd03d6031824500160014001821503260572031c06301ea030a031c6e7021e075c031870f127103d60ae84970016079415e822b042a4d9407a8226848704d400341d38c7a09420e0c343084906d635790828367075c14683b8835b006c165904503b6256ca2c419d91ea280412e831d0f0105ce7d6835b15e9047e04c811f0c3d05ae66794e2825b0b24358835920c901ce36d815c80c7182c188405381f6190c00c4039857a162a00cc6e700e6052c029811b0032030c031803902ba11ac0b39037253a44d2072c86306e501ce10a803902ba0c4c76b846a803303ec00580190dce05ac0a58053028e04b4072824f00e64de20b5cf4f01f60e8438740fb835a002c07d8003007207e49878063134e04e431f8053023606d4061803d040a07f43048f1881f7024407d40938126157a07dc6e7029606b2049c49506ad024637b800b0c8a02ea047d0a900ed018e09a806280a7002c0a3876700c6023c0de901f0ae20b2435980910016051c2b880190d720cac1fb802103a60d9c02940918ae20b2436f800b00321a5c34a93e900a60b741bb838d071613ec00182b90ace0a54416408f80c6269c0058019028e098c0d9816b20b6002c00c814704c606cc04d89ff01f6067200cc6e70032052c3ad814680c71b9c0b98063010e023c048809300320a240a5853482e71b9c06e81c104ee05cc3b3820904861a5c18d8301060a008414e8622848708243b380070aa6407c195802082e7002c12186930d2a1a1c0b94243838209dc37380dd04860a241a385530d2e05b4180830501561222121c1c104ee1b9c06e800b0486001c2528553203e0c94182833727d10c9682f8337214a4fba121c1c104ee002c34b830510524e9c12183611a1a000c0b684190b5d09de373814b012e0cb400386971ba9070637380dd0016051c13181c106820a241a384571c09098e38b830506061a54a5341c18016051c10487670382407c8d693e900420c1402694250911070638781b383660702104c32506760d1a0f4c38d073e46b20d6c00b024900e6042800b8072098c005403983d204d4326807d035a1c3c54a86a5007107a60f481ad04121c3a0f4c167035a1c3c02f800302ba046c0f481d70ad252cc28d86db01861abc23d9067282908260de8b86807301f401c8135170e08245a8827701360d1414441e98482191c373807d035a0e6438781a903d10a2609a834a8017002c0ae40eb82660b7c06382148017017c03e864d06e61b9c1bd80eb0f92424c00540eb86e6017c0bc870f06f61b9c03e864d042a03ac144938105523314ab64289847a1d44848940681d701f402f864d2bda32740cf80eb066a0a242a7437fa0de3f942be8167044e0dfc1f9862f0c9e4d640ae438f870218e40d381e5026654341134383a60e53121a4c3490e650e061c083830fbe0af21c1c0d50706492c26a8712870741ac237871324950e0606a8c23214e43720b4c56905862162068c27d068e0344a28412982d20e041c783970bc204a435b85e12b7e0e0c1e089770b1d0e0e2f083c10c324f0cadf80992412382408f4381895a12ac66641298d6e474495e85750cd604a437986f7279601721bfc1671fba089a1bec03d03f90dee0fb800284af00ac259415786d60dca09cc257027214640ab4249868609241a3827d003651421bcc34306950dd61e58380829f0f540a743718752053a1b7c3ab029d0db61d3814e86d717b40a743698be6053a1b2c3d3029d0d661d6814e86af137429c434f89ba3fa2003c503000d0d2e2828006868f141c00343458806001a1a1c40b000d0d062068006827704ec003433f89f2001a19dc40f000d0cde2038006865b14ac00343278a5a001a09ec13d000d04d609a8006864b1244003431b8926001a18cc6e5000d0c5632384bc859f227c1674105892e0412187c38f09c10c1e022845485bb160c1a542d78a1e267a12dc76904b507a69f689a283cf3bc4183410fa9520d8a082c0710a16079c0034005800a0c6418784cb064a001c8c68dc92bb2106420990dd1fea0c8c155810b020a38b40f24005861e07a4322810f15da0c6408e8247000a0c9a0f4c319061e07942868007091607a4511800283d30c640f2850d000e122c0f488370f5a0b4c18c95db061d07a60f2850d000e161c18c81d7007a07f418c830f256a32a208ec4cb2b3d043e08e810f063200f40a7831b05920c3c376813303ca089c0ae82dd075a001c245836d05ae19142918d450816152c0f442d785661984196411d821e0c6418d82c90dda0e6c042813303ca089c0ae82dd000e) (q (ReplayFast.packedGroup 6 0x4e00c802b27560ddc003800b00820e6c001805303ae0574099808505860e0a005c00b00960012005c00700820064005823b0026014c1224013803200ac02f839b0af2275c0318013066e5322005c00700320adc37787ad0016000c02a82d28017010400c800b00a715c4039400b800e0adc3b280190056075c2b485a303ee020a003c0410032002c0028075007a193422c807f00f6023c003805303da509480e9055036e000c12283770365023e14681d70032002c002808f29c6000c12285690eca057411384811031023e00c8139051a075c01e800b000a07b40d68013000609140d9931d02ce0d9441d4013803200f43268459073602c4009830f299101ee00c807b1fc6043453f407b87e60064020800b00ea00f4326845900fe0a340eb80050dce01ec04783450122538c0018d63045a50140d482da81230064005800503da06b481c8fdf0122038c6bd409183ae006400182450ad24e62047c019007a193422c86e700f64fa40eb800b000a09fc8a7800704e207b409e8c8903fa4c74001407b8c9a00f41ce807b085a02f4222827b04fe00ac9c5407f8c9a00f4373857d04825504a3381e7159e41349f4807f03364ea203ac08f0d0e1a2400580750032010431c82b904d646dca71804f040501d6005800500e9023e00580050dce010400c823b02ba0dcc04286db10c640dc31c82b904d61e8ca71839b02d6023c1bf802b0376077a041c109032901ce0158343029a0d0c029406186b23e1a029c02b04f9010600c803d0c0e01042b980188083057402980050db60b24a3186010082000c2b38019044e0dcc1bd931b0c7200f4562835900b63c42029c2c928c60104025d4b300310106001856700c20ae45db403f812a422a00ed3e701250066061804102ce007400c82bd269a089a00ec133018600fc0f286e1003a231201fc1330dc20104038801d0dde1eb43e1803f0082012c001813300e2007416195ce80970074099804100e2017c37080728083012c02080c30c920414113838122a1012e02080c300960014113800308f20e0416987ab0ff23eac06b84a68097000c38683810096014c0e281d1010a0b0c09981d7045e050c41a858a81031b6c23c86ad0eb901d60ae86db00e703940424041808201d4002801d057a4b5402cc03b0265010600e80750186079402c81d70dba0214020953080b3049403a81e50186007402c80732a61016603a82bd0186001400e805880eb01d400cc091003101d615580eb042a03c4042406f8c8a0d0c2be923b0f3a18d2018c20f16390076018801d00060ae403780c301ae1bb426281e51d5a06f4970406f803a0ae401d80eb03ca00c400180c301ae131201ccb5903860312018c01d0006030c15c822702ba1ab423c823b0c76075c37186ed0dd218e401883430072052c237803b08520854099807500de32ec31982c9045a072c33c406f8dd218e432792df0102222408d91b50696159419389af0c6900e61a1815d044e059c0d58133007608dca33939b0d26096413e403182ba1b8c0188167035604cc01d82350c9e08da018c15d029600ec15580eb02664dfc0f2401d803a00c411380a90186059c15e934c803b00c40eb863d044e0214054801d03ca00ec099815d05be1ab403787030c2200e2037c5bb042900c637686390aee01bc061822708f2025c04d85af02ba1484018864f24a2222439484ef07e610ac2128083184900c603780c3044e025c0ae85210aee1bb431c862f07e61d1c03780c3044e00c404b815d0a421ab4401888f20f6204c40084790dda128c31c838105be04cc00c82bc813701bc0618227012e1bb41bb90470ffa41bc04d83f3257e057204dc6ed044e0ddc06190470ffa3f9403780971a96193c928815c812f15dca5486ed0c720d0c04b815d1a9618d41bb838d073e1ab4327822d208e1ff47f2912b01361c02018c227018601bc31c816700620d0c6a5864f012e0ddc16b815c8137145c1bc827d02360c6c17a8021048e04ca04bc3431a9615dc31a829f0b5e070421590e3010700644c5403182ce030c11384790aee182c2c386ed0c72146401889470726304416486b10106099c26183af012e411c5a687fd08b641bc27783f30c6a462c21340978a3211e404b88230ffe1ca466984ef005a0fec8e48374812f15142a180a708c61fd43f987d7243a0dd4777802d120d020e28c847909cd00c60b382270a32030c2bb86ed0c72136c04b8377297a00c4303837f1042150c4038082812f059c1138519208e1ff41bf812c810704e44d38fc280df017ca5486390186043c0f2806f026501de1a194d680df15dc940932706a61e8c1a1912b0c6a08b411f82f5023608241a3831b0041018e32485770686471c124842b04de2612029c1b10175002e029800b028d0056a9f81d92bc5004e30c80cd0849001e01d8013063e04ec181824103ae025c6cf822d0112177416586950d161a5c00a800b000a0d1c00383f300c6358c001406381e60e240a288ef2915004e01d8013057608e416d40138076018c03780630d2a00ec03b92dd2a82004a03bd22d002701dc03182cd0d161a5c01d86e70c9a01bc0098337068e09f417e913104ea059496e81cd1b66047c22981b705920acc30094631f9a0e141ac808280df05e432682cd0d2e4fa418b807b25ba09e41a282fd068d018e01d815d00c6) (ReplayFast.packedGroup 6 0x2fe03780be841301bc5cb420380de2ee20fec06f177506860d0800283cf01bc38e40af80de02ba0f2c06f25750766037950481ff01bc07f41d780de2fd20eac06f16cd074e0378b2883a301bc19441cd9a7a000a0e5d51f000507268898002838b01bca8341c180de26520d7c1af000506f60378af2837701bc57a41b980de2a2a0dbc06f11ed06ce03792908363510400141ad80de0b120d5cbcb000506a62c08002834f01bc6ea41a3a55a000a0cdd20d0005065e91e8002832b36bc00141898e82000a0c3c6d7000505ae38f800282d31364001416789ae000a0b2d02100050586367800282bb1b2c001414f8e12000a0a6c6c70005052e3628002828b1adc0014143899a000a09ec06f135104ee0378b4e827301bc482413780de26b2099c06f064504be0378b72825b01bc163412980de0c82093c06f16f904960378b78823f17dc001411b8bf6000a084c06f058104162fe800282071b3400140fb8da2000a07ac67d000503ce32a800281d701bc54440e580de2da2071c06f1705034e364800281a301bc57c40cd80de345a065c5210a323162021c5a90085031e0018cab011600dc919821b0bee228a016c02d022e39fa062d5890005030e03989ba81831b6c85087af062653ac23040bd80e626da05dc5e30e7902c603781b8815301bc5ac40a38bc6028a050c0030e12158c3ac855a80ef191403b40618c8a0702016c003005a13647c9402d80c202a47c980bb005a01541e38f870002011c081810d0e26044c0588e911cea38bc0508ed51eba030401281770502030c05e836d06e20fe2061c0bb000208341b940bd882a0dbc183402d800602ec000804700c23e4c26880430ff608147c083c104a63e1c1aa8103021a1c4c08980351d2239d47178ed5040e03040168cbf039e0d2205dcc3900c301840588f5c80c3000c03780bd06e602ec0bf8f01044a087c0618f950002003c2e88060817b0dcc78081f3155a02f4061c00306e602ec0bf8f010552087c000821d25ad02f6037800301763e4c780837303e62ab426b8bfb16b21f3402f89c081773c0405d800300de3e4c26b810d0e26044c76a8171063902ee7808f9304a602c47ae87131c5e0284139810d022639d476a80670e760a6c3918001050208c2058c06f1f26040c5cd915b052e289a02dc05b040902a604682a6814f0dac63a409b86d231aa048c4d10005023e037820504ba10dc1608d0a810b01bc102825d086e0b0477d408386b2305a03fc3f327620d0a039cbb100e62f940378b4f29da2f1a039cbe5176201fc1b9807300de000c5a786130a2e0c4c356870909ae156c2af845b033e463c84180630f96083c3d987e1179a35b42c084bf029d01ce0378003169e184c28b83130e1201cc0cf900480ff0dcc0378003169e1c248f284d702a501ce0378003169e151c54e864b066643643e581ed0f6650fca758bd880df000c17383730006020c039806f0fbe01c404781a3181601fc8a88bc68107000c04781c90226021203fc07301061eac3fc8cd300fd020e16980738006024404780730105025e0d189e88123036c03fc003011e01bc03f8bd8811f000c039806f29d225d485785e106e6023c3ef8071178e276462280d708e9023e001808f215e17844ba94e9012201bc29d807106e64d34602809581ae1002048c00300de14ec038808f06e642bc2f0897517ca2f4440d8094811f000c85785e112ea53a4037838100e201cc1b9808f0db602445e89183012b289454e8ef517b902460378373070201c406d89e103ee035c1348078811f01cc0378be501b627d2042c1d50435020e4f4807f8e160d72039c1bd00e501ee06b8eac80eb1474626407380061c2c0398351239e0d3414b9209222e3a8a039c0030e1609340be406f830e000a031c6af06260504110908280b3000c094920c80ab000c35b85f7164256fca0b40538a3a302a020c2c11d2e2f0c17c403b9bc637d44b940398cc204bc1e4401985823bf40698f1880271a1c005c68b01c1001e00181c91db62ba47c4400584ca3c542758eae8007001400c80030736192401e867129c5001600c82a10007000c07d800b000a004c0cb8889000e05241558039018e05843a18216802700640018a1d0015001600180fb0265000e005800306fa0062001c04100a6004c003803b003200f4002800302ba17fc0f2805500b2075c122903525aa0ddc148405980561b8c2be806f06861a84068805c80ab4dfc11340538082001c16f4013800e00ec00981328083001c02c401380260104186815c8083001c01d800706460ba47bf4013800e0852005c125000f001c00c800b034e004c01584cb21ba1074258400b8032004c0038055008215f40298019002600ac005824880ab132c96383270a99014e00c801300560c64003838122be092c0eb800300320dcc69981f703fa31ec99a40138016004c113800702ba14841c74013800a1b7c003838120e9002e00c8137000f089c0ae80070016004c0b38509173a049c157819f02362e1c0f24013800e002c09c8041002606245258889212640dc0ca4013890204e41768509010a074c0eb864506fe1e8c81b846a800f001c099400b800e0adc02080190016004c002805303ae09ac02a8377073605a40014055800a0064029826b056e1bbc3d681df01aa0b540f694e30586000a025c03f17d9)))) (q (q (ReplayFast.packedGroup 6 0x338c0cc821b2779005600a8c0b00ea31d2011c2a72a2d005600f8f99002a4dd436c40158a2e008c7c49573002a4e4c75b40159f36007c7cc8373004a021400a86390c8e4ed4019401586e608747cd801501e61a1c3189247006607dc7814025820a020a00ac21d010a134c88280148047173c36c401f803e008c7cd85b50b6e3e249e68000804717840b286f702ae50cc01c939e803f17840b286f702ae0264104821b1ebe00044fd85b91f3600e47c4401b8a2e005e0a7855e80270d647c4400b86260392003c03f1b89001630c899704f9000e05b80b300163b8c0de80b7000a000c009800b005a005c01280110116022423682eb013a073c00381551f5a3dc474e8e0b1eae076c6688f131d86215c0334017816e002c0558e468017022423681bd0015004e00d80b3016e00440d880ef035a00ba005c023016e002c0d680128017008c01d801b011202cc05b8003003e004400b93e90362002c00280ab016a0274046808b039e13942d485871a36047c063925b03d6199411e814701de010c0208e3d004e3c3a021ce711ece38a474781550ec2334442b8ebc808310cc0208e4d1c1a38546f585bd02ee1012020c0271e2e3bac73285bd2895009e12f8027043e26441098e6a8077002c00280ab016a02cc0e7801f1dbe3b3c70388071dba13942d480c70b0e3b24766821f004d008e011800b000a02ac05a80b3013a007c76f8ecf1d12381c024880708660a0c0c18edd057e13942d4873324263b22011c01b000a00440018309016602dc0d8802f01de002c05a80ab0082201c05b803b018e008a020ce3d1cfa3dbc0aa832f026d00be00f8017002202ea011c0231ca637ac74c802f1d1d008e02282d91e3e39ac70a80231e75001e05b802d002205540038fc11ee20dbc024809e800f02dc0c88e9c8007022404581290016001405580b5016e02cc046801f000e042c001811f09ca0f04009806f00773edc73d8fb51eda3b7471c802f8092008e2198155013d004e7d28fad100e3e8a001c0070202002c00980b70166023400f83c30ac6022c10d808d0cd202240948537036e3b6c11d81731f8614fc00140078022004c00280b701660234044801f003603cc1e080f9028a046407780c50a6e001a009c00b000a02ac05b801f02ba004c0d084e51505004e05b800b02ba001405a80ab0116086c54180432a2e0dca005c013000a02ac05b80b3011a0224045801f020206b4011803b078619a410d818b09ca447c324802f0ac614dc005402f803600440ed898f035a00bc046801f029a10a4076827f067e002a01dc005016e023400f83c1028a058437b818b035e1392011c0130022006c08580b7015600bc0598089003e005c9f48023028a15fc0b0805d0dee05c40e981a6804700440d6801f002e52bc9f48005016e023404583c3048a062c0fe911e803304ec06d813c8027001405b80b3011a0224045801f0036061c0b5816501ea0f0429b86f70d16062c07c84e5259e07440034005816a02dc059808d0112022c00f801b002e00440d8800504ae14dc0098271027e042c9f4801902d606b410d8245295e07f4a3583728033007c00880170036022400282570026023405b80b3036214dc138813f27d2042c01584b10736006c00b80110c0615fc0704013800a03a412b400b850e06ec0d9830b1e79001e85b8007036d001605580b708ca023405b80b30362022464a86df003e0f0405580110496002c31c86f70c9a105c00984b302e21a249be80f3040a040400c93ef0612001411f8150800b0814331800513b100660468089192a42dc04980408027092c00586f7095a0064085801301e5006600586f702160592005c00b0216002c046801f016e02ac214827f016606c40448c95078202d4259868902e2008c3a8804f0032078409091cb020201aa00cc023015602cc0448011003e12cc0b8808d016e10a413f804f216e02d43a881b105261a2400b801b07ee32541e0808b131e272c4788c39033a00640a88059038200ea011c0ab016e002c017815d01b9002e00880170036023400f80b7015610a413f83f7016606c41e080b50116008c00584b302e21d440278115131e272c2e5805b0301045600f808d0782078409093108047004400b801b07ee02340448c95011605ac33489cb04b6078407c806a8017092c2568011002e006c046801f016e02ac214827f07ee00bc045800b27d2091c124818f1395002e12584ad016e004400b801b011a007c055842904fe0fdc0598023001603ca011d0b70112006c1a780b7036202ac01780b502961d440b6811501da067401181b91dfd092e05b80ab096212e4344810b150603ca124c01b002e00441fb82470c61091600f801104c1032e23981b0812706cc0e0809306ae032c72441d3802e006c008857f028a0234044808b003e0a4c1e093c50baa0a6c57741bd811a389a0dbc13303a63a5c5fd406f836e035c0de405986d20164a9e809b0c2604ba020c06f008100660378018833b01bc0ce4003851e000a11fc06f05ed05ce0378172805f01bc017420b80de082a007c06f001d01ae037806a847701bc574412b8256000a0bfc17f000508e603786fc846f01bc5e140ad815a000a11ac06f0ef508c60378436845f2584001422b80de250a113d2e3000508862c78002842f01bc61f421580de33b2106c06f1859) (q (ReplayFast.packedGroup 6 0x10e60e82d0807f00cc8da403b802a00bc35586db0ace46d484982d301aa01040548481006b024412b402f8012083c0238019002a159c32b86590d561b6c189800d801a35b401f803b0f9246d425d80348013006400a86570cb21b6c0178313209200e403681b50f621ecc2f390930f960b44198859702ea0022017c015005e197400c85670ca21aac32780a906b2170c41f872f003e0b82017c0150ace1aac36d802f05c21ec48da803d008304ec019c479015100be00c86510c9e007e184812701d64c8411c4019802a1b6c44e863f03f21ea43d190610fce1ebc1ed85ab202611dc1bb85b70cba41243b284992b6e04ea00ac01f025e007c00a82530ca2193c0938d4b07e603643d1906f0f5e0dcc00c94eb02761bfc2ca8342803f0c4c07880158ca2195c32c85b30c9e0dcc10780430626184c5c581b50f621ecc0bd909322d21f2c168833103da07bc1588225002a085400f894f00922cb200fc64f008200ca00ac2b10552184c18981b502f6067c03680d50a2e007c00c801511aa084c53b89910892146c119401f8c9600bc1758e2103c6257413a827b05e643b41ff804b05f6007c759404b803e3cda017c133005e257459c80498eaa51d2017d3c70aee3e848e3822d004e041429982ef005e3a5c58b4043825e049c07593c7021e08b411c80d105de41a4a754041a45a4c84680824104561a544ad403b866600ec198403f914200ec8ec403581520c4c32b86590d5600d401f85e70b6e0b8445a800c807f02a435586590cae0c4c01a84af007100ee0bb80de801b1cbc3d988910f9641ec199800d066100e62b383130d5606d4170890f02f61ec43da87b321261fb43e591e50b860cc402480de806b159c44e815b0f4616dc998400181fa0002017c101000100b608580008057045c000402982ba0002013c103000100960888000802704ec0098a9c8013159c01281f103f6029401381f906261abc36d8009008e012417285290f621ed48da87ed056a170c3918597032614f424d84df0e49002605280090049009e0bd86af0db6110c28f92df1112222c84991b50f660b4c6b6841f0eee4e52012c56706261abc83c8cdd121e3aa488d88a103e207e40fd8889042205dc052909305a6107c3cf402383ee278200dc14120f221045b0938102f60114014401981220dcc00d8d09034600ac36f84fd003203ac072850910c60e6c0eb4019803613f41b9801900462b1c0f9938118b1008e00d837300320244684802b00462ab428c91d915c9008e00d837300320244684802b0a1214ec36f81a303e62a349c0887f23060c245a0896f18d600bc0f4401b86e6006c0118025002607cc2a39381034a27d2012c091015204e409b80e3206e144436d851d0f4641843b2906f0c72079c0eb959f00fe0e6c00888c28047006c1b9802301ca40dc0a787a90fce00940c481cd024a493c0974025804603940a78139023a071c81840238036004c1b981f3270200f4011954f0135008e1b980130869006e1b9899100022ab4075809115ca184ca7685170a422b1c00b810704ad0066009801909fa2b1a00cc0911a1200ac10180130a32184c57240158002004c00a8ac7061a059c3098517032e2644101801b26fe067c08387a704ae084a00ac6130a3a080a009c2ad06e5003e082955e800f04bc4f08c0529da31aa000c007000205a4086811309090006003809100260054000817f18720152000c0c3000e003c1b980190002468c0868113012e036c73081a5269a02a200cc0150045004e00780710026005400c8373004a04ec03980bd113226e44de93b50db60322012c025269a01ec0134025981600941b58095180d009605480f71815006600a8013001e008c1b98001041e302c21884e30a3a184c00c40238436008c10c401582d2001a009c00702d20dcc003800f0026034c00a83690e71005603880bd017200940138c6b180a53b40974013828a003c03880fb0bc2046c0098373002a02f4013934d1809009e8a88bf6804b26fc9a689d2802b01c404a80c280270dcc0a280fb0236033c00780710186035c06d8079168a2012007c167000f003c003818707da004a007c0270212009400a8f5f005a0d640078372805b009c11b401580260094a368f88802700941b98015004e004c010c2a71be242a4667803500060082009c015004e04247af9517046e003c2e78012802b009c00a8109000e061c082820506e600e4016942f1dee003c9da80a103ad00e60a785170ab500b610a91d9025d009e003814f01e61a143268226803f04143894015804e007c00a8373249a00041078c74804f360400f8007029e061c079814502123fcc301401f803e00960a280f3029e001a00fcc75003e061c003401f8db23d7c00f821905460dcc1189537004604147cd80332a124ed2011c0110116014200fc21b0db1005608d816a800f001c00a814501e61bdc0b5811b03423d7c389805b1e0609eca178214802b001c0b5811b028a03cc10480b50c2a1c4c10b4007802a3e5ca12803f000e04b47cd837300463d4400f80e3004e3e3c012861b18f1007e00a83730c26007a011cf5f043a0004011951713f600d40ed8f99020a081a013d425089e012c64c40258c6618dc37b868701e5007e00a8f97284a001c7cd8025134e049400f86511f32049c6558060804b509401f94c7190a) (ReplayFast.packedGroup 6 0x55b454e400d8002083c9b8400b82360012003c105000b000c003800d06e6001400580090275002e0058007001a0dcc00286db0012039411780a9028a11e495b812480170014003800d06e60024054802f004a4b849a64007800e003c0058167037e06ac010400b8006001c0f68005001604ec00993808017000c00381ed040a192400582d10f5620343fc87a320de3f940388373000a1b6c008803d0eda0062008c00703da00149c093af0405003e008800b000e07b400782d080170dcc00381ed000a002c072861d10fd0046003820502ce120c010400d8006003400880c30c9a001c2c881ed003604dc16880db0a261e8c7f287af003a066c1bb8eac803b000c09c8007040247b41b98005024a0864000820f1b6e43c4068830927de04c493a8e6e80370094001800d0186001c129837303da006c002400fa1261f24007401b8db61abc3098b6105a24e0442081410a2e05ec22182850f4641840528045003a0bcc3b286410c1a1d74040847f06bd00461b9800703da001409786130282145c0cf80110419003600381ed000a052402f807d025e070c83c801b02822cb428d819f0065001e00f800706e60da401181a9001a02c40b4800503ee00ac07280a90a3a3c52015c01f06e60024002402386e6179c00280090249003600f800706e60da40b4800d03ee3c2200fc01f219e007c0a2822f06e60014097953d0c25007e1b9800d000a007c62f80010061007e0018373001a001436d8fa1003e04ec09281270d5e53ac2b7803f0f61007e0028fa106e6003400380630c26067c28b8ed7003a030431c85ad0d0e08bc00f939d044a2d8200fc00500020ce456c81a500be27a200ec00300e200460b38016801b001c00680110006001436d8373025e3e8400e812502560884038803c803b47cc0ab40118006003400380050db6161c1b9803923ca0da42f39061024a06a40388765038a02bc0eb400d86260012003c373003a00e4003814f02f200340038003045e05140b38025005a06ac0658051002208643cc802300e6007a011c109045e05140b38025005a06ac06580510022086400f80db1cda399c10f8e72803f008c00f820b1dd90076001800d000e08bc3508687028a059c0a7800506e600ac09981ad019a07540bc8025005a06ac00b801d0e26145c244807704662c640ac80c30e62144c4c8402b845e1a140a7817d02123c2c7b581f704290036003814f02ce19240ca4007800e05240158037008200141b986130a3a0032020c00306e6001c03880050db604bca6181d901fe075a01bc00306e601c400286db1f4200dc01e822123da04943308219041e00047a4403d83ce218c07540378006001c0a4802b06e601c400280c10c2618e428b851b0b5a16c402686930af609f401b905c80570dcc002800b01ca006c76b81f7158e31141108fa124c6468c58e4007800600140038bc700160dcc07289d901b63b5c036803d158e468c1108c44800f001c007c373000a00bc00785f11381003e9c68004800f000c0618071000a1b6c3e490930ffe1e0c31c80070b620ddc9938078800f0dcc8f28006800b003c36f86e1000a514c5a0810f00310016015800501c500ae00786e906e608bc0a28c6b276a31d2002c003001e023c37086e90dbe0dcc5f28c5918d6514c5a091e5276a191c12080050f56424c63a876f0f92079432f804b0d2e110409689f5284a090a007c00317ca000c0158071001e0dcc0718c5918d625bc8f281f723061eac849900115ca1dbc3e495090092012c4fa807d03862d0411a8005008254cc22882991745012e0018071034a4aa406d833302be0aa401c80652a65012607180af01fe00e44fa81a521b101063fd864d193a01f40738cc5014603343a8402b80062f941178145001e0dcc60b8c7518d611e495b400f801e00ac1178685039100ae62c802b0076305cab789f48057017c007c00300560dcc020800f00e201240a28575015a1bdc37881dd23f2066c02e81ed06ee11dc16887ab0ff212845f24049814e2b9443181cb27b1003e117812b0d0a01041b9800f014d011e0718c751bc22b92020c109046200ac7b9400f801e47cc3498687031900f618982d300da1e8c8498fe50f5e1f2496f8cdd1ada0cc4199800108860a140c280a50872015c975865a8077000c5f2403984720c4c54f403586d20252019c13502d900be00180c3015255bc09b401f8cc602fa00cc3431b4d00560618003807a024400a802d11ba021c0018706802b00b425c400d86e63014004c1f716c20c4c00091e503ee184c3d181412702110c3d7817b050a02948248057044634cc32d4005aa6e191c1209321019a54fa000c6570cb21aac36d80150ace006400085e1000a0c4c01c8047041e0032002c015000a09541b940058002009c00a8477006604ec25984b101aa0ddc8d285a106e5000600a80090b6e16f4017801f0dda00d402084770b6602a4000837723ea20dc3d682d301aa02442594001890211dc99e84b709621e8c00081431fca001474d82d90976207201ac6ed0ace1aac36d83db236a20b43d1880906ee0b4c06a849f0276077c8b880a8803f00bc00c86510c9e007c01786ab00761ec444482e3015200d425d907a806b00bc00a803b11121aac05485670db60f6c40c87a305a60b4406a80350b361d9201ac6db103a14844a980350275))) (q (ReplayFast.packedGroup 4 0x9401a918301aa002464e8ae480231bb42d28b45106d000e01d801d000a009c1b98025001a000c00b85170c25000e0fb86db000a17840018a2502de004400f80188027004c0a9401f802607fa001c00300e1006e00981788033000c5ee401580062f62008c0031539003e007800313c202f499387ab0ff2036c28995ac801f00142f0800d06e6005406b84c1001227d2006c12f06e600340028003002607dc09d85e10236035c6998163024e07fc0eb400d824a0006007800d025e004402f801906e60044006801b00020014013820f0b66007c0f1810f0cc23d0a00fc003041e1acc09d8137047201a200dc00d01c50066007812f001b00641b9801b001a27d200cc01100be006200ec00317a1006e1b980110032000c03980db0d66083c993806d0a521e8c4b7803906c631e4a29856f11a64d5200cc019001e31aa008c01106e600142f085b3008d00461b98001001e083c9b8812f00260044000820f26e200142f0801b0faa15bc01c81270c86048a00dc001041e4dc407540118002083c9b894eb0f62424c81b80ea801f000c008813b001e00660068372801f000c008813b0b0e0dcc00c8205021207d400740198026000c1b981ff0bce34cc5f0401380520012008c3730ace179c0fb804304aa083c0fb85e7093a08a2007c0030186) (q (ReplayFast.packedGroup 2 0x4c993400f8006001408f8001001e31340018005023e00040928003000a047c1b9800100a6184a007c003000a047c006c00118e9000e00186db011e007ca2940038006003c0068c6b002e2c34008401780360bc4596401198d60dcc00684b52701000e00283730bc2000c06b81f700220034007800306e6) (ReplayFast.packedGroup 1 0x3001600340008125000a0dcc0048c5e800b001c001c001000600141b98027023e003c092801518ea184c28b819713d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36456 : (runProg 6 (evenMask 217) (s36456,get4 s36456 0) p36456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h94 h102 h107 h110 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36456 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R Z5066 u84 84),Z909,Z909⟩,⟨(R u102 Z1898 102),(R Z5802 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6932,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z302 7),Z3878,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6036,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),(R Z7168 u44 44),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z4445,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1496 u94 94),(R (R Z5529 u56 56) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2342 u110 110),(R Z6336 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7526 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4920 u84 84) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),(R (R Z5650 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2548 121),(R (R Z6556 u28 28) u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,(R Z7743 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3758,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z974,(R Z5120 u84 84),Z974,Z974⟩,⟨(R u102 Z1966 102),(R (R Z5820 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2741,Z6980,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),Z4092,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5276 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6130 u28 28),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨Z3018,(R Z7289 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z615,(R (R Z4579 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1600 u91 91),(R Z5565 u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2413,Z6392,Z2413,Z2413⟩,⟨Z3325,(R Z7588 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z761,Z4981,Z761,Z761⟩,⟨Z1758,(R (R Z5702 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2584 u58 58),(R Z6614 u44 44),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3550,(R Z7768 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z5838,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7021,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5292,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2209,Z6216,Z2209,Z2209⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7360 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z647,(R Z4647 u127 127),Z647,Z647⟩,⟨Z1649,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1649,Z1649⟩,⟨Z2469,Z6444,Z2469,Z2469⟩,⟨Z3384,(R Z7627 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z798,(R (R (R Z5026 u56 56) u107 107) u120 120),Z798,Z798⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5767 u127 127),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2635,(R Z6676 u44 44),Z2635,Z2635⟩,⟨Z3595,(R Z7823 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1095,Z1095⟩,⟨(R Z2052 u38 38),(R Z5856 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7072 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4383,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5309 u127 127),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2299,Z6276,Z2299,Z2299⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7475 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4712 u56 56) u120 120),Z679,Z679⟩,⟨(R u1 Z1678 1),(R Z5631 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2504 u110 110),Z6508,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3445,(R Z7695 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5044 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z5785 u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R Z6891 u28 28),Z2666,Z2666⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3718,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5071 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),(R Z5807 u107 107),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6949 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2105,Z6052,Z2105,Z2105⟩,⟨(R u121 Z2956 121),(R Z7198 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4467 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1553,(R (R Z5548 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6356,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3302 126),(R Z7535 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4929,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1741,(R (R Z5669 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2561,(R Z6563 u28 28),Z2561,Z2561⟩,⟨Z3512,(R (R Z7750 u28 28) u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R u102 Z1974 102) u110 110),(R (R Z5825 u56 56) u120 120),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2758,(R Z6988 u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4109 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R Z5280 u107 107),Z1182,Z1182⟩,⟨(R (R Z2162 u44 44) u58 58),Z6168,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7298,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z625,(R Z4591 u107 107),Z625,Z625⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5571 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2423,Z6408,Z2423,Z2423⟩,⟨Z3331,(R Z7592 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z779 u12 12),Z4986,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1767,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1767,Z1767⟩,⟨Z2602,Z6636,Z2602,Z2602⟩,⟨Z3568,Z7780,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3808,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z5842 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7031 u44 44),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4199,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5296,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2280,Z6226,Z2280,Z2280⟩,⟨Z3114,(R Z7407 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z652,(R (R Z4663 u56 56) u120 120),Z652,Z652⟩,⟨(R Z1653 u94 94),Z5610,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6460,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3390,Z7632,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z803 76),Z5031,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5772,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2645,Z6688,Z2645,Z2645⟩,⟨Z3615,Z7830,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3860,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1102 u30 30),(R (R Z5192 u84 84) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z2057 102),(R (R Z5860 u56 56) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7097 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z479 76),Z4397,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5509,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2308,Z6292,Z2308,Z2308⟩,⟨(R u62 Z3181 62),(R Z7491 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4723 u56 56) u120 120),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5635 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z6520 u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,Z7702,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5048 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,(R Z5789 u107 107),Z1861,Z1861⟩,⟨Z2674,Z6911,Z2674,Z2674⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z935 27),(R Z5108 u84 84),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1923,(R Z5812 u107 107),Z1923,Z1923⟩,⟨Z2723,(R Z6961 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6068,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2960 121),(R Z7252 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z4504 u56 56) u120 120),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u27 Z1559 27),(R Z5553 u107 107),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u62 Z2364 62),(R Z6363 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3317,Z7550,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4934 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1749 102),(R (R Z5684 u56 56) u120 120),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2567,Z6580,Z2567,Z2567⟩,⟨Z3522,(R Z7757 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1038,(R Z5150 u84 84),Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2767,(R Z6999 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z364 71),(R Z4119 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1199,(R (R Z5284 u107 107) u127 127),Z1199,Z1199⟩,⟨(R Z2183 u110 110),Z6184,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3032 57),(R Z7322 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,(R (R Z4619 u107 107) u127 127),Z631,Z631⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5576 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),Z6416,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z4999 u56 56) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1782,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1782,Z1782⟩,⟨Z2612,Z6646,Z2612,Z2612⟩,⟨Z3574,Z7795,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3824,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1075,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1075,Z1075⟩,⟨(R u71 Z2019 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2836,Z7037,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z430 65),Z4237,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z5300 u56 56) u120 120),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2284 76),Z6240,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3119,(R Z7444 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z657,(R (R Z4683 u56 56) u120 120),Z657,Z657⟩,⟨(R Z1658 u94 94),Z5615,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2489,(R Z6480 u44 44),Z2489,Z2489⟩,⟨Z3422,(R (R Z7648 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z5035 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R (R Z5776 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2649,(R Z6700 u44 44),Z2649,Z2649⟩,⟨Z3620,(R Z7837 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨Z1114,Z5228,Z1114,Z1114⟩,⟨(R u102 Z2069 102),(R Z5865 u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 Z2940 57),(R Z7124 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z493,Z4408,Z493,Z493⟩,⟨(R (R Z1470 u25 25) u30 30),Z5514,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2318,Z6304,Z2318,Z2318⟩,⟨(R u126 Z3195 126),(R Z7502 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4732 u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),Z5639,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),(R Z6536 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3458,(R Z7723 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z873 26),(R Z5053 u127 127),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1865,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1865,Z1865⟩,⟨Z2681,Z6919,Z2681,Z2681⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3742,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5113 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1957 102),(R (R Z5816 u107 107) u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2732,(R Z6972 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z332 71),Z4081,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u121 Z2964 121),(R Z7274 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z595 76),Z4565,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u27 Z1571 27),Z5559,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2402,Z6382,Z2402,Z2402⟩,⟨Z3321,Z7564,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z749 71),Z4973,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R (R Z5695 u56 56) u120 120),Z1754,Z1754⟩,⟨Z2576,Z6592,Z2576,Z2576⟩,⟨Z3534,(R (R Z7764 u28 28) u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z5834 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,(R Z7012 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R Z4163 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),Z5288,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2188 u110 110),(R Z6196 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7342,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z638,Z4636,Z638,Z638⟩,⟨Z1638,(R (R Z5581 u56 56) u120 120),Z1638,Z1638⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6434 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3376,Z7604,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z791 76),Z5016,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1791,Z5762,Z1791,Z1791⟩,⟨Z2623,Z6662,Z2623,Z2623⟩,⟨Z3589,(R Z7812 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5179 u84 84),Z1082,Z1082⟩,⟨Z2024,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2024,Z2024⟩,⟨Z2843,Z7056,Z2843,Z2843⟩⟩,⟨⟨(R u26 Z450 26),(R (R Z4244 u56 56) u120 120),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u27 Z1358 27),(R (R Z5304 u56 56) u120 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u76 Z2288 76),(R Z6256 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3124,(R Z7451 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z675 u30 30),Z4704,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1668 1),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2500,(R Z6494 u28 28),Z2500,Z2500⟩,⟨Z3428,Z7686,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5039 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z5780 u56 56) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,Z6710,Z2662,Z2662⟩,⟨Z3642,Z7852,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u102 Z291 102),Z3874,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1127 u94 94),(R Z5234 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z7135 u28 28),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4419 u127 127),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1485,(R (R Z5518 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2332,Z6324,Z2332,Z2332⟩,⟨(R u126 Z3204 126),Z7513,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4914 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,(R (R Z5644 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u121 Z2541 121),(R Z6550 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3472,(R Z7736 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z882 26),(R Z5059 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1893 u38 38),(R Z5797 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2695,Z6923,Z2695,Z2695⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3713,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5067 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z5803 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6934,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z6040,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z7171,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4459 u56 56) u120 120),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R Z1497 u94 94),(R Z5531 u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2344 u110 110),Z6340,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3233 u64 64),(R (R Z7527 u28 28) u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4923,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1737 u38 38),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2550 121),(R Z6558 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3501,(R (R Z7744 u28 28) u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z977,(R Z5121 u84 84),Z977,Z977⟩,⟨(R u102 Z1969 102),Z5821,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2744,Z6981,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5277 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u44 44) u58 58),(R Z6132 u28 28),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u57 Z3019 57),Z7293,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z620,(R (R Z4580 u56 56) u120 120),Z620,Z620⟩,⟨(R (R Z1601 u91 91) u127 127),Z5566,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2415,Z6394,Z2415,Z2415⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z772,Z4983,Z772,Z772⟩,⟨Z1762,Z5703,Z1762,Z1762⟩,⟨(R Z2585 u58 58),Z6618,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3563,(R Z7772 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,(R (R Z5163 u84 84) u107 107),Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z5839,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2803 126),Z7024,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5293,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2210 u44 44),(R Z6218 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7388 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z649,Z4652,Z649,Z649⟩,⟨Z1650,(R Z5586 u127 127),Z1650,Z1650⟩,⟨(R (R Z2475 u44 44) u64 64),Z6448,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3385,(R Z7629 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z799,(R Z5027 u107 107),Z799,Z799⟩,⟨(R Z1814 u67 67),Z5768,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2637,Z6678,Z2637,Z2637⟩,⟨Z3596,(R Z7827 u44 44),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5857 u56 56) u120 120),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7073,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4387 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R Z5310 u56 56) u120 120),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2300,Z6284,Z2300,Z2300⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7479 u44 44),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z680,Z4716,Z680,Z680⟩,⟨(R u65 Z1689 65),Z5632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u110 110),Z6512,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3446,(R Z7696 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z5045,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1857 68),(R (R Z5786 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,Z6892,Z2668,Z2668⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5072 u84 84) u127 127),Z917,Z917⟩,⟨(R u102 Z1905 102),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2719,Z6950,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5246 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z6056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2957 121),Z7200,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z4483,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R u27 Z1554 27),(R Z5550 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 Z2354 62),Z6359,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),Z7537,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4931,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1743 102),(R Z5676 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2563,(R Z6566 u28 28),Z2563,Z2563⟩,⟨Z3515,(R Z7752 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R Z5126 u84 84) u127 127),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5826,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2761,Z6990,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4111 u56 56) u120 120),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1187,(R Z5281 u107 107),Z1187,Z1187⟩,⟨Z2164,Z6172,Z2164,Z2164⟩,⟨(R u57 Z3029 57),Z7308,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z626,(R Z4595 u107 107),Z626,Z626⟩,⟨(R (R Z1605 u91 91) u127 127),Z5573,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2429,(R Z6410 u28 28),Z2429,Z2429⟩,⟨Z3333,(R (R Z7593 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨(R Z780 u12 12),Z4987,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1770,(R Z5755 u107 107),Z1770,Z1770⟩,⟨Z2607,(R Z6638 u44 44),Z2607,Z2607⟩,⟨Z3569,Z7781,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3809,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1072,(R (R Z5171 u84 84) u127 127),Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z5843,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2816 126),(R Z7032 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4215,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5297 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),Z6228,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3115,(R Z7413 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z653,(R (R Z4664 u56 56) u120 120),Z653,Z653⟩,⟨(R Z1654 u94 94),Z5611,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2485,Z6468,Z2485,Z2485⟩,⟨Z3412,(R Z7633 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z804,Z5032,Z804,Z804⟩,⟨Z1818,(R Z5773 u127 127),Z1818,Z1818⟩,⟨Z2646,(R Z6690 u44 44),Z2646,Z2646⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3861,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1103,Z5222,Z1103,Z1103⟩,⟨(R u102 Z2058 102),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2877 u127 127),(R Z7103 u44 44),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4399,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨(R u62 Z3182 62),(R Z7497 u44 44),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4724 u56 56) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z5636,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z6524,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3454,Z7703,Z3454,Z3454⟩⟩,⟨⟨Z859,(R Z5050 u127 127),Z859,Z859⟩,⟨(R u68 Z1862 68),(R Z5790 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2675,(R Z6913 u44 44),Z2675,Z2675⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5109 u84 84),Z940,Z940⟩,⟨(R u102 Z1951 102),(R (R Z5813 u107 107) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2726,Z6965,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z326 71),(R Z4052 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6080,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),(R (R Z7253 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R Z4555 u107 107),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u27 Z1560 27),(R Z5554 u107 107),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u62 Z2367 62),(R Z6364 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3318,(R Z7557 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z745 71),(R Z4936 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1750 102),(R Z5686 u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2570,Z6584,Z2570,Z2570⟩,⟨Z3524,(R (R Z7759 u28 28) u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1044,(R Z5151 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5831 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2769,Z7002,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4151 u84 84),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1203,Z5285,Z1203,Z1203⟩,⟨(R Z2185 u110 110),Z6188,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7330,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z632,Z4627,Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5577,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6424,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3372,Z7598,Z3372,Z3372⟩⟩,⟨⟨Z787,Z5013,Z787,Z787⟩,⟨Z1787,(R Z5759 u107 107),Z1787,Z1787⟩,⟨Z2613,Z6652,Z2613,Z2613⟩,⟨Z3575,Z7796,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1076,(R Z5176 u84 84),Z1076,Z1076⟩,⟨(R u71 Z2021 71),Z5848,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2838,(R Z7049 u44 44),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),Z4239,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5301,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6244,Z2285,Z2285⟩,⟨Z3120,(R Z7446 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z659,(R (R Z4684 u56 56) u120 120),Z659,Z659⟩,⟨Z1659,(R Z5616 u127 127),Z1659,Z1659⟩,⟨Z2490,Z6484,Z2490,Z2490⟩,⟨Z3424,(R Z7650 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,Z5777,Z1830,Z1830⟩,⟨Z2658,Z6702,Z2658,Z2658⟩,⟨Z3632,(R Z7839 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u102 Z288 102),Z3866,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1123 u94 94),Z5229,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z2071 102),(R (R Z5866 u56 56) u120 120),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2942 57),Z7126,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u27 Z509 27),(R (R Z4411 u56 56) u120 120),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1471 u30 30),Z5515,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z6308,Z2319,Z2319⟩,⟨(R u126 Z3197 126),Z7503,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R Z5640 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),(R Z6538 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3469,(R Z7728 u44 44),Z3469,Z3469⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5054 u56 56) u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1871,(R Z5794 u107 107),Z1871,Z1871⟩,⟨Z2682,Z6920,Z2682,Z2682⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R Z5114 u84 84) u127 127),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1960 102),Z5817,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2735,Z6973,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4083,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2143,Z6100,Z2143,Z2143⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7276,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4567,Z599,Z599⟩,⟨(R u27 Z1572 27),Z5561,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2404,Z6384,Z2404,Z2404⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),Z4975,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z1755 102),Z5696,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2579,Z6594,Z2579,Z2579⟩,⟨Z3545,(R (R Z7765 u28 28) u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z5156 u84 84) u127 127),Z1053,Z1053⟩,⟨(R u7 Z1992 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2777 62),Z7016,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4167 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,(R (R Z5289 u56 56) u120 120),Z1210,Z1210⟩,⟨Z2202,Z6200,Z2202,Z2202⟩,⟨Z3071,Z7344,Z3071,Z3071⟩⟩,⟨⟨Z641,(R (R Z4639 u56 56) u120 120),Z641,Z641⟩,⟨Z1639,Z5582,Z1639,Z1639⟩,⟨Z2454,(R Z6436 u44 44),Z2454,Z2454⟩,⟨Z3378,(R Z7614 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5018 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1792,Z5764,Z1792,Z1792⟩,⟨Z2629,Z6664,Z2629,Z2629⟩,⟨Z3591,(R Z7813 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1083,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1083,Z1083⟩,⟨Z2030,(R Z5852 u127 127),Z2030,Z2030⟩,⟨(R Z2848 u56 56),Z7059,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u26 Z459 26),Z4248,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u27 Z1359 27),(R Z5306 u127 127),(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R Z2289 u107 107),Z6260,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7457 u44 44),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4708 u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5624 u107 107) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u110 110),(R Z6496 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3430,(R Z7688 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1849,(R Z5782 u127 127),Z1849,Z1849⟩,⟨Z2663,Z6712,Z2663,Z2663⟩,Z3644⟩⟩,⟨⟨⟨(R u102 Z292 102),Z3875,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1128 u94 94),Z5237,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5871 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),(R Z7148 u44 44),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4435 u107 107),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1487,Z5519,Z1487,Z1487⟩,⟨Z2334,Z6328,Z2334,Z2334⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7518 u44 44),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4915 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5646 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2542 121),(R Z6552 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3475,(R (R Z7737 u28 28) u44 44),Z3475,Z3475⟩⟩,⟨⟨(R u26 Z884 26),(R Z5060 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1894 u38 38),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6926,Z2700,Z2700⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3715,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5069 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u102 Z1900 102),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2716 u84 84),Z6937,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z6044,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),Z7173,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R (R Z4460 u56 56) u120 120),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1498 u94 94),Z5545,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2345 u110 110),Z6348,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7528 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4924,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1739 102),(R Z5652 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),(R Z6560 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3503,(R Z7746 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z983,(R Z5122 u84 84),Z983,Z983⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5822 u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2745,(R Z6982 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5278 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6154 u44 44),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u57 Z3020 57),Z7294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,Z4584,Z621,Z621⟩,⟨(R (R Z1602 u91 91) u127 127),Z5568,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2418,Z6400,Z2418,Z2418⟩,⟨Z3327,(R Z7590 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z774,Z4984,Z774,Z774⟩,⟨Z1765,(R Z5704 u127 127),Z1765,Z1765⟩,⟨(R Z2586 u58 58),Z6622,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3564,(R Z7778 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R Z5165 u84 84),Z1064,Z1064⟩,⟨(R u71 Z2007 71),(R (R Z5840 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7026,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4184 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1232 u120 120),Z5294,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2212 u44 44),(R Z6220 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3102,(R Z7392 u44 44),Z3102,Z3102⟩⟩,⟨⟨Z650,Z4659,Z650,Z650⟩,⟨Z1651,(R (R Z5595 u56 56) u120 120),Z1651,Z1651⟩,⟨(R (R Z2477 u44 44) u64 64),Z6452,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3386,Z7630,Z3386,Z3386⟩⟩,⟨⟨Z800,Z5029,Z800,Z800⟩,⟨(R (R Z1815 u67 67) u107 107),Z5769,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2640,Z6680,Z2640,Z2640⟩,⟨Z3613,(R Z7828 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1098 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5858,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z2874 u120 120),(R Z7091 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z473,Z4391,Z473,Z473⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨Z2302,Z6286,Z2302,Z2302⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7483 u44 44),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z683,(R Z4720 u127 127),Z683,Z683⟩,⟨(R u65 Z1692 65),Z5633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6516,Z2507,Z2507⟩,⟨Z3447,Z7699,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z853 65),(R Z5046 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,Z6901,Z2669,Z2669⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z919 27),(R Z5102 u84 84),(R u27 Z919 27),(R u27 Z919 27)⟩,⟨Z1911,(R (R Z5810 u107 107) u127 127),Z1911,Z1911⟩,⟨Z2720,(R Z6955 u44 44),Z2720,Z2720⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),Z6060,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2958 121),(R Z7217 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R (R Z4501 u56 56) u120 120),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1557,(R Z5551 u107 107),Z1557,Z1557⟩,⟨(R u62 Z2358 62),Z6360,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3306 126),Z7543,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4932,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1744 102),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2564,(R Z6568 u28 28),Z2564,Z2564⟩,⟨Z3519,(R Z7753 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5827 u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2764,(R Z6992 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4112 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1193,Z1193⟩,⟨Z2171,Z6176,Z2171,Z2171⟩,⟨(R u57 Z3030 57),Z7309,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z628,(R Z4607 u107 107),Z628,Z628⟩,⟨Z1606,(R (R Z5574 u56 56) u120 120),Z1606,Z1606⟩,⟨Z2431,(R Z6411 u28 28),Z2431,Z2431⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z782,(R (R Z4988 u56 56) u120 120),Z782,Z782⟩,⟨Z1773,(R Z5756 u107 107),Z1773,Z1773⟩,⟨Z2608,Z6642,Z2608,Z2608⟩,⟨Z3570,(R Z7787 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3811,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1073,(R Z5172 u84 84),Z1073,Z1073⟩,⟨(R u71 Z2016 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7033 u44 44),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4223,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z5298,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,Z6232,Z2282,Z2282⟩,⟨Z3117,(R Z7419 u44 44),Z3117,Z3117⟩⟩,⟨⟨Z654,(R Z4671 u127 127),Z654,Z654⟩,⟨(R Z1655 u94 94),Z5612,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2486,Z6472,Z2486,Z2486⟩,⟨Z3415,Z7634,Z3415,Z3415⟩⟩,⟨⟨Z808,(R (R Z5033 u56 56) u120 120),Z808,Z808⟩,⟨Z1819,Z5774,Z1819,Z1819⟩,⟨Z2647,(R Z6694 u44 44),Z2647,Z2647⟩,⟨Z3618,Z7832,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3862,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1105,Z5225,Z1105,Z1105⟩,⟨Z2061,(R Z5862 u127 127),Z2061,Z2061⟩,⟨(R u57 Z2938 57),Z7105,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z484,Z4404,Z484,Z484⟩,⟨Z1461,(R Z5512 u107 107),Z1461,Z1461⟩,⟨Z2313,Z6296,Z2313,Z2313⟩,⟨(R u62 Z3191 62),Z7499,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),(R Z5637 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2516 57),Z6532,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3455,(R Z7708 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z864,(R (R Z5051 u56 56) u120 120),Z864,Z864⟩,⟨(R u68 Z1863 68),(R Z5791 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2676,Z6916,Z2676,Z2676⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5111 u84 84),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u102 Z1954 102),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2729,(R Z6967 u44 44),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z330 71),Z4055,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),Z6084,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7255 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4559,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u27 Z1566 27),(R Z5555 u107 107),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2370 u38 38),Z6368,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3319,(R Z7561 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z746 71),Z4966,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1751 102),(R (R Z5690 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2572,(R Z6586 u44 44),Z2572,Z2572⟩,⟨Z3528,(R Z7761 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1046,(R Z5152 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2770,Z7003,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4153 u84 84) u107 107),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1205 u56 56),Z5286,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7332,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z635,Z4633,Z635,Z635⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5578 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6428,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3373,Z7602,Z3373,Z3373⟩⟩,⟨⟨Z788,Z5014,Z788,Z788⟩,⟨Z1788,(R (R Z5760 u107 107) u127 127),Z1788,Z1788⟩,⟨Z2619,Z6656,Z2619,Z2619⟩,⟨Z3577,(R Z7799 u44 44),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5177 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z5849 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2839,Z7054,Z2839,Z2839⟩⟩,⟨⟨Z440,(R (R Z4241 u56 56) u120 120),Z440,Z440⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5302 u127 127),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u76 Z2286 76),Z6248,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3121,(R Z7448 u28 28),Z3121,Z3121⟩⟩,⟨⟨Z663,(R (R Z4699 u56 56) u120 120),Z663,Z663⟩,⟨(R u1 Z1663 1),(R Z5617 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2497,Z6486,Z2497,Z2497⟩,⟨Z3425,Z7659,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z821 1),Z5037,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1843 u4 4) u44 44),(R Z5778 u127 127),(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨Z2660,Z6704,Z2660,Z2660⟩,⟨Z3633,(R Z7844 u44 44),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3868,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1124 u94 94),Z5231,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2081 u120 120),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2943 57),(R Z7132 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4412 u56 56) u120 120),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R Z1472 u25 25) u30 30),Z5516,(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2320,(R Z6310 u28 28),Z2320,Z2320⟩,⟨(R u126 Z3200 126),Z7510,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4911 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5642 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z6542 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,(R Z7729 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z877,(R (R (R Z5055 u56 56) u120 120) u127 127),Z877,Z877⟩,⟨Z1885,(R (R Z5795 u107 107) u127 127),Z1885,Z1885⟩,⟨Z2686,Z6921,Z2686,Z2686⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5117 u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u102 Z1962 102),Z5818,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2738,Z6976,Z2738,Z2738⟩⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,⟨(R u71 Z1169 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z6108,Z2145,Z2145⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7283 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z602,Z4576,Z602,Z602⟩,⟨Z1581,Z5562,Z1581,Z1581⟩,⟨Z2407,(R Z6386 u44 44),Z2407,Z2407⟩,⟨Z3323,(R Z7578 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z754,(R (R Z4976 u56 56) u120 120),Z754,Z754⟩,⟨(R u102 Z1756 102),(R Z5697 u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2581 u58 58),Z6596,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3546,(R Z7766 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R (R Z5157 u84 84) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1993 7),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2781 62),(R Z7018 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4176 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,Z5290,Z1222,Z1222⟩,⟨Z2204,Z6208,Z2204,Z2204⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7349 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4640 u56 56) u120 120),Z644,Z644⟩,⟨Z1640,(R Z5583 u127 127),Z1640,Z1640⟩,⟨Z2458,Z6440,Z2458,Z2458⟩,⟨Z3380,Z7615,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z796 76),(R Z5020 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1794,(R (R Z5765 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3593,(R Z7814 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1086,(R Z5181 u84 84),Z1086,Z1086⟩,⟨Z2035,Z5853,Z2035,Z2035⟩,⟨Z2863,Z7068,Z2863,Z2863⟩⟩,⟨⟨(R u26 Z460 26),(R Z4252 u127 127),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u27 Z1360 27),(R (R Z5307 u56 56) u120 120),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2295,Z6268,Z2295,Z2295⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7464 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4709 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u1 Z1674 1),Z5625,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2502 u110 110),Z6500,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3441,(R Z7692 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),(R (R Z5783 u56 56) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2664,Z6887,Z2664,Z2664⟩,Z3645⟩⟩,⟨⟨⟨(R u102 Z293 102),Z3876,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1129,(R Z5238 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2950 121),(R Z7154 u44 44),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4439,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1490,(R Z5520 u127 127),Z1490,Z1490⟩,⟨Z2336,Z6332,Z2336,Z2336⟩,⟨Z3229,Z7520,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z716 7),(R Z4917 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R Z5647 u56 56) u120 120),Z1732,Z1732⟩,⟨(R u121 Z2544 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3491,(R Z7738 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z887,(R (R Z5064 u84 84) u107 107),Z887,Z887⟩,⟨(R Z1895 u38 38),(R Z5800 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2706,Z6929,Z2706,Z2706⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3716,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1902 102),(R (R Z5806 u107 107) u127 127),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6942 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5243,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z6048,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2955 121),(R Z7178 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4464,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1499,Z5547,Z1499,Z1499⟩,⟨(R Z2346 u110 110),Z6352,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7529 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1740,Z5666,Z1740,Z1740⟩,⟨Z2560,(R Z6562 u28 28),Z2560,Z2560⟩,⟨Z3505,(R Z7749 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z992 u28 28),(R Z5123 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u102 Z1972 102) u110 110),Z5824,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2757,Z6983,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z343 7),Z4108,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R Z5279 u107 107),Z1177,Z1177⟩,⟨(R Z2161 u58 58),Z6160,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z623,(R Z4587 u127 127),Z623,Z623⟩,⟨(R Z1603 u127 127),(R (R Z5569 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2420,Z6404,Z2420,Z2420⟩,⟨Z3328,(R Z7591 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z778,Z4985,Z778,Z778⟩,⟨Z1766,(R (R Z5705 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2589,Z6632,Z2589,Z2589⟩,⟨Z3566,Z7779,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3806,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R Z5166 u84 84),Z1067,Z1067⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2807 126),(R Z7027 u44 44),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4188 u84 84) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2279,Z6224,Z2279,Z2279⟩,⟨Z3104,Z7396,Z3104,Z3104⟩⟩,⟨⟨Z651,Z4660,Z651,Z651⟩,⟨Z1652,(R Z5597 u127 127),Z1652,Z1652⟩,⟨(R Z2478 u64 64),(R Z6456 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3388,Z7631,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z802 76),Z5030,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5771 u56 56) u120 120),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2644,Z6682,Z2644,Z2644⟩,⟨Z3614,(R Z7829 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2055 u56 56),(R Z5859 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7093,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z477 76),Z4393,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R Z5312 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2304,Z6288,Z2304,Z2304⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7484 u44 44),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z689,(R (R Z4721 u56 56) u120 120),Z689,Z689⟩,⟨(R u65 Z1694 65),Z5634,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z6518 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R Z7701 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z854 65),Z5047,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1860 68),(R Z5788 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6908,Z2670,Z2670⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z926 27),(R Z5105 u84 84),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1914,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1914,Z1914⟩,⟨Z2722,Z6957,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5254,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z6062 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2959 121),(R Z7244 u44 44),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4503 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u27 Z1558 27),(R Z5552 u107 107),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u62 Z2360 62),(R Z6362 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7548 u44 44),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4933,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z5681,Z1746,Z1746⟩,⟨Z2566,Z6576,Z2566,Z2566⟩,⟨Z3521,(R (R Z7755 u28 28) u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5149 u84 84),Z1032,Z1032⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨Z2766,(R Z6996 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z363 71),Z4116,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R Z5283 u107 107),Z1196,Z1196⟩,⟨Z2177,Z6180,Z2177,Z2177⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7316 u44 44),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z629,(R (R (R Z4611 u56 56) u107 107) u120 120),Z629,Z629⟩,⟨Z1614,Z5575,Z1614,Z1614⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6412 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3339,(R Z7595 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z783 u12 12),(R Z4990 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1779,(R Z5757 u107 107),Z1779,Z1779⟩,⟨Z2611,Z6644,Z2611,Z2611⟩,⟨Z3572,(R Z7791 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3823,(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1074,(R Z5174 u84 84),Z1074,Z1074⟩,⟨(R u71 Z2018 71),(R Z5846 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7035,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5299,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2283 76),Z6236,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3118,(R Z7440 u44 44),Z3118,Z3118⟩⟩,⟨⟨Z656,(R (R Z4681 u56 56) u120 120),Z656,Z656⟩,⟨(R Z1656 u94 94),(R (R Z5614 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2488,Z6476,Z2488,Z2488⟩,⟨Z3417,Z7641,Z3417,Z3417⟩⟩,⟨⟨Z811,Z5034,Z811,Z811⟩,⟨Z1821,Z5775,Z1821,Z1821⟩,⟨Z2648,(R Z6698 u44 44),Z2648,Z2648⟩,⟨Z3619,(R Z7833 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z285,Z3863,Z285,Z285⟩,⟨Z1108,Z5227,Z1108,Z1108⟩,⟨(R u102 Z2067 102),(R (R Z5863 u56 56) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2939 57),Z7106,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4405,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5513,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2316,Z6300,Z2316,Z2316⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7500,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z5638,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3456,(R Z7714 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u26 Z866 26),Z5052,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u68 Z1864 68),(R Z5792 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2680,Z6918,Z2680,Z2680⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1956 102),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2731,Z6968,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z331 71),Z4067,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,(R Z6086 u44 44),Z2136,Z2136⟩,⟨(R u121 Z2963 121),(R Z7261 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4564,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1568,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1568,Z1568⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,⟨Z3320,(R Z7563 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z748 71),Z4971,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,Z5693,Z1752,Z1752⟩,⟨Z2573,(R Z6588 u44 44),Z2573,Z2573⟩,⟨Z3531,(R (R Z7763 u28 28) u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1049,(R Z5153 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z5833,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2771,Z7006,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4159 u84 84),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1206 u56 56),Z5287,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2187 u110 110),(R Z6194 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3046 121),(R Z7333 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z637,Z4635,Z637,Z637⟩,⟨Z1637,(R Z5580 u127 127),Z1637,Z1637⟩,⟨(R (R Z2452 u107 107) u127 127),Z6432,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3375,Z7603,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z790 76),Z5015,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1790,Z5761,Z1790,Z1790⟩,⟨Z2620,(R Z6660 u44 44),Z2620,Z2620⟩,⟨Z3579,(R Z7808 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5178 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z7055,Z2842,Z2842⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4243 u56 56) u120 120),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5303,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2287 76),Z6252,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3123,(R (R Z7449 u28 28) u44 44),Z3123,Z3123⟩⟩,⟨⟨Z665,(R (R Z4700 u56 56) u120 120),Z665,Z665⟩,⟨(R u1 Z1666 1),(R Z5618 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,Z6492,Z2498,Z2498⟩,⟨Z3427,(R Z7678 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z823 1),Z5038,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z5779,Z1846,Z1846⟩,⟨Z2661,Z6708,Z2661,Z2661⟩,⟨Z3635,(R Z7845 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z290,Z3873,Z290,Z290⟩,⟨(R Z1126 u94 94),(R (R Z5232 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R (R Z5869 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u57 Z2945 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4416,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,Z5517,Z1484,Z1484⟩,⟨Z2321,Z6316,Z2321,Z2321⟩,⟨(R u126 Z3201 126),(R Z7512 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4913 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,Z5643,Z1712,Z1712⟩,⟨(R u121 Z2538 121),(R Z6548 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3471,(R Z7734 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u26 Z879 26),(R Z5056 u127 127),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1888,(R Z5796 u107 107),Z1888,Z1888⟩,⟨Z2694,(R Z6922 u28 28),Z2694,Z2694⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z5119 u84 84),Z971,Z971⟩,⟨(R u102 Z1963 102),Z5819,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2740,Z6979,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),(R Z4088 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z6112,Z2154,Z2154⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7288 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z609,(R (R Z4577 u56 56) u120 120),Z609,Z609⟩,⟨Z1582,(R (R Z5563 u56 56) u120 120),Z1582,Z1582⟩,⟨Z2409,Z6390,Z2409,Z2409⟩,⟨Z3324,(R Z7584 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4978 u127 127),Z758,Z758⟩,⟨(R u102 Z1757 102),(R (R Z5699 u56 56) u120 120),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2582 u58 58),Z6600,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3547,(R Z7767 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R (R Z5159 u84 84) u107 107),Z1056,Z1056⟩,⟨(R u7 Z1995 7),(R Z5837 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z7019,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,(R (R (R Z4177 u56 56) u84 84) u120 120),Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z5291 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z6212,Z2207,Z2207⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7353 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z646,Z4644,Z646,Z646⟩,⟨Z1641,(R (R Z5584 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2463,Z6442,Z2463,Z2463⟩,⟨Z3382,(R Z7623 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z797 76),(R Z5023 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1797,Z5766,Z1797,Z1797⟩,⟨Z2634,(R Z6674 u44 44),Z2634,Z2634⟩,⟨Z3594,Z7816,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5182 u84 84) u127 127),Z1088,Z1088⟩,⟨Z2048,(R (R Z5854 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2864,Z7070,Z2864,Z2864⟩⟩,⟨⟨(R Z462 u12 12),Z4375,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z5308,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨Z2296,Z6272,Z2296,Z2296⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7470 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4711 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u1 Z1675 1),(R (R Z5629 u56 56) u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2503 u110 110),Z6504,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3443,(R (R Z7693 u28 28) u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),Z5043,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1853 68),Z5784,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,Z6889,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨Z294,Z3877,Z294,Z294⟩,⟨(R u7 Z1132 7),Z5239,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),Z6032,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2951 121),(R Z7163 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4443,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨(R Z1495 u94 94),Z5528,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2339,(R Z6334 u44 44),Z2339,Z2339⟩,⟨Z3231,(R Z7522 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u38 38),(R Z5649 u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2547 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3498,(R Z7739 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z897,(R Z5065 u84 84),Z897,Z897⟩,⟨Z1897,(R (R Z5801 u107 107) u127 127),Z1897,Z1897⟩,⟨(R Z2713 u120 120),Z6931,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36456 ok36456)
