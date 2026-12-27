import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s25096 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94568201240620) (lf 90117) (lf 90117)) (node (lf 1351139264859291660) (lf 1008916274136809524) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 6510272585) (lf 792710509358055432) (lf 6510272585) (lf 6510272585)) (lf 3277079)) (node (node (lf 95118293049477) (lf 1117019161626607718) (lf 95118293049477) (lf 95118293049477)) (node (lf 11585104751532957909034) (lf 7527172407557188288576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15504007331) (lf 792721504742932492) (lf 15504007331) (lf 15504007331)) (lf 3227975)) (node (node (lf 828750302635262088) (lf 1008900880973791272) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926681115941660810297348) (lf 1026932871938097228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136355080093896) (lf 7674539171474529533974) (lf 136355080093896) (lf 136355080093896)) (lf 3441021)) (node (node (lf 2886000675) (lf 94563637559340) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1103509461182251016) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 882802294994272292) (lf 8121147495) (lf 8121147495)) (lf 1116998268757737483))) (node (node (node (lf 1597603) (lf 900822190256619578) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 125351037157428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610379350219) (lf 101166882029576) (lf 122610379350219) (lf 122610379350219)) (lf 3277089)) (node (node (lf 1712289) (lf 9150359765465805717532) (lf 1712289) (lf 1712289)) (node (lf 12685107357) (lf 1035933474257289280) (lf 12685107357) (lf 12685107357)) (node (lf 130307497435301) (lf 891809492638416908) (lf 130307497435301) (lf 130307497435301)) (lf 3490133)) (node (node (lf 1286173) (lf 1008908577555300392) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 7114244180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 936845489583292438) (lf 7315693613) (lf 7315693613)) (lf 864776894657298443)) (node (node (lf 24741763391493) (lf 900814489246040108) (lf 24741763391493) (lf 24741763391493)) (node (lf 112713566560397) (lf 765696607303057434) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105581) (lf 891813892429758502) (lf 2105581) (lf 2105581)) (lf 123151745466379))) (node (node (node (lf 11074117765) (lf 109961364029512) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 864793388808405050) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 5903624713299868942348) (lf 1826911) (lf 1826911)) (lf 3440941)) (node (node (lf 7748434236364146507923) (lf 8265042150715703230492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028256) (lf 9150503904843137646664) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407277777095) (lf 7674539170375017906196) (lf 131407277777095) (lf 131407277777095)) (lf 3457381)) (node (node (lf 8117288054694580748428) (lf 1117002666804314152) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453641) (lf 1035947767908483158) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317522370664) (lf 7231844337501482516506) (lf 202317522370664) (lf 202317522370664)) (lf 136347495235595)) (node (node (lf 1368103) (lf 1008900880974135340) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 96768164323366) (lf 7449862223) (lf 7449862223)) (node (lf 140753462083774) (lf 130854233178222) (lf 140753462083774) (lf 140753462083774)) (lf 126450951569419))) (node (node (node (lf 13490135177) (lf 10201415764) (lf 13490135177) (lf 13490135177)) (node (lf 12416508055) (lf 102261695610938) (lf 12416508055) (lf 12416508055)) (node (lf 1153045214564941984) (lf 792716007184711692) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162431)) (node (node (lf 10256777031044682629126) (lf 85769021210652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 9150566955237920948296) (lf 13624713411) (lf 13624713411)) (node (lf 7047274569) (lf 891809493175287828) (lf 7047274569) (lf 7047274569)) (lf 3482023)) (node (node (lf 53330676293661) (lf 136347495612456) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 9150612001129799385178) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 891809493980594208) (lf 679987) (lf 679987)) (lf 125351036878859)) (node (node (lf 1400875) (lf 1116987273641803820) (lf 1400875) (lf 1400875)) (node (lf 5704933443) (lf 134705074012254) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 8560181070686570725444) (lf 3211529) (lf 3211529)) (lf 1116978479696379932)))) (node (node (node (node (lf 155659) (lf 102264782405684) (lf 155659) (lf 155659)) (node (lf 103915728511147) (lf 112155958018100) (lf 103915728511147) (lf 103915728511147)) (node (lf 8120967253) (lf 792714907404632072) (lf 8120967253) (lf 8120967253)) (lf 3244315)) (node (node (lf 385055) (lf 900805692213231644) (lf 385055) (lf 385055)) (node (lf 105016045559979) (lf 9150485886046581620800) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 7674566187574735667212) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 50031738707987) (lf 105557411659816) (lf 50031738707987) (lf 50031738707987)) (node (lf 112713432342661) (lf 9150566957436944203852) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176133265261609002) (lf 7010483406417541988374) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3383707)) (node (node (lf 12013838499) (lf 1026915279751774252) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 96766419443724) (lf 119860459299010) (lf 119860459299010)) (node (lf 1693419988264583272) (lf 1044931881579905060) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035940071326973963))) (node (node (node (lf 1409359877) (lf 1008908581313708090) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1026940568519524404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245001371) (lf 909823890879496200) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 1543675923) (lf 85767678754844) (lf 1543675923) (lf 1543675923)) (node (lf 864795044787617948) (lf 981890278997311552) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9003074083391570215076) (lf 8191291194421656813580) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987)) (node (node (lf 18143888187405) (lf 981890277923356712) (lf 18143888187405) (lf 18143888187405)) (node (lf 13423403202) (lf 119853881704532) (lf 13423403202) (lf 13423403202)) (node (lf 15906480301) (lf 999900282413105174) (lf 15906480301) (lf 15906480301)) (lf 1008892084880637963)) (node (node (lf 55528088969221) (lf 9150485875051465343020) (lf 55528088969221) (lf 55528088969221)) (node (lf 8707800064226900869260) (lf 1103472079396962336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007261) (lf 7674737338654227218470) (lf 2007261) (lf 2007261)) (lf 1035947767908483083))) (node (node (node (lf 13221798021) (lf 1035937875659374664) (lf 13221798021) (lf 13221798021)) (node (lf 12550824099) (lf 900822185827434554) (lf 12550824099) (lf 12550824099)) (node (lf 1843297) (lf 792714907673067532) (lf 1843297) (lf 1843297)) (lf 3375413)) (node (node (lf 29139004465157) (lf 918820091662532636) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115557171361) (lf 1026930672914825288) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143526567) (lf 7231844334202947633172) (lf 131407143526567) (lf 131407143526567)) (lf 3457383)) (node (node (lf 8117414157133615890572) (lf 1117004865827602472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436416069) (lf 1035951066443415638) (lf 5436416069) (lf 5436416069)) (node (lf 958563) (lf 792723704705744922) (lf 958563) (lf 958563)) (lf 1008900880973791243)) (node (node (lf 10847144904496058220550) (lf 8265123224305089069100) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436448841) (lf 134701986955306) (lf 5436448841) (lf 5436448841)) (node (lf 2105537) (lf 891820490170613828) (lf 2105537) (lf 2105537)) (lf 774704908015599644))) (node (node (node (lf 352267) (lf 125354526933078) (lf 352267) (lf 352267)) (node (lf 104465954128038) (lf 1026922976333447226) (lf 104465954128038) (lf 104465954128038)) (node (lf 6913040483) (lf 7674521151578461880332) (lf 6913040483) (lf 6913040483)) (lf 3350935)) (node (node (lf 10268893331) (lf 8486484144393913319452) (lf 10268893331) (lf 10268893331)) (node (lf 14161600707) (lf 1026930673317609544) (lf 14161600707) (lf 14161600707)) (node (lf 7047258185) (lf 936849887495585812) (lf 7047258185) (lf 7047258185)) (lf 3252619)) (node (node (lf 106113677893785) (lf 119853881704488) (lf 106113677893785) (lf 106113677893785)) (node (lf 128106595131529) (lf 9150621011627589025888) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 7674728328156437577760) (lf 2007219) (lf 2007219)) (lf 136347495333899)) (node (node (lf 90067113590792198824411146) (lf 1008908577555300404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 114361558327376) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 8560226107782356140102) (lf 3326217) (lf 3326217)) (lf 105563317338152)))) (node (node (node (node (lf 548883) (lf 10201235508) (lf 548883) (lf 548883)) (node (lf 130303739125925) (lf 5772050484) (lf 130303739125925) (lf 130303739125925)) (node (lf 1549304248956272712) (lf 792721504474497032) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 3375389)) (node (node (lf 1155209) (lf 1026906483658653724) (lf 1155209) (lf 1155209)) (node (lf 102816351084699) (lf 105558888316992) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304034852) (lf 792724803277864972) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3539277)) (node (node (lf 102814874558611) (lf 119852807651368) (lf 102814874558611) (lf 102814874558611)) (node (lf 918844288368394372) (lf 9150611993433217990732) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893035) (lf 792723704437309462) (lf 893035) (lf 893035)) (lf 102264782405643)) (node (node (lf 15235080355) (lf 837764095804915756) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1103509461450686476) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905574121656) (lf 101166882275366) (lf 136905574121656) (lf 136905574121656)) (lf 5772050443))) (node (node (node (lf 4630618117) (lf 900825488791502912) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 1026943867054456884) (lf 4228243495) (lf 4228243495)) (node (lf 999920078253801626) (lf 7305793433487435923464) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408169)) (node (node (lf 10403094675) (lf 1116978477548339228) (lf 10403094675) (lf 10403094675)) (node (lf 1432179320012783646) (lf 9150620994035402981440) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 61029942616103) (lf 7453160227091591118868) (lf 61029942616103) (lf 61029942616103)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 918844280247222312) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15436669122) (lf 123152416637012) (lf 15436669122) (lf 15436669122)) (node (lf 7449960527) (lf 7453367393773962166294) (lf 7449960527) (lf 7449960527)) (lf 1116978477548142603)) (node (node (lf 88255274378863047984037892) (lf 8412634126500250615852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465227) (lf 96768030056484) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 909823893161197610) (lf 1810621) (lf 1810621)) (lf 1035951066443415563))) (node (node (node (lf 319495) (lf 1008918476918358092) (lf 319495) (lf 319495)) (node (lf 1387172460461703188) (lf 900822187169611834) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510223393) (lf 7305577262904345001996) (lf 6510223393) (lf 6510223393)) (lf 3506485)) (node (node (lf 86321931657349) (lf 85767679016988) (lf 86321931657349) (lf 86321931657349)) (node (lf 9445602264933595480224) (lf 1008916274136924232) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071984270166999206) (lf 7674584206371291693076) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3457387)) (node (node (lf 6375612447) (lf 125351037141032) (lf 6375612447) (lf 6375612447)) (node (lf 4899512329) (lf 125351439925334) (lf 4899512329) (lf 4899512329)) (node (lf 974947) (lf 891809493577941018) (lf 974947) (lf 974947)) (lf 1116987273641295879)) (node (node (lf 15436406946) (lf 9150566939844758159404) (lf 15436406946) (lf 15436406946)) (node (lf 123709085556937) (lf 134703329181764) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 1044943977013116998) (lf 3195139) (lf 3195139)) (lf 918820096091717660))) (node (node (node (lf 42333143932933) (lf 1008926173499752538) (lf 42333143932933) (lf 42333143932933)) (node (lf 104465551376534) (lf 981886980462428218) (lf 104465551376534) (lf 104465551376534)) (node (lf 6913024067) (lf 7010456379322219577356) (lf 6913024067) (lf 6913024067)) (lf 3506497)) (node (node (lf 101715631349911) (lf 9150611967044938924060) (lf 101715631349911) (lf 101715631349911)) (node (lf 1613893) (lf 112155958083660) (lf 1613893) (lf 1613893)) (node (lf 8121032745) (lf 7674737328758622568468) (lf 8121032745) (lf 8121032745)) (lf 3449251)) (node (node (lf 123708011454621) (lf 1117015860944044072) (lf 123708011454621) (lf 123708011454621)) (node (lf 8560226109437932765320) (lf 1117019159479009382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 134155586912434) (lf 8781541979780278698016) (lf 134155586912434) (lf 134155586912434)) (lf 1035930175722176523)) (node (node (lf 11544125602) (lf 981890277923356724) (lf 11544125602) (lf 11544125602)) (node (lf 12544308434414017740820) (lf 1103512763877933126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260685) (lf 10201251880)))) (node (node (node (node (lf 1335429) (lf 125354526933044) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 7114227764) (lf 130304007577741) (lf 130304007577741)) (node (lf 12765696389844703002650) (lf 792724803009429512) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522845)) (node (node (lf 1319049) (lf 7527046286976412385308) (lf 1319049) (lf 1319049)) (node (lf 846779546229620890) (lf 1116998268757901376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 130307497681061) (lf 7453250294686092181516) (lf 130307497681061) (lf 130307497681061)) (lf 3375445)) (node (node (lf 102265051635858) (lf 136347495333928) (lf 102265051635858) (lf 102265051635858)) (node (lf 1026932878649892996) (lf 119852807929940) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893029) (lf 7453250300183650320406) (lf 893029) (lf 893029)) (lf 85764591550475)) (node (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 12249124497688531386380) (lf 96766956363796) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007675) (lf 936845490657034278) (lf 1007675) (lf 1007675)) (lf 7114227723))) (node (node (node (lf 10000343173) (lf 1026926278358106176) (lf 10000343173) (lf 10000343173)) (node (lf 12886352044) (lf 1035953265466703924) (lf 12886352044) (lf 12886352044)) (node (lf 14832853149) (lf 8560181037701221892104) (lf 14832853149) (lf 14832853149)) (lf 3195179)) (node (node (lf 12013723795) (lf 8043645193033766928412) (lf 12013723795) (lf 12013723795)) (node (lf 1564859) (lf 8043699260418551283784) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118798886) (lf 6272586620770541846548) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539297)) (node (node (lf 121506572230797) (lf 1008916274136809512) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 1117019159478976596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958118) (lf 8781587010278994346006) (lf 1958118) (lf 1958118)) (lf 123151745089547)) (node (node (lf 125355869642914) (lf 1008900880974118956) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 1103492970386636836) (lf 5302214727) (lf 5302214727)) (node (lf 16040845503) (lf 107764488994884) (lf 16040845503) (lf 16040845503)) (lf 1035953265466703883))) (node (node (node (lf 1188989884648439812) (lf 119856968712276) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416606375) (lf 9150503897146556252218) (lf 12416606375) (lf 12416606375)) (node (lf 123710025113761) (lf 8559955859918876213260) (lf 123710025113761) (lf 123710025113761)) (lf 3440955)) (node (node (lf 85771907383428) (lf 981870486714236956) (lf 85771907383428) (lf 85771907383428)) (node (lf 4765294659) (lf 1117002666804428872) (lf 4765294659) (lf 4765294659)) (node (lf 7047274597) (lf 7674611227969055965204) (lf 7047274597) (lf 7047274597)) (lf 3375473)) (node (node (lf 4228112407) (lf 123151745466408) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874249) (lf 136347495776342) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007699) (lf 7674593220167616217120) (lf 1007699) (lf 1007699)) (lf 112155286732811)) (node (node (lf 57727112224777) (lf 8486529189186280128556) (lf 57727112224777) (lf 57727112224777)) (node (lf 123159329734856) (lf 134703731834954) (lf 123159329734856) (lf 123159329734856)) (node (lf 3350935) (lf 891820490707484740) (lf 3350935) (lf 3350935)) (lf 1008892088639291420))) (node (node (node (lf 9887797121270128132100) (lf 1117012564556841050) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136902151184537) (lf 9150593969139103825978) (lf 136902151184537) (lf 136902151184537)) (node (lf 15504023779) (lf 7674539165976971395084) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 101715631349897) (lf 900814488306286632) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042054213) (lf 112157300260940) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835915977) (lf 792718206879088662) (lf 136904835915977) (lf 136904835915977)) (lf 3219847)) (node (node (lf 1008911880453062808) (lf 136347495776296) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 7674593222366639472676) (lf 958549) (lf 958549)) (lf 105558888153099)) (node (node (lf 1417261) (lf 918844280247222324) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 1103512766159634536) (lf 52232641372183) (lf 52232641372183)) (lf 3260687) (lf 10201415720))))) (node (node (node (node (node (lf 155653) (lf 981879286968041516) (lf 155653) (lf 155653)) (node (lf 11068532857727317475340) (lf 1026930672914726964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120967255) (lf 7231754255613330292744) (lf 8120967255) (lf 8120967255)) (lf 3293463)) (node (node (lf 112710479093893) (lf 136349643374698) (lf 112710479093893) (lf 112710479093893)) (node (lf 11585104751532957909018) (lf 900825484228100160) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1035953273856082082) (lf 7010483400919983849484) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3260743)) (node (node (lf 1269787) (lf 1026915279751708712) (lf 1269787) (lf 1269787)) (node (lf 125907571876035) (lf 1035940071327055948) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355080077512) (lf 6272613643467817746454) (lf 136355080077512) (lf 136355080077512)) (lf 3473789)) (node (node (lf 3422871587) (lf 94563771777068) (lf 3422871587) (lf 3422871587)) (node (lf 119860459299010) (lf 1103463281961631756) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121147479) (lf 891809494249029668) (lf 8121147479) (lf 8121147479)) (lf 109956800512007))) (node (node (node (lf 106663500726404) (lf 102264782618682) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707655931444491223180) (lf 126450683002932) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610379350171) (lf 855780695350951944) (lf 122610379350171) (lf 122610379350171)) (lf 3195173)) (node (node (lf 1712305) (lf 900805692213329948) (lf 1712305) (lf 1712305)) (node (lf 12953559213) (lf 105560230510656) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229124) (lf 1044931879969292300) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178841)) (node (node (lf 18143888236565) (lf 102261695397928) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 136347495612500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7315497005) (lf 1044931880640380950) (lf 7315497005) (lf 7315497005)) (lf 85767544340491)) (node (node (lf 55528357437477) (lf 8043681230626878980140) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724033677) (lf 909811794976522266) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 909828290939273254) (lf 2105565) (lf 2105565)) (lf 126450683002891))) (node (node (node (lf 13221601413) (lf 981894680130830408) (lf 13221601413) (lf 13221601413)) (node (lf 1532083) (lf 8043645209526441345082) (lf 1532083) (lf 1532083)) (node (lf 53332690034775) (lf 6051198665889813790732) (lf 53332690034775) (lf 53332690034775)) (lf 3457325)) (node (node (lf 1220629) (lf 8412616103305648078876) (lf 1220629) (lf 1220629)) (node (lf 21475368992) (lf 109956934828104) (lf 21475368992) (lf 21475368992)) (node (lf 131407277777063) (lf 6051252713483388846100) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 8117414157133615939732) (lf 112155823800360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047028807) (lf 119853881704534) (lf 7047028807) (lf 7047028807)) (node (lf 202317522370640) (lf 7305631313796454940698) (lf 202317522370640) (lf 202317522370640)) (lf 94561490010123)) (node (node (lf 56627600613411) (lf 1026915279752052780) (lf 56627600613411) (lf 56627600613411)) (node (lf 1712209) (lf 1103490771497566246) (lf 1712209) (lf 1712209)) (node (lf 15973728446) (lf 891817191635730494) (lf 15973728446) (lf 15973728446)) (lf 1117019159478976523))) (node (node (node (lf 109961364447364) (lf 136349643374676) (lf 109961364447364) (lf 109961364447364)) (node (lf 12819259559) (lf 1116994970223018042) (lf 12819259559) (lf 12819259559)) (node (lf 9445746397716005126304) (lf 828744804203675660) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244351)) (node (node (lf 1252047976952643590) (lf 1116978477548617756) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 14161584323) (lf 8412724213885960978504) (lf 14161584323) (lf 14161584323)) (node (lf 7047274537) (lf 909823891684802580) (lf 7047274537) (lf 7047274537)) (lf 3506545)) (node (node (lf 1297089471455674396) (lf 1008926169741606952) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 128107132035271) (lf 9150621008329054142554) (lf 128107132035271) (lf 128107132035271)) (node (lf 111830139851395718072385586) (lf 1044931881311469600) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126450682724363)) (node (node (lf 58827831877675) (lf 900822184887795764) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 134705745100904) (lf 6107619411) (lf 6107619411)) (node (lf 3227913) (lf 8781541999571487998020) (lf 3227913) (lf 3227913)) (lf 94568200896552)))) (node (node (node (node (lf 286731) (lf 105563317338164) (lf 286731) (lf 286731)) (node (lf 130304007577771) (lf 981896874993221684) (lf 130304007577771) (lf 130304007577771)) (node (lf 8120868937) (lf 7674512142180183867400) (lf 8120868937) (lf 8120868937)) (lf 3277083)) (node (node (lf 647199) (lf 918820090991149084) (lf 647199) (lf 647199)) (node (lf 105015911276715) (lf 918839882871832640) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678076773038304280644) (lf 8191075021639542636556) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440973)) (node (node (lf 85231410240267290920763402) (lf 109955995041832) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907571875973) (lf 1008918473831350348) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261412394) (lf 7305631311597431685142) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 85772107743243)) (node (node (lf 15235063971) (lf 94565113954348) (lf 15235063971) (lf 15235063971)) (node (lf 14631395522) (lf 134701986709516) (lf 14631395522) (lf 14631395522)) (node (lf 141303956185273) (lf 7305793448880598712356) (lf 141303956185273) (lf 141303956185273)) (lf 112157300195339))) (node (node (node (lf 2483101701) (lf 1026922979823222842) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 1035947767908483124) (lf 3154468903) (lf 3154468903)) (node (lf 120410684874907) (lf 936845488643768328) (lf 120410684874907) (lf 120410684874907)) (lf 3227943)) (node (node (lf 1812111379) (lf 981870486713958428) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 5682272796012252938260) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473755)) (node (node (lf 10477894764999764770828) (lf 1026926274868150312) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 126457260597442) (lf 1117012562409111636) (lf 126457260597442) (lf 126457260597442)) (node (lf 130307430383788) (lf 7305766419586253045782) (lf 130307430383788) (lf 130307430383788)) (lf 1035913683047514123)) (node (node (lf 29140078338053) (lf 918828887621337132) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854109071898132620) (lf 96767761621024) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007229) (lf 8560226090190170095654) (lf 2007229) (lf 2007229)) (lf 119853881704459))) (node (node (node (lf 7231862348606289805445) (lf 109961364193352) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550824083) (lf 8043681238323460374586) (lf 12550824083) (lf 12550824083)) (node (lf 6510338129) (lf 828743704692031500) (lf 6510338129) (lf 6510338129)) (lf 3391797)) (node (node (lf 46732801187861) (lf 8412634117704157593628) (lf 46732801187861) (lf 46732801187861)) (node (lf 7121298999747529801888) (lf 109958277005384) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 2214846491) (lf 5772050472) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 123152416637014) (lf 57729796874309) (lf 57729796874309)) (node (lf 958547) (lf 828753601236353050) (lf 958547) (lf 958547)) (lf 1026915279751708683)) (node (node (lf 10847144907794660253702) (lf 8412697176895033917484) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6510223437) (lf 16443179184) (lf 6510223437) (lf 6510223437)) (node (lf 17249018081) (lf 909834888680128580) (lf 17249018081) (lf 17249018081)) (lf 85772107939868))) (node (node (node (lf 614411) (lf 126454038577238) (lf 614411) (lf 614411)) (node (lf 104465954128022) (lf 1035930175722405946) (lf 104465954128022) (lf 104465954128022)) (node (lf 7181475939) (lf 6051225687487578062860) (lf 7181475939) (lf 7181475939)) (lf 3408193)) (node (node (lf 10201784466) (lf 981870487788011548) (lf 10201784466) (lf 10201784466)) (node (lf 15235342531) (lf 9150611991234194735176) (lf 15235342531) (lf 15235342531)) (node (lf 7047258153) (lf 1044936278552674324) (lf 7047258153) (lf 7047258153)) (lf 3375481)) (node (node (lf 123705863938201) (lf 1117012562409111592) (lf 123705863938201) (lf 123705863938201)) (node (lf 128107132035209) (lf 1117015860944126048) (lf 128107132035209) (lf 128107132035209)) (node (lf 1859795) (lf 8191237162221244547104) (lf 1859795) (lf 1859795)) (lf 102260219002891)) (node (node (lf 90068884478223274941366282) (lf 1116994970222805044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1103490773510832196) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 8781587036667273412678) (lf 3178765) (lf 3178765)) (lf 109961363914792)))) (node (node (node (node (lf 548899) (lf 10201251892) (lf 548899) (lf 548899)) (node (lf 130303739125901) (lf 119852807913524) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794139) (lf 792723703497785352) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 1319053) (lf 85769020833820) (lf 1319053) (lf 1319053)) (node (lf 855787295844221098) (lf 981890277923520576) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108474425541) (lf 828753600296828940) (lf 128108474425541) (lf 128108474425541)) (lf 3244369)) (node (node (lf 120407060603027) (lf 123151745187880) (lf 120407060603027) (lf 120407060603027)) (node (lf 8412634141899923931268) (lf 1035940071595622476) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 792724803948953622) (lf 7315742821) (lf 7315742821)) (lf 105563317338123)) (node (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1044912087619141644) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153058410180968632) (lf 882802295128490022) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 119852807913483))) (node (node (node (lf 2483200005) (lf 105563317502016) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 1035951066443415604) (lf 7449468967) (lf 7449468967)) (node (lf 990912328639266970) (lf 7674728314962298044424) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457321)) (node (node (lf 12013707411) (lf 837755299711893532) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 1116998268758081600) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 7674521155976508391444) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 1279039888305586188) (lf 109956800512040) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1646665) (lf 1117015860944044116) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 7674728322658879438870) (lf 7449960495) (lf 7449960495)) (lf 94560953106443)) (node (node (lf 125905692565667) (lf 918828889097732140) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 134701986906148) (lf 5436465223) (lf 5436465223)) (node (lf 1153055660864929980) (lf 1044931881982558250) (lf 1153055660864929980) (lf 1153055660864929980)) (lf 123152416636939))) (node (node (node (lf 581639) (lf 1026932875427872844) (lf 581639) (lf 581639)) (node (lf 11363716796102272647188) (lf 9150485882748046737466) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522869)) (node (node (lf 702645114753925252) (lf 981870486714220572) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9445602264933327044768) (lf 1026930672914841672) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1044962122311188646) (lf 792724803814735892) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3506539)) (node (node (lf 2080595991) (lf 7114227752) (lf 2080595991) (lf 2080595991)) (node (lf 57729259970569) (lf 1117018059967332438) (lf 57729259970569) (lf 57729259970569)) (node (lf 974931) (lf 792723705108398112) (lf 974931) (lf 974931)) (lf 1116987273641295883)) (node (node (lf 22542605918217) (lf 8412724198492798189612) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432137) (lf 107763951689796) (lf 14027432137) (lf 14027432137)) (node (lf 3227907) (lf 1071965574777389126) (lf 3227907) (lf 3227907)) (lf 85772108202012))) (node (node (node (lf 42334217805837) (lf 1026940572009267290) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953526425) (lf 9150566947541339553850) (lf 12953526425) (lf 12953526425)) (node (lf 6913024035) (lf 7231817308207136849932) (lf 6913024035) (lf 6913024035)) (lf 3522881)) (node (node (lf 101715094462601) (lf 9150620974244193681436) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505150531) (lf 981896874993287244) (lf 55530505150531) (lf 55530505150531)) (node (lf 7047028777) (lf 8781541973183208931348) (lf 7047028777) (lf 7047028777)) (lf 3473785)) (node (node (lf 15100813465) (lf 1035953265466703912) (lf 15100813465) (lf 15100813465)) (node (lf 1044945627757707400) (lf 134701181263908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 8191291205416773091360) (lf 2007157) (lf 2007157)) (lf 102261695397899)) (node (node (lf 12483657899) (lf 1008911876090232884) (lf 12483657899) (lf 12483657899)) (node (lf 6376054855) (lf 1103496271471706186) (lf 6376054855) (lf 6376054855)) (lf 3162383) (lf 119856968712232)))) (node (node (node (node (lf 1597573) (lf 126454038577204) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 136347495596084) (lf 103915460010125) (lf 103915460010125)) (node (lf 12765696389844702937114) (lf 828753600028393480) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178785)) (node (node (lf 1450121) (lf 774704903452196892) (lf 1450121) (lf 1450121)) (node (lf 855786745484361882) (lf 981890277923536960) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 125909316706469) (lf 8191120057635816423436) (lf 125909316706469) (lf 125909316706469)) (lf 3391829)) (node (node (lf 119857237680274) (lf 900822184887795752) (lf 119857237680274) (lf 119857237680274)) (node (lf 56630687899719) (lf 123151745466452) (lf 56630687899719) (lf 56630687899719)) (node (lf 893005) (lf 855780696290476054) (lf 893005) (lf 893005)) (lf 774704900767711243)) (node (node (lf 24741763391523) (lf 8412580083304722071596) (lf 24741763391523) (lf 24741763391523)) (node (lf 12249124496039062568972) (lf 134701986791446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1007725) (lf 1044931881714122790) (lf 1007725) (lf 1007725)) (lf 136347495596039))) (node (node (node (lf 11074084997) (lf 1116998270905679936) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1117018059967332404) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 8265060189303468556360) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 7010456383720266088468) (lf 131407277777123) (lf 131407277777123)) (lf 3375461)) (node (node (lf 103914386137229) (lf 1026930672914726952) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 136347495776340) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976913) (lf 6051252716781923729434) (lf 7449976913) (lf 7449976913)) (lf 125351036780555)) (node (node (lf 1026915284114751620) (lf 1026915279752036396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 17181819102) (lf 108864000622662) (lf 17181819102) (lf 17181819102)) (lf 125351439925259))) (node (node (node (lf 9740205152082650513412) (lf 123155503644756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416606359) (lf 102260353433658) (lf 12416606359) (lf 12416606359)) (node (lf 123709890896033) (lf 8781316788803793485836) (lf 123709890896033) (lf 123709890896033)) (lf 3473723)) (node (node (lf 85772108734596) (lf 1008892084881113116) (lf 85772108734596) (lf 85772108734596)) (node (lf 5033730115) (lf 8265123239698251857992) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 101166882127892) (lf 66527500755045) (lf 66527500755045)) (lf 3408241)) (node (node (lf 6375596055) (lf 125351037157416) (lf 6375596055) (lf 6375596055)) (node (lf 7047028745) (lf 1008926170412744794) (lf 7047028745) (lf 7047028745)) (node (lf 1007667) (lf 101166882226208) (lf 1007667) (lf 1007667)) (lf 5637570571)) (node (node (lf 1333122667058085924) (lf 1026915280154820652) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1728595) (lf 114361021407312) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 936857586492899398) (lf 3449251) (lf 3449251)) (lf 1026906487148806172))) (node (node (node (lf 11611119757) (lf 1026943870544150624) (lf 11611119757) (lf 11611119757)) (node (lf 136352328261784) (lf 9150611983537613340730) (lf 136352328261784) (lf 136352328261784)) (node (lf 15369789635) (lf 6051252709085342334988) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 6789122479188201341064) (lf 94563637493800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042086981) (lf 1117004865827668044) (lf 55531042086981) (lf 55531042086981)) (node (lf 136904835899593) (lf 828747003898052630) (lf 136904835899593) (lf 136904835899593)) (lf 3375485)) (node (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 958517) (lf 792727003911766052) (lf 958517) (lf 958517)) (lf 1008911876090232843)) (node (node (lf 1351104630041640972) (lf 109956800512052) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510272597) (lf 5460866824533992112136) (lf 6510272597) (lf 6510272597)) (lf 3326223) (lf 136349643374632))))) (node (node (node (node (node (lf 286725) (lf 1026915283241828396) (lf 286725) (lf 286725)) (node (lf 1351139264859242508) (lf 1117002666804314164) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8120885321) (lf 5682263782215928414216) (lf 8120885321) (lf 8120885321)) (lf 3326231)) (node (node (lf 112711552966797) (lf 774704900767809564) (lf 112711552966797) (lf 112711552966797)) (node (lf 11585104751532957843482) (lf 900825484362317888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 7231844329804901122060) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 50031738724379) (lf 94565113888808) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 112157300277324) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 792721505414021142) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 11208532131) (lf 981879282806980652) (lf 11208532131) (lf 11208532131)) (node (lf 13691871426) (lf 693631316683603980) (lf 13691871426) (lf 13691871426)) (node (lf 7986798679) (lf 909823892758544420) (lf 7986798679) (lf 7986798679)) (lf 109956800512011))) (node (node (node (lf 1089541) (lf 102264782635066) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 7114244148) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610245066955) (lf 882802293115224072) (lf 122610245066955) (lf 122610245066955)) (lf 3309861)) (node (node (lf 936845490254872712) (lf 918820090991247388) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 12953559197) (lf 1116998268757917760) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041039229092) (lf 7453376395475658784780) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277145)) (node (node (lf 18143888236557) (lf 1116994970222805032) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 1008926169741606996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 1071953478404653078) (lf 15906676941) (lf 15906676941)) (lf 85767678558219)) (node (node (lf 29139809902597) (lf 8265042159511796252716) (lf 29139809902597) (lf 29139809902597)) (node (lf 8707854109071898132676) (lf 909811795379175450) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2105533) (lf 936849888703545382) (lf 2105533) (lf 2105533)) (lf 136347495612427))) (node (node (node (lf 11074183301) (lf 1008916277895102536) (lf 11074183301) (lf 11074183301)) (node (lf 1466531) (lf 9150449853951027707962) (lf 1466531) (lf 1466531)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435)) (lf 3506477)) (node (node (lf 29139004465171) (lf 9150485866255372320796) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691389105) (lf 981894675970031688) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608413863) (lf 6125039689778361270292) (lf 128108608413863) (lf 128108608413863)) (lf 3539301)) (node (node (lf 8117414157133615939724) (lf 112155958018088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528713) (lf 1117012562409111638) (lf 4899528713) (lf 4899528713)) (node (lf 202317522337872) (lf 7674566195271317061658) (lf 202317522337872) (lf 202317522337872)) (lf 918828887084204043)) (node (node (lf 10846892702916925472774) (lf 1035922479141011500) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465229) (lf 1103509463195516966) (lf 5436465229) (lf 5436465229)) (node (lf 2105593) (lf 936853187909517374) (lf 2105593) (lf 2105593)) (lf 136347495776267))) (node (node (node (lf 106507) (lf 119856968712278) (lf 106507) (lf 106507)) (node (lf 12013854871) (lf 981886979388653626) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214564843680) (lf 7231799293808627335180) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277119)) (node (node (lf 1252047977422446598) (lf 8265123215508996046876) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 15235326147) (lf 1008916274808094792) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 936845489449074708) (lf 66527500754985) (lf 66527500754985)) (lf 3539313)) (node (node (lf 1297089473536073756) (lf 1026940568519524392) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 128106595147913) (lf 1117012562409242714) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007267) (lf 891813892027105312) (lf 2007267) (lf 2007267)) (lf 7113965579)) (node (node (lf 58827831894059) (lf 102260219002932) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 127555160989800) (lf 6107586627) (lf 6107586627)) (node (lf 3260681) (lf 8560226106682844512324) (lf 3260681) (lf 3260681)) (lf 10200973352)))) (node (node (node (node (lf 548875) (lf 109961363914804) (lf 548875) (lf 548875)) (node (lf 103915460059301) (lf 112157300195380) (lf 103915460059301) (lf 103915460059301)) (node (lf 8120967241) (lf 792716006916276232) (lf 8120967241) (lf 8120967241)) (lf 3293467)) (node (node (lf 647215) (lf 85767678656540) (lf 647215) (lf 647215)) (node (lf 105015911276699) (lf 8412634137495366893632) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280612) (lf 7231862344203410636812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 85232590831888008332066826) (lf 5637570600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 9150593979034708475980) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288167125515646877738) (lf 7674566193072293806102) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10200875019)) (node (node (lf 11476983971) (lf 1116987273641361452) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 96766419492876) (lf 1679437) (lf 1679437)) (node (lf 140754200461544) (lf 7674728330355460833316) (lf 140754200461544) (lf 140754200461544)) (lf 1117004865827602439))) (node (node (node (lf 4630585349) (lf 102264782798906) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 119853881704500) (lf 4228243499) (lf 4228243499)) (node (lf 999920078253867210) (lf 1044931879700856840) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 1812127763) (lf 1026906483658752028) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 9150593972437638709312) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (lf 3490139)) (node (node (lf 1279039888305635348) (lf 105560230330408) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 126457260597442) (lf 1026943867054456916) (lf 126457260597442) (lf 126457260597442)) (node (lf 1957999) (lf 7453340372176197894166) (lf 1957999) (lf 1957999)) (lf 85769020735499)) (node (node (lf 55528894341157) (lf 8043699245025388494892) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854107422429315212) (lf 134701986873376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941725) (lf 855780697632653354) (lf 1941725) (lf 1941725)) (lf 1117012562409111563))) (node (node (node (lf 73735) (lf 1117002668952191048) (lf 73735) (lf 73735)) (node (lf 29140480991253) (lf 8265042167208377647162) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510338081) (lf 7010429357724455305228) (lf 6510338081) (lf 6510338081)) (lf 3424565)) (node (node (lf 46732801122309) (lf 918820093004709916) (lf 46732801122309) (lf 46732801122309)) (node (lf 9445602264933595545776) (lf 1117002666804412488) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407143297191) (lf 7674566191972782178324) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)) (node (node (lf 2214846487) (lf 119852807913512) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 1117015860944044118) (lf 44535120437257) (lf 44535120437257)) (node (lf 958515) (lf 792727003240677402) (lf 958515) (lf 958515)) (lf 1035922479140667403)) (node (node (lf 10847144907794593103878) (lf 8486484153190006341676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6510223433) (lf 12349472891) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 936856486444400708) (lf 17249018049) (lf 17249018049)) (lf 864776900563173404))) (node (node (node (lf 1155085) (lf 10201415766) (lf 1155085) (lf 1155085)) (node (lf 101167016493206) (lf 102261695627322) (lf 101167016493206) (lf 101167016493206)) (node (lf 6778806307) (lf 6125012663782550487052) (lf 6778806307) (lf 6778806307)) (lf 3440961)) (node (node (lf 84122774184073) (lf 9150566931048665137180) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161633475) (lf 9150620998433449492552) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 7674728321559367811092) (lf 66527500738601) (lf 66527500738601)) (lf 3408249)) (node (node (lf 12953329821) (lf 1026943867054456872) (lf 12953329821) (lf 12953329821)) (node (lf 1044949476249747652) (lf 9150621013826612281444) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1859763) (lf 7453376406470775062560) (lf 1859763) (lf 1859763)) (lf 102260353220619)) (node (node (lf 90068884532267569981440010) (lf 900825483422728244) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119860928987282) (lf 1103509465208782916) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195149) (lf 8781587038866296668234) (lf 3195149) (lf 3195149)) (lf 112160387203112)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856968712244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 123151745450036) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909840411) (lf 7305649318299359805448) (lf 52232909840411) (lf 52232909840411)) (lf 3473693)) (node (node (lf 1450125) (lf 1116978477548240924) (lf 1450125) (lf 1450125)) (node (lf 855787295844221082) (lf 1008911876090396736) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425509) (lf 7674593209172499939340) (lf 128108474425509) (lf 128108474425509)) (lf 3260753)) (node (node (lf 120409073885339) (lf 125351036878888) (lf 120409073885339) (lf 120409073885339)) (node (lf 1026930679425286276) (lf 9150621000632472748108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742797) (lf 7674593214670058078230) (lf 7315742797) (lf 7315742797)) (lf 10201235467)) (node (node (lf 15235113123) (lf 7379562415175108132908) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 1103472078591655956) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007723) (lf 891809494383247398) (lf 1007723) (lf 1007723)) (lf 123151745449991))) (node (node (node (lf 4630683653) (lf 105563317518400) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 123152416636980) (lf 7449600047) (lf 7449600047)) (node (lf 15101305051) (lf 8560172030501967134728) (lf 15101305051) (lf 15101305051)) (lf 3522857)) (node (node (lf 14161191059) (lf 9150422815860589019164) (lf 14161191059) (lf 14161191059)) (node (lf 12953575611) (lf 918844280784126024) (lf 12953575611) (lf 12953575611)) (node (lf 61029808136231) (lf 6051225691885624573972) (lf 61029808136231) (lf 61029808136231)) (lf 3490145)) (node (node (lf 103914654638235) (lf 109956934729768) (lf 103914654638235) (lf 103914654638235)) (node (lf 44535120453701) (lf 125351439925332) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927759) (lf 7674755344256643710998) (lf 7449927759) (lf 7449927759)) (lf 3489988619)) (node (node (lf 125905692565637) (lf 9150503889449974857772) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 96768030105636) (lf 6376005711) (lf 6376005711)) (node (lf 17248936127) (lf 909828291207708714) (lf 17248936127) (lf 17248936127)) (lf 1117015860944044039))) (node (node (node (lf 1122313) (lf 1117004867975446604) (lf 1122313) (lf 1122313)) (node (lf 1387172460461588500) (lf 918836584336949306) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025212113) (lf 7674512144379207122956) (lf 123710025212113) (lf 123710025212113)) (lf 3359035)) (node (node (lf 85772108734610) (lf 1008892084881096732) (lf 85772108734610) (lf 85772108734610)) (node (lf 9445602263833815416992) (lf 1035937872303800392) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1071983720075411622) (lf 828753600833699860) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307)) (node (node (lf 4228112411) (lf 136347495596072) (lf 4228112411) (lf 4228112411)) (node (lf 7047094345) (lf 126450951569494) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 792724804620042272) (lf 974899) (lf 974899)) (lf 102258474123275)) (node (node (lf 57727112241189) (lf 1008900881645305900) (lf 57727112241189) (lf 57727112241189)) (node (lf 15101206733) (lf 134703463399494) (lf 15101206733) (lf 15101206733)) (node (lf 3260675) (lf 1044946176036372554) (lf 3260675) (lf 3260675)) (lf 85772108218396))) (node (node (node (lf 9887652997285959254020) (lf 1035947771264024666) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711688377) (lf 8412724206189379584058) (lf 16711688377) (lf 16711688377)) (node (lf 7181459523) (lf 7305604284502109274124) (lf 7181459523) (lf 7181459523)) (lf 3547567)) (node (node (lf 101715631349909) (lf 1116978477548781596) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 1008918473160163404) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835916005) (lf 8560226080294565445652) (lf 136904835916005) (lf 136904835916005)) (lf 3539321)) (node (node (lf 123708011454617) (lf 1117018059967332392) (lf 123708011454617) (lf 123708011454617)) (node (lf 1044949476249747592) (lf 1103472077786349576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 991349) (lf 8781587015776552484896) (lf 991349) (lf 991349)) (lf 1116994970222805003)) (node (node (lf 102266125508770) (lf 1026926274868150324) (lf 102266125508770) (lf 102266125508770)) (node (lf 6376054807) (lf 1103509465611436106) (lf 6376054807) (lf 6376054807)) (lf 3211535) (lf 123155503644712)))) (node (node (node (node (lf 1335443) (lf 10201415732) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 119852807929908) (lf 130303739076749) (lf 130303739076749)) (node (lf 12765696388194831515674) (lf 7305658325498614562824) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211553)) (node (node (lf 1712265) (lf 8412490002516081475612) (lf 1712265) (lf 1712265)) (node (lf 12953559227) (lf 1008911876090413120) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132901) (lf 101166882062348) (lf 130307766132901) (lf 130307766132901)) (lf 3424597)) (node (node (lf 119859250954395) (lf 102260219002920) (lf 119859250954395) (lf 119859250954395)) (node (lf 98530627489893313900199942) (lf 125351037157460) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 892973) (lf 882802294054748182) (lf 892973) (lf 892973)) (lf 85765396856843)) (node (node (lf 29139809902627) (lf 9150449846254446313516) (lf 29139809902627) (lf 29139809902627)) (node (lf 12249124497688531337228) (lf 1103489670912180246) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 208915397509228) (lf 1071953479478394918) (lf 208915397509228) (lf 208915397509228)) (lf 136347495596043))) (node (node (node (lf 13221568645) (lf 918844285347528776) (lf 13221568645) (lf 13221568645)) (node (lf 3959857203) (lf 1117019159478976564) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 5534689831825006821388) (lf 15101304989) (lf 15101304989)) (lf 3375405)) (node (node (lf 12013756563) (lf 900805693153017884) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 8412634141893413404744) (lf 21475369022) (lf 21475369022)) (node (lf 128108608643271) (lf 7231817312605183361044) (lf 128108608643271) (lf 128108608643271)) (lf 3391845)) (node (node (lf 121506572181645) (lf 1035937872303685672) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436416071) (lf 1008926169741606998) (lf 5436416071) (lf 5436416071)) (node (lf 7449944145) (lf 6125039693076896153626) (lf 7449944145) (lf 7449944145)) (lf 126450682626059)) (node (node (lf 125355399856260) (lf 94565114216492) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 1103509463061299236) (lf 6375989319) (lf 6375989319)) (node (lf 17181819070) (lf 114361558761552) (lf 17181819070) (lf 17181819070)) (lf 1117018059967332359))) (node (node (node (lf 1188989886728839174) (lf 125354526933076) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12819308711) (lf 1008908577555513402) (lf 12819308711) (lf 12819308711)) (node (lf 1153045214564942032) (lf 5903633720499123699724) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506491)) (node (node (lf 1237015) (lf 1026906483659030556) (lf 1237015) (lf 1237015)) (node (lf 5033746499) (lf 8412697192288196706376) (lf 5033746499) (lf 5033746499)) (node (lf 57731273498665) (lf 855780696156258324) (lf 57731273498665) (lf 57731273498665)) (lf 3441009)) (node (node (lf 1318945) (lf 126450683002920) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 9150593986731289870426) (lf 114912455614661) (lf 114912455614661)) (node (lf 811091) (lf 855780696961564704) (lf 811091) (lf 811091)) (lf 5771788299)) (node (node (lf 1333122667058085896) (lf 9150611975841031946284) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 5839167571) (lf 134704134488144) (lf 5839167571) (lf 5839167571)) (node (lf 3482023) (lf 1071965575314260038) (lf 3482023) (lf 3482023)) (lf 1035913686403563548))) (node (node (node (lf 13758603405) (lf 1117015863091724384) (lf 13758603405) (lf 13758603405)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 6125039685380314759180) (lf 15369789603) (lf 15369789603)) (lf 3162439)) (node (node (lf 720660063086346376) (lf 94563771711528) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55530505150469) (lf 981896874993303628) (lf 55530505150469) (lf 55530505150469)) (node (lf 136355080093924) (lf 7010456384819777716246) (lf 136355080093924) (lf 136355080093924)) (lf 3391869)) (node (node (lf 2617548835) (lf 900814488306352172) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 1103490769484300296) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 101166882258980) (lf 2040053) (lf 2040053)) (lf 1035933474257109003)) (node (node (lf 1351139264859291684) (lf 109956934729780) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 5839167561) (lf 5682227753418909384712) (lf 5839167561) (lf 5839167561)) (lf 3162391) (lf 94568200962092))))) (node (node (node (node (node (lf 548869) (lf 1116987275789402156) (lf 548869) (lf 548869)) (node (lf 97318390292645) (lf 112155823800372) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510256201) (lf 5903624711100845686792) (lf 6510256201) (lf 6510256201)) (lf 3195163)) (node (node (lf 918828892453707908) (lf 85765396955164) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11585104749883086422042) (lf 8265042170506912530496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 55531981545509) (lf 7305631306099873546252) (lf 55531981545509) (lf 55531981545509)) (lf 3342667)) (node (node (lf 50031738740763) (lf 1116987273641295912) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 1117004865827684428) (lf 125907840344261) (lf 125907840344261)) (node (lf 109412288176133265261609034) (lf 828750302432985110) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539325)) (node (node (lf 11476967587) (lf 1008900880973856812) (lf 11476967587) (lf 11476967587)) (node (lf 14631403723) (lf 1103472078054785036) (lf 14631403723) (lf 14631403723)) (node (lf 2039929) (lf 936845490522816548) (lf 2039929) (lf 2039929)) (lf 1026932871938015243))) (node (node (node (lf 872488965) (lf 981886983549435962) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136347495612468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066907) (lf 891809492369981448) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 1204243) (lf 85767544537116) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 8265123235300205346880) (lf 12684992669) (lf 12684992669)) (node (lf 9003056068993060733092) (lf 8781541968785162420236) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359067)) (node (node (lf 15944730714125) (lf 105558888153128) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007083520195) (lf 1026940568519524436) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 909828289865531414) (lf 15906676909) (lf 15906676909)) (lf 981870486713761803)) (node (node (lf 55528894308389) (lf 8412616112101741101100) (lf 55528894308389) (lf 55528894308389)) (node (lf 8117504253868195217548) (lf 936833393143447578) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007277) (lf 999900283486847014) (lf 2007277) (lf 2007277)) (lf 1026940568519524363))) (node (node (node (lf 13221666949) (lf 1026930676404617288) (lf 13221666949) (lf 13221666949)) (node (lf 1466515) (lf 900822185693216826) (lf 1466515) (lf 1466515)) (node (lf 15034212570) (lf 6272559594774731063308) (lf 15034212570) (lf 15034212570)) (lf 3522861)) (node (node (lf 46732801122323) (lf 918820091528314908) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115557171377) (lf 1008916274136907848) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143526599) (lf 7010483405318030360596) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)) (node (node (lf 8117414155484147122316) (lf 112157300195368) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 1026943867054456918) (lf 57729259986953) (lf 57729259986953)) (node (lf 202317388120144) (lf 8191075029336124031002) (lf 202317388120144) (lf 202317388120144)) (lf 981879282806915083)) (node (node (lf 88859811084653856798556166) (lf 1116987273641639980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465225) (lf 1103512761730449446) (lf 5436465225) (lf 5436465225)) (node (lf 2105569) (lf 1044939578966605886) (lf 2105569) (lf 2105569)) (lf 85772107841564))) (node (node (node (lf 221195) (lf 123155503644758) (lf 221195) (lf 221195)) (node (lf 12819161239) (lf 1008908577555529786) (lf 12819161239) (lf 12819161239)) (node (lf 1153045214430625952) (lf 7453160222693544607756) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3309887)) (node (node (lf 10256777031044682629126) (lf 8412697168098940895260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624729795) (lf 9150593976835685220424) (lf 13624729795) (lf 13624729795)) (node (lf 8121032805) (lf 1044931880506163220) (lf 8121032805) (lf 8121032805)) (lf 3359091)) (node (node (lf 10805813401) (lf 1035947767908483112) (lf 10805813401) (lf 10805813401)) (node (lf 128107132035269) (lf 9150612004428334268512) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007251) (lf 7674701306558673305632) (lf 2007251) (lf 2007251)) (lf 136347495333895)) (node (node (lf 58827831861283) (lf 981886979388424244) (lf 58827831861283) (lf 58827831861283)) (node (lf 6107586579) (lf 134706147754094) (lf 6107586579) (lf 6107586579)) (node (lf 3293449) (lf 8781587035567761784900) (lf 3293449) (lf 3293449)) (lf 102264782405672)))) (node (node (node (node (lf 286739) (lf 112160387203124) (lf 286739) (lf 286739)) (node (lf 95119232770189) (lf 1117004865827602484) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900407449786155080) (lf 5903651732698609958920) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 3326235)) (node (node (lf 9961593105864873558022) (lf 981870486713860124) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 105015911211163) (lf 9150503900445091135552) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076771388835266596) (lf 7453223273088327909388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490125)) (node (node (lf 85232590957989897410068490) (lf 5771788328) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026932878649893058) (lf 1026932872340865100) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1941613) (lf 8191075027137100775446) (lf 1941613) (lf 1941613)) (lf 94568200896523)) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1103496267310956556) (lf 44535388921925) (lf 44535388921925)) (node (lf 140754200461496) (lf 7674737337554715590692) (lf 140754200461496) (lf 140754200461496)) (lf 1117004865827602443))) (node (node (node (lf 1409392645) (lf 1116994972370796602) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1117012562409111604) (lf 7449468971) (lf 7449468971)) (node (lf 999920078253867162) (lf 1071953477465128968) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863)) (node (node (lf 10134659219) (lf 1035913683047710748) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244511) (lf 9150611986836148224064) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616135) (lf 792716007721582612) (lf 61029942616135) (lf 61029942616135)) (lf 3539291)) (node (node (lf 1279039888305635340) (lf 1116998268757737512) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15436677319) (lf 1035951066443415636) (lf 15436677319) (lf 15436677319)) (node (lf 7449960551) (lf 7674701301061115166742) (lf 7449960551) (lf 7449960551)) (lf 1116978477548142599)) (node (node (lf 88253503491431971867082756) (lf 8265060173910305767468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898083468) (lf 101165808181280) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941693) (lf 891809494651682858) (lf 1941693) (lf 1941693)) (lf 1026943867054456843))) (node (node (node (lf 188423) (lf 981896879154085964) (lf 188423) (lf 188423)) (node (lf 1387172460461703204) (lf 8412616119798322495546) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801)) (lf 3473717)) (node (node (lf 86321931657363) (lf 9150503880653881835548) (lf 86321931657363) (lf 86321931657363)) (node (lf 9445602264933595545760) (lf 981894675970048072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1071984270166999238) (lf 792723704303091732) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3441003)) (node (node (lf 4228128799) (lf 123151745450024) (lf 4228128799) (lf 4228128799)) (node (lf 7047028805) (lf 1035953265466703958) (lf 7047028805) (lf 7047028805)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735)) (lf 94565113888779)) (node (node (lf 15503515811) (lf 981879283881033772) (lf 15503515811) (lf 15503515811)) (node (lf 12396644407632502292552) (lf 134702926528574) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17248821441) (lf 936857585956028486) (lf 17248821441) (lf 17248821441)) (lf 900805697582202908))) (node (node (node (lf 24740957888517) (lf 136349643374678) (lf 24740957888517) (lf 24740957888517)) (node (lf 104465954029718) (lf 1116994970223034426) (lf 104465954029718) (lf 104465954029718)) (node (lf 7181492323) (lf 6272586616372495335436) (lf 7181492323) (lf 7181492323)) (lf 3473729)) (node (node (lf 101715094462613) (lf 9150593952646429409308) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235375299) (lf 1117002666804592712) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 7453376399873705295892) (lf 8121032777) (lf 8121032777)) (lf 3424633)) (node (node (lf 15100813469) (lf 123152416636968) (lf 15100813469) (lf 15100813469)) (node (lf 936859236700815496) (lf 1117018059967381604) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1728691) (lf 7674737335355692335136) (lf 1728691) (lf 1728691)) (lf 981886979388424203)) (node (node (lf 102815948431523) (lf 105558888153140) (lf 102815948431523) (lf 102815948431523)) (node (lf 5704818709) (lf 1103509465343000646) (lf 5704818709) (lf 5704818709)) (node (lf 3244301) (lf 8781650092559614853200) (lf 3244301) (lf 3244301)) (lf 10201235496)))) (node (node (node (node (lf 1204357) (lf 123155503644724) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 125351037141044) (lf 130304007577765) (lf 130304007577765)) (node (lf 12765696389844703002698) (lf 7674584199774221926408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3490077)) (node (node (lf 1712269) (lf 774704901304713244) (lf 1712269) (lf 1712269)) (node (lf 855787295844155546) (lf 1026926274868314176) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 130307497681093) (lf 828755799320117260) (lf 130307497681093) (lf 130307497681093)) (lf 3342673)) (node (node (lf 120409073868947) (lf 126450682724392) (lf 120409073868947) (lf 120409073868947)) (node (lf 1026932878448541828) (lf 1117004865827848268) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742765) (lf 792727002972241942) (lf 7315742765) (lf 7315742765)) (lf 136349643374599)) (node (node (lf 8338730055520019054755) (lf 864785692227010604) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124497688531386436) (lf 134701986775060) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1007707) (lf 909823892892762150) (lf 1007707) (lf 1007707)) (lf 126450682986507))) (node (node (node (lf 4630814725) (lf 981890282084319296) (lf 4630814725) (lf 4630814725)) (node (lf 12953460909) (lf 1117015860944044084) (lf 12953460909) (lf 12953460909)) (node (lf 14832853197) (lf 7674737322161552801800) (lf 14832853197) (lf 14832853197)) (lf 3162411)) (node (node (lf 10403111059) (lf 864776896133988380) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 918844280918343752) (lf 1581247) (lf 1581247)) (node (lf 108203214782563847118798918) (lf 6125012668180596998164) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795)) (node (node (lf 103914386186381) (lf 981894675969933352) (lf 103914386186381) (lf 103914386186381)) (node (lf 4899528773) (lf 1117018059967332436) (lf 4899528773) (lf 4899528773)) (node (lf 7449927727) (lf 8191291199919214952470) (lf 7449927727) (lf 7449927727)) (lf 112155286634507)) (node (node (lf 94569074278532) (lf 94563772039212) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 1103489671851704356) (lf 7449747535) (lf 7449747535)) (node (lf 17248805055) (lf 7674755355251759988778) (lf 17248805055) (lf 17248805055)) (lf 1117015860944044043))) (node (node (node (lf 1188972292462395396) (lf 10201251924) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12819308723) (lf 918836585679126586) (lf 12819308723) (lf 12819308723)) (node (lf 123710025212065) (lf 8191020978444014092300) (lf 123710025212065) (lf 123710025212065)) (lf 3391803)) (node (node (lf 83572884127876) (lf 1116978477548601372) (lf 83572884127876) (lf 83572884127876)) (node (lf 1597507) (lf 109958277021768) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7674593213570546450452) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 6375596059) (lf 119852807929896) (lf 6375596059) (lf 6375596059)) (node (lf 5436416009) (lf 1117019159478976598) (lf 5436416009) (lf 5436416009)) (node (lf 1007715) (lf 828753601639006240) (lf 1007715) (lf 1007715)) (lf 105557411659787)) (node (node (lf 57727112241161) (lf 9150593961442522431532) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206729) (lf 108863463317574) (lf 15101206729) (lf 15101206729)) (node (lf 3318163) (lf 1044949474571255888) (lf 3318163) (lf 3318163)) (lf 981870490875019292))) (node (node (node (lf 9887797112474035109892) (lf 119856968843354) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16711622809) (lf 8486511182484352008250) (lf 16711622809) (lf 16711622809)) (node (lf 7181459491) (lf 7453178237092054122508) (lf 7181459491) (lf 7181459491)) (lf 3178821)) (node (node (lf 101715094446217) (lf 864785690750451752) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 1026932871938080844) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608659657) (lf 5903651740395191353366) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)) (node (node (lf 15101075617) (lf 1117019159478976552) (lf 15101075617) (lf 15101075617)) (node (lf 1044949476249731208) (lf 134701986676744) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 958565) (lf 792724804888477732) (lf 958565) (lf 958565)) (lf 105558753935371)) (node (node (lf 12483649698) (lf 1116998268757737524) (lf 12483649698) (lf 12483649698)) (node (lf 5839052823) (lf 1103509466014089296) (lf 5839052823) (lf 5839052823)) (lf 3244303) (lf 125354526933032)))) (node (node (node (node (lf 1597587) (lf 136349643374644) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 123151745466420) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610379350227) (lf 7674593206973476683784) (lf 122610379350227) (lf 122610379350227)) (lf 3244321)) (node (node (lf 1450145) (lf 774704904928591900) (lf 1450145) (lf 1450145)) (node (lf 12685107373) (lf 1026926274868330560) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 855780695619387404) (lf 128108474179749) (lf 128108474179749)) (lf 3473749)) (node (node (lf 119859250946194) (lf 981886979388424232) (lf 119859250946194) (lf 119859250946194)) (node (lf 98531217785703672605851654) (lf 126450683002964) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 891809493309505558) (lf 7315693645) (lf 7315693645)) (lf 837755296490422283)) (node (node (lf 29140078370853) (lf 900814489111822380) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 1103472078994309146) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105589) (lf 882806693175001126) (lf 2105589) (lf 2105589)) (lf 123151745466375))) (node (node (node (lf 10000375941) (lf 109961364013128) (lf 10000375941) (lf 10000375941)) (node (lf 3557187619) (lf 136347495776308) (lf 3557187619) (lf 3557187619)) (node (lf 14832738461) (lf 5682263784414951669772) (lf 14832738461) (lf 14832738461)) (lf 3391789)) (node (node (lf 14161240211) (lf 8043681221830785957916) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 918844282260521032) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643239) (lf 7305604288900155785236) (lf 128108608643239) (lf 128108608643239)) (lf 3424613)) (node (node (lf 6936696433977169445004) (lf 109958276907048) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 1026940568519524438) (lf 57729796874311) (lf 57729796874311)) (node (lf 1657385143260479568) (lf 7010483408616565243930) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 7113867275)) (node (node (lf 125355869642884) (lf 1116987273641623596) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 134701986922534) (lf 7449731143) (lf 7449731143)) (node (lf 17181687998) (lf 127555698294888) (lf 17181687998) (lf 17181687998)) (lf 1117018059967332363))) (node (node (node (lf 110511187370117) (lf 126454038577236) (lf 110511187370117) (lf 110511187370117)) (node (lf 12819308695) (lf 1026922976333430842) (lf 12819308695) (lf 12819308695)) (node (lf 1013431976714698912) (lf 6272568601973985820684) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522875)) (node (node (lf 1252017190627065862) (lf 1035913683047989276) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 13356277955) (lf 981894677043822664) (lf 13356277955) (lf 13356277955)) (node (lf 8121032807) (lf 882802293920530452) (lf 8121032807) (lf 8121032807)) (lf 3457393)) (node (node (lf 35736342749213) (lf 7114244136) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595147973) (lf 1026940568922259546) (lf 128106595147973) (lf 128106595147973)) (node (lf 811059) (lf 882802294725836832) (lf 811059) (lf 811059)) (lf 119852807651339)) (node (node (lf 1333122667058069512) (lf 9150620983040286703660) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 6107603027) (lf 114361021456464) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 7674737355146901635140) (lf 3178761) (lf 3178761)) (lf 85772108382236))) (node (node (node (lf 13758734477) (lf 1117018062114979940) (lf 13758734477) (lf 13758734477)) (node (lf 34638576050203) (lf 1116994970223198266) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 6272613637970259607564) (lf 15504007363) (lf 15504007363)) (lf 3211591)) (node (node (lf 828750302635278484) (lf 981879282806915112) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926681079912863791333380) (lf 1008918473160179788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 7453178242589612261398) (lf 128108541542600) (lf 128108541542600)) (lf 3416479)) (node (node (lf 2885984291) (lf 918828887084269612) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1103496267042521096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 855780697230000164) (lf 2007269) (lf 2007269)) (lf 105560230330379)) (node (node (lf 11068532857727317475340) (lf 981894675969933364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8120885333) (lf 5903588682303826657288) (lf 8120885333) (lf 8120885333)) (lf 3227927) (lf 94568201224236))))))
set_option maxRecDepth 524288 in
private def p25096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e2ce8673057d0b9617282e30ae102b602b8e5f01591c162e28e168e071a3c38046ff815e03aa37ec01b1c391be60288e6a8bb30ee42ec46f7829a39a2378c0651d3d1ba626b8e3081bf053406f46e1829a3a6a36bc3b31d551b460328eac8d97166473d46c786ae38aa02bc04d00ad016e026805a80b3013402c405d809a0172285c5950a1514362ca850c8a13165428445078b2a141a20dc5970835105e2cb8416891f15dc247410b80ce042a0e2c051038901e60328078821b019c086410f80ce043a190c05306410c7e029831e80eb019403a431d80a60c72192c05306490c8e0298322839301440e441cd80a207320e3c051038d072e02881ca81c3013c07040e3809e038a072c04f01c90dfe035837e80ef019403b42538af6094a128c57b04a109562bd825487e315e41f8424f8af6093a0f6c06903d916262ba858885031664140441d8b2e107220cc59708310a1e2cc8286850b166414242838b320a0a248c5770921122e2bb848a891b15dc24646bf8de21b1a35bc6f10d7d19d637f86fc8c7f1bfc31f45d38dd2174a2f9c6f70be519ce33a86728cbf19d432f46538cea194a323c6750c8d18d633a86348c3319d430c46b58d6e1ad2356c6b70d591a8635b86a08d1f1adc34746178d6e185a364c6e10da11b0637086c88d1b1b8434646b18dc21b022b1c7090ac51a5e38486ca8cd319a434b46258d621892352c6d70d49188636b86208cf31be433c46238df2188a2cec7070b391c06382859c8dfb1bf42ce46e78e0616722eac7010b39158e3738562802b175400a45d38ba60052056c0ad009e399a742c57b1d093a662cb8e988b2715f42c944a58afe12922c6c57d0b19128e2bf84a2895715fc25544a78afe129a254c57f095116462be85909d870b9c1944ec18b8e16ca331c5250b65190e32781418dc2190a09fc1410b6204fa315c459088d0b4e31586e90cc50b2e16985a505951a1e334868681bf02a406f4ebf812a089a75ec01f062d3aee01083169d7306140de4eb781d2030231cc185037517e631c81ec811f17e4047460980a2182275ac3e31c1d3ace33e85de8bb3013403585d91d511b963728eb18cea19cc1614eaf869a0f3a756c02700f139ae735808e9d530ec402682dd1d513aae0268ea986820c7a74dc04d01c1199604785f90dae199415845f38be6023a738c27f0561398602681d30056015a317c04d1ce21ac431781c5001e00147304e71809a179c3018e709cd739ac0e5462d8dae1992304c0ad02a601a413f810b1d3617fc30445d1802a023c31685d08cf71ba433d4685830e0892333c6690d09183633386b10c193a9e020820f030e06da2fac5f5011d398e13f808f1cc6042a752c25d05a13a8e0228e809d4303d413d4e9f809a01d402c8e9d8bc617ba74dc0ad01bd3a661f18443083107a603481e88c9b1934378866d0585195e37f86569d2f17fc30f4e9585be0ca2749c04501ad3a460ba84669d1f2074746c86101961f7a745c5891d13167437686ff0df918ce37086328ddf1bc4377469b8dfe1a6a743c57b047a0942742c23d049d3a0e05680e69d0306140db4e7b8af608f473d41eb83d618e6047862d0c7118de37b86369cff1ba43154e7d8c3e178e37485e29cdb013c06f40e7809e023c73680e69cf7093c72782828cab1c2432a4e798af6093c72885888bdb1be42f64e098ac6167470486e69cef1be431c4e6b9cd618aa739c0511ce517ee0a58125011e01dc2f986f70bd51766342808f0bb217ea2fbc5f7011d39d6047831f0bee1a0637486809ce706040e34e7180ae000c06f4e6f9cda023a2fec5fd011d17fe37485fe9cdb17fc735c6e90bed17f62fc8e2901bd06a637b85fc834306840d481a5131139a6027802b00ae39760478e5d0bbd182e36b860a8d9b069c5a346278d9a189a733c15301bd399637b86268c0f1be4303467d8dee19f2731c6070c5b1be42fa461b8c36058a300c6010dae18b2730c0df00ae397e2fe86cd8dee177a2ebc5d70c5d06fe37f86cc837306e400c81be9cbb1bdc2f946df8a8217762ee86de9cb70b7c1964e59803600840db46fb8df61672727ce4f0ca9063e0c781910ae1395e03e83ae9cab04140964e518dda192e37f864a8bb71bbc2ed866d057917362ce84531ca21bf22c7c57d0b9a09d42c74e538312008a728c6ff0d65393e38486489c9b09440c5c59d0316193234ec6f10d391a9e35387090c211a6634c8e4b8e121a9a724c295052e09240f84e478c263916378864c9c87007400f84829c8310fc03e816f028938fe0ca81f09c7b0a942d94e3b802e007c1884e39853238de0c381f09c6b0ad414a4e3385ce0e2a718ce2b18760d0c61b46618dee1982717c5c91c5b0a8c2d94e2b86aa0cf461c4e298dae1802713c32b097a15c2712c5191c4715dc2488e218b3a1afc0c5c6f10e0106260c4818b0ae1387e21d83aa8b2717342c94e1d803e036270dc43b075d38662be85929c2f15f42c74e158b3a0af437e86ff0cd5384e21f82a70b65384621f85b29c1f165c1bd85151c1b105c705c59d0d4e382638486fa9c0f165c28a837b0a1538162ba8589091a1bb435ec6ff0d79380e0fe8e018b3a190c37087029bff10ec2d94dfd8b2e0dec20e4dfb816a02fc0a14df9817e046a6fbc51d0a8d37d62cb844307c6105a6f9c51d03f937c61e483cd1619) (q (ReplayFast.packedGroup 6 0xeaa7b5c3030616008a75ec0171d793da602180869ecf06647a9c57b1ea53d9635b86dc9daf3b5c02d4f6389ee128a7b0c2ab0b7931967b08c69071e31927b0c391072634ca7afc3d108cd3d7606183f09eb710fc1d54f598d62193a7abce451d093d56661812518853c1e783859c9ea7062c7424e898aea3a227a8c46b09193a267448f4f89e216227a6c4d709493d2e275848c9e930dec20b4f4789ea06f2655ccab187a04946564f4587c637f27a1c5c90b7d3d0625d85709e7f0f0c29fc6e70bba14fa79ec6df0dcd3cee37386b109153ce636485089d670ee47594f358c2a1422663c6e70bba150a641c5990ce906562cc819498e331c479a8cc7024e320a638cc711a7d3cde28d87009d3b08f472646d1804e016474e86d098f304a40918c7899771af433a8557091931c665d812918e13cd6091812518993cce0c681d0832b145c0f186fb0caa0a020c9c193032a15c2798c18503a13b4e16f8ed29ad7112c2288d6a9e5f0a3c08c4f2d8a32036a795c3df0831123e235848e9e0b3c142844f298a823c9e2ee86f29dc33b8418e4f25817a047a791c0491e43127c0de4f1f8092008a78ec5c70b7511fe23f85709cdf053473780e49e370aac0f082929e330acc12182929e2f10fc04281489e2b3c5448c84eb14753c5627884e712293c4678882d49e27138c2a04f118146119a06dc4690919035606d801701a93c3e27d858c9e1b146437d4f0b8af21b9a784c2791c2d3c1e30c813097471adc36743198af61b9a187c30f00360c623e1c6e70bba151a3e0c6a10e011ee6346839a8f63144c77d47a98a2e1bec34b850a8f471b9c364850c8f2f15ac25284a300920b8c18846598cb23914743478982e20b3a3bec6170e011dc623e80228e9b0f2c369c51b073115362a8848a884311f423d8022850b0a142e387b10f460fec3cb4285850a1ec421086ab0d5e1ab40a0865f0da61ea421a874d0f8216542a6474d8f82108435586c90a1e0a143d886d30f52111403580690a1614b42dd46d38da61084357865f0d561b240a086ad0f82144477d87b90efa149c3b8874c8efb165c2a646d38b2e108435682850f6210ec3c487970a3615e4380454d8a9a147428c874d0f721df42bf85b28a9b0194034854d0b661b4c3bec06700d20a7c783477188421aac0a0876380ca01a4100473d853e16ca369c2010e99108614287b108421ea422286d28e57032c098470387861172369c5390b75185636486e68843019c0358702850b019c03584210c2a0a1432e86ad0e790a1630a8421050a1cac21f86d2850b1854210806700d60a143be8efd0c22392c39ec51b0f1210dc38187a8850b1854210806700d60a142df84410e7a1844725841b0f5210dc369473d80ce0194098876301961e5a369c51b0f11185621087c30c2a1dc439e872b0da6019c034857f17461d3471787630efa08f477e82871dff19543084ba38a3a108230ac4210da62e8c3dc857f0b660a7c30a4ba38a32108239ec4210e7a1f0e28c87b88e7b1084369857f0b660a9c30ac51d0e991086369842117461df478487710f8601940348eff053e18543a687630282080c0cf873c9e133c242cc806700d23c2a5d1c06700d22e8c3b885990ec615ec5d24f0b8ec62e9637d823d0caa0a1a5d1c6d308420a743e1c5b30afa1e5c20487c2850b019c03482ab050a0ad43b847039df21e5a2a6c5730e0110862108f0b0e551086210877d00ce01ac77e86150c2218643468e4b1e1a1ea42cb841d0a961672210c06700d615343b882b50b7e110478787a9086e108c2108789174a2e8c3818f009e1f019c035859708361ab478487009e17019c0358439087e1e5c3d487891df23c0434686aa8a9b1664033806b00d23c2c1428287055615342df86e70df611043468e4b08361ea4786cf01086e1e22785c65f0b3a3c262bc87969e0f1dc43b18f03847a0a1a369c50f0da63c0c78087890a4a1f0477d87b89e0301ac0328f009e07143c03580690d1a1f042ca850d0a921b9a77dc06b00d23bea369c50f00d6019436986c90d1e3c0c28785250f821ee42ca85770dcd3c1637786ce9e071e24780c3cb07313bf603380651df93bfe033806505421cac77ec161025d3bee235850c9df30f7c20e412b80ce01ac032812b07323bde34686149deb005c0db4ef3870e0e2c1708e1a9de301140de4eef8bda19fa759c2dd068e0c7c759805a993f08d464f4eed805e013c77480df1dd706a42f54ee9825201d2773c57f03793b9621e81489dc700b419d831f1dc33acc02c4edf868a0d446e44edd816e046276dc529075911962138df888bf11942d1845e8c3b01d430e816280f300c41ca8078885b046408e80bf08593b6601f80d6898f104c22342eb898e15c2174c2eb05d215c2731c069045a398a2fcc069045a09fc2fc4ed78c4e071a76ac2e50621399e0be8e671cc13b4e1af832a9da3009c1a683951d9f016474e8076821709fc0aa810a9d9b0b6418e4ecb82c601dc30ec5ed0c393b2617283149d8f007406b4ec5847a0a02756c39500ed3aae01081bc9d3f11440b14e9b89820cc210ec21d043616ca74bc021062539ee22683f502c63a5c070461b8be6186a735c2df066139a62f1805a9ccf177c73281c484470b6418f421f844616bc10f4e5f85be38c61af83149c57392c20b4e1d893e06e2384c2df0629) (ReplayFast.packedGroup 6 0xe6420d87ab0d9e143c3bf43998c2a1b3c2d685a10a1e019c03580650d561abc34686191e020e643d983c308ce05740b8878a84271854367850f022a11143d38f010f6504be10987030c2a1b3c287872d025e165c3d584451ded04be30a86cf0af616b42d0850f00ce01ac032859d0dce1864346812f1dfa0e640ae87350f65084e30a86cf0af6143c03580650d161e1c10986e70d1a0e6c17d87988427019c03280690b2e16643d58773022a2e841098b848d171854367850f0e9e1d8c32281410d1e1a2c3bfcf010e7f11143d947038c2a1dfa095c1ff02563bec39f86150d9e16b42d0850f00d601943d38f0107321c0c3d947a78d1a1e9a77dc6150d9e143c396877f1df63bde3d98f011dee3bf277dc6cf0b5a1684287806700d6019422e8461078605741cc8ef7025d1cfe367838d0b5a1cfc08a842f1d1b10c41f483848e7f18542bd850f00ce01ac3d585970e021ab477c87988d1715ec3d585970dcd04ae0ff86150d9e143c09587b31e021a2c348868d0d6e191c39f47bb8af6166437347a78af6143c37385990ee51cfe30a857b0a1e1b9c2ab873f0f4d1ebe29685428f4f143c032806904021d3a39fc6150a1e1e1c3ac873e825707fc30a86cf0b5a168422e8461078605740b8817502551e2e097872c825707fc287872d1d1a04aa3c3c5270f751d1e37785888e6705c47b946158a1e1b3c399857b0b4201ac03486151df6142c286852d0aba16ec3a384410b2a1b9c707868d0f4e3c0422287ae8e8f16842dd84410b2a143c29386e71c1e1a343a38f01088a1d223a2c4f51c32097426846158a1e16542bd86148e6716542bd806500d21cda367c57b0a1e019403486cf0a4e14943c587330e891cde70082008d9f1b3c2bd850f00ca01a43c385290e961eec399c2010b2a3802367c50f1e261ccc294878b1df611ac36786b70eb21cda789c50f00d201940d682030f53190472286470af6093c2ad859c8e67143c3a78efb08d61b3c35b87590e651d9612182688eb3069c7a547358786119a371c5950f510a1634786e283ff1d9480386d50c8e1cd40ff82848e6b401c0df86db0e6a143c2978f1283ff401c36786b70e6a143c0ff87430a4e14a43b0875908d613ac802848a83ff400c3b487350a1e01940348ffd03fe16440d184f50ec1401e80187690a1e01ac7b78efb050a1d8427a85270b223ff43a1500585f61d6a801c7350eca400c36786ef1e9e160c3ae50038a1e01ac03280691df614343b085510a4e3d3c80187429ffb1cd4287806b00ca01a47fe87690402190431e86ef0d2e3d3c2a8850ca0071bb431f8200a0030ad42de4fff856e16f27fec2750b42143c03280690eae08047fe81410cde3d8415e4ffd8e6a143c035806500d214b47fe8743040218f434b850b0ec93ff628785270ec21d9477d84eb037e137636d854081b713740d1852101b53fee00e801703793fe614a829b053e38fa7fbc08d06453a0601d8e8086430b641904f9583023e527fac5c70b7d3fce02280d89fe30bec2474fef8a22146c28c8b0e9fbb13a47ee4fed86820d4a7e4c479099d24f626f84f112791ba67e486e89fd70a641038e388d8f3f243638c3a9f930d147e4493b9fba2bac278893a9fbb13cc27789749f372ce417d8b14913b3d942a0489b817e3e6a44cc899113a0bec44d41bb840e127c0c381ba912f06340f848919fba3652442c8851122225c0d3889c9123067c0d188ac910b221444881ad110d2ab67f58a9507fe2ab27f5c3fb08062a620b4c169054a1724167418f831e07427f4c06300360ca27f3c51f09153e0e2c084691f061622765c02f1d953f96214811a9fc706dc2544de18ade09c21a9cde1069a0d4c6f44de19bbe0d646f04fe182b23f025f5c35317d53f7e28c859c9fbb074c6c14fdb825201da765c1291d953f1e19f8fc69fb319cc15e4fd78542046a7eac65304a93f4e2c48e5104a13f4612a8fcf9eb21242739c22b1ce5399e0e98e669f9b0cdc6134fcb8aaa09427e4c35706b637a2070c6830d0238a42fb800901c13f1e19c8c329f8b11ac289848c9f8711e425245018a06140423c84a88bf7019c2fd4fc1846218ba6a1c64b04a9321e006832498eb31d46a18127190d31d6094812318e93a0e0d48e6c981f14a404283ae980f054c7414c058c96093a5ffc1a71d092ff65fe8c0717f604946024bfd97fa2ffc0938c0e97fb04a40918bfc9f630a847d84fbf8a4e38ba2c9c2750b253ef629385b29f7709dc3824fb98cd60b0a771c2d91dc53ede7968fb59eb2093a7d9c5c50b1918060e6860101c13c5e1538f169f6310e408a81429f5f10e42d94fad88f2134a7d5c5e50d060d0418e800700b13ea60fb81f11f4f090c7d2c29f05293e8e21c81489f430b6419b831c9f3f0c7c04681c69cd30f3c73486929f3b0b841c14f9b884e047a708c2a11c213e6620a810e9f2f0bbc2b84f95845607327c9c047062d3e4615381451dca3e3e058811e9f1b0bbc1c24f8b82de3dca7c4c6e70d92141a7c3c6c90d553c6614e8f189f0b20643ed80cb10b93e0e37686bd09153e06353812e9eff148c1cb4e2d8b9e38b27bec33106e53dee01c80629ef313fc2c64f778abe094a7bac46b09153dce21e84629e870adc7a14f6388f23d8a7b8c6e70d1a0e727b7c52f08de141a7b6c2a70a5202141124e4188760f5403e8e410b5e))) (q (q (ReplayFast.packedGroup 6 0x16fa14cc2430b2e15ec4d787010d5a3fb41ef82a115e20dec6fe8103053207843d185510abe0a842bd85d50dde162472684d70186262c5854af187fe2bfa4d5caf1200a26ac2cb857b054241ec83c810303c21c043568e991c722c82578d0051356165c2bd87010d5a0a8483d81031d322bc2802c2a120f641e408181e1200942868508416a16f110420b469f8d1a1a7a4d5c9ab0a4614544de49ab95f2145c4d550afa0f604448574a0d9c163caa4c5c5ad216925fe4bf8a0d13153f8e5868fe316ba37f45b550b58286024c0a350b387be37f2858c01900420c42857cf19112e41625adc5970b2a2d6a802d06115ea2c9459890af1c730dec1cc4b0ba00a38e425249d58afe11e42b849af93aa145428b89ae93ab2c2c29189d4a15f2bd428a8b30a157156c1274f059e0a1622830c5970b2a2ca281ac43f0a4a006c041830d210940162b6847d20c13f8e5ae83df166539267f18e490a4a40127f1cfe3060e398e81a86e99cc61ba4857508f803a0fb4847509f84920a4a81ad09f206a42aa84fcb1b166610145634e578142395a7f1c5251fc6427a855cae707fa2d3284fc43f0a4a42148558083211e427a857cb2308022b32856c0eb04dd42ae150856b0ade0fb425481111c713f8e010801b08f63f8a854c4031439429e237852f0a1128b62cb8595145942962218a26941b148c50650a384920a52850c4412125427e15082490046044483042498492092c011509d8462399a726c57b1c99426e15a82cea1330f346fb50979bfa3a6458350958b2e16545b2508587160eb2724c115054242142db8e489c7f0a4c71f8570a127172415a85bea1231bec7258dfca11f15fc124847d0ae14236288851d139d41ce2889072a117422c28a85171369422e4f08523162d26ce28889b282db05b416850598566090c82c5089833e093a843c32909a53f6e2928fdaa10b15fc2928e10a107135c2a05081831206da833c2430542419a83fc06d040141f6081907b84860ae414a507984860ae41494fb98cea3ee283bc52d0a8141d60488370a0e714744f05067852a0a4c088889720cd26ce28d851d136541c62e285baa0df139c2778ae893b7147428c89da980b3814376855f180941b62aa8fb48c2715ec30986191c8a1674835c55b04a141a61f18416a0cf09c43b2827701d524060d681a7120141960d681a7120d418e44b8292a0c307c414c505f835a23fa4b6c19f12d941762018b20a0b715f41218570a0b31d9482bc27104e603aa82ac57b0ce9414e1f189b68bb7176c2c450519bea2c8a827c243053541361f18b22a09737d450848f7835a069c47b4e57887e395a824c5790ce9411e7108f74a07b194c81e504580920c52821c5170e01410608181e1053140fe722903d8aaa093a81dc1e1044d40e60d6901aa06f067c4a842538196094c247477183c23c62255c4ab094a0c343b85007a00e2cb2811cf5904a94016150843720460454217856b0ade38e4254830d200940d61ff840b15a1401603e8145200a051a819cefb16d540c60ae82c2a05f16ec2968506810f01040434f9785da3e5a7eacfd50b3940b61ff8409168d26c628989b092ff145c28a897e9c6b0a741218e34961f2c3c290851f13652c3e4ed8523161d26c628b8515136140ae20188d0a04b058438346c388062bc2129c6c30d8a194c350902504a540a61ff8a1ea04f0fec58350258ac20fc2811c3eb022e10ba2acc6510ca61a842ce855907e1408628f84daa03f0ae42df4ba7974e0fc223fc24308fd4076173838491b70ffc46d501b8b2a11ac28990199c4212327c4c59508d6144c7c4501782c221ea80ac01f0715404e27384e915dd40462ba85771475403e2e285be8a031404255500d82063c0a805c01f0036035a804c57d0b9616ca803c40316391b6634b86d8a00b059c06b500385de0e2a7ffc2b90b85393e7278ec49ffb166474ec57b1d390e661cc85490a9614347c3841c87331bec3d18e4b07313d862968f609ff307dc010838a9fe30ffc2058ad69fdb0ffc5a54fdb860e3d8a7e5c26b1f8f02dc08d4fb78cea17543768e451f9616223e0c7c107e13e6623587589f23391412a46e98806103456146c78dd21b1a7c1c0cb0f993dce00d81bc9edf08dc1144f4b9e06393c74244b7863612da796c3d108b93c4e18384a89e0f101c1fd8ad686130c241d74f018aea15e450d4e6f809e39ba77dc3fb16b11e8e2ca87a2974315dc5d04ef782c204b2774c3fb150939ee20383fb13f939c60c681f69cc7101c20483fb15b130a620383fb1081303e2018856974316542898ba0974f15841284ba58b322e925d0c46b0f452e162bc80cb1e0d1ece28c8b6e8f5710241fd8a268f4f13647db4799887a3e420a8c1511cf51e2e0aa8e628bf305542fc44db89b63e0a3c3c22d1ce11d6628c87588eff15b47fc47738a263fc23b1c3c31fd91d3e1a38fc68e7f055c7cc4735805e3ba2378c0270de106ee02481ba8e5b00bc7ed4703887e303a247c513091d1b3e2888f6e8d23136479640df809e037a345c5c91ffd18562e285bc8733157420e421380ce01a4781412f9b0a074c614412b83fe04ac345868d0d22186430a806700d61104097839908361eac381872d0e7e1b3c2bd850f00ce01941e586e704262e1404b8ba68e07185403380650262032c3cc468b8c2a019c0358441025e) (ReplayFast.packedGroup 6 0x6da882d105100d45ce0d58e84a2e3172c2c64f398aee3ce28b7c529047145b604c8466a2d70ee416e831ca2d30d7474a4eeb8e5a3bac06f5167879617324c5c2ab131545960d387a6a2c70ecc1d45161820a3a628afc23d0505457619d8de49c4338847f34f279e4e16228a2c4cd03a13cb621d8f2c8f0f05543c3509b8b92426a76dc0851db541b621d906ca1f3144c87c50e78a26439a399c5cf0e653dd62898f74a22710e488950118a4e451270bc57b202117f62e58e168753013c2fe40e1809e03821d3c3a90b5a0e9a8adc3ef06013eae1a68ee1805a0162370cfab068238a4370801100063b82603c067180d45663268e86997715dc65d514f8b8e10d48a75157808e3b528aac3e3020a10628a9c0cb1d0d395602383109c8f39547238e86a2a3027c166514f888a118a84dc29d21354536288851b162d3dbe03d8f6ea29700f403146078c0e1782772c2a502e23b928a4c3df07e1451e2208460a28b11f40d984a4a28705240a280b11d25428e0118111214545060888eb7819e3ada5d2c1e3174944fe0f181fc95072a0c1ff840b150906960d28e84a25716940a451138226444a756c0311d593bd600e8ef49e030b84011460da2562632085c57b1e0102ae055810b0c1a1e1a89ec43907d6044c1c28432a27744942b851398052016289bc523040944d611e8194a267067c0ed5131833e3a12897c26d225b02ec2b8512b93d6078c51f499f934a10244cf5125848a4492894c9a913ae101c4df512781d203f2892c2470045442e885883a9cf739ec508840113f53d6e0428f5aa24715ec5d251218816292284bcc29212d447e02380d6a23b10f4804511b816602d42b85119848e09a276dc43f1db5445e13b8268a21f0f248874bdb97b61f0a88ac16f00f61e62889c3eb085d44466a186daa21f146c3e1510d84f642b2885c83307fe20d2884c85907fe2192436c86107fe21b2880d10110c143fe87f88629de73bcc70f50fda1fa0a62883c40b10ad44163ff83ff100126de4db840b07fe26824dbc9b7080a267a7f8cff1159610145904a83950610145484b199632102c1ff8ace96332c642028ac4a2070be4823510190da0ff442550ff909a0ff44374fcf9f9e093a286c1e106f2143287ec5c7087a0f5487dc16f08cd43e62358506896f14bc25b50f783462272857d0af0df5434e2e5909189f21632836c5cb1ebd3c262e58f0895730bec17c8ab8a0a70f7c829504d87be41327c3cf871bf9410e2ca9090a07341b4246503384e60b3a5adc403081226da3cfc4eb12d519962ce86470f3e3c62247c5210a26278214cc48f05322d6c3328b2d07fe2d1a5adc6650532123c2048b5a9c170ffc5a84b5b93762cd42ba82a120861ab45928b2720f6040c74c8b1c8ccb123c8198299166e0a6481989dd16de145c2ca8b670af20a8438086ad164a2d8483d90d316a5123e4d7848f20660a64150827d1c162ab481c907b022a2d6c4ed8664a07f40fc2ea50398aee40cc5b589d7146e25c42759038955b2ab454e4e0b96622ccc4dc8a15163643dc87c448f8532276c70584091c1615dc8198b25212a1eac2ea8e450d6e0fec5ac89c7035a123c1f78254a1ef148428989bc9c1740cc87b8e0aa1f306b423584e70b06381287bc5770806284459089b709ce40e2705c57705422c8c4df8b3b0a42165483d8103022a382c595479f83c207f2332c3ff16961e7c3d0866512b143d61ff8866a08341046fe5063a15e192255dc2fb05f22aea715ce2b0d753d4612190630ec9227628984eb113a3d42879c6c50d7a19cc36d82bd21e342f42a050ef8b8a111c2df50ed8d6e1a4282fc1a720bd43ae0818142a1d309dc70c50e788d61422872c3fb15a5276e28889daa1c7067c4b94e1784ee385a823c595208d43860d187e49f6b3ed47a846e58dca151a86fcdf7218e0af27b2cf650a8d437670a90db8cea0aac36d90770c292d7e2cb859516bd436627484eb11f13ce6373846b1e71382e7058e98a1af03bc07881429d8f006476350d59f0e141a869c1031d3143461bd8396a19f0f2c3e14b0f8aee40e24d8c9b1161d43361748330a03715dc80d50cb87920e5a3dcc7b90d5543260a18ed90289425e84b883ea14b429442250438b2a410a863c5dd0cdd1d1623c8744a18b135c7d950c389f63eca860c52d088241c2332c5750cea1b6c33584f105861f0c2a08e15029e0edc2998664a17f13c416184511bed42f629690bb8556185285cce4b020642ca857ce4b083142961fe8866a12f100442b4299a0660a62847cf6b0945422e1e58542a0fb09dc2c85067912e09741495051803a00841f6504b8616129a819c2b920cd40be0ae8706a00b00848474e4994361eac51b429985322c9608a82a120f525fe06385d085330a644bf8a2f14260ffc50e497f853225fc50d8e49141e28dc78083df147e4294707497f9c920a6478089ab145a2c94204897f140e0dec38086ad20953f8e220902e964b102450c49aba052285214cce49053226ac5924e39833e25aa592cb5d16560fec5a249aba12a422c2bd82a10e021ab44d583df20662c9483d8103212d2c9684a857b21161c0435682a120fa3f8a4d5d0950af6422c38086ad16662cec57d837b20a10a6614c89ab081226ac2018b1893572c941ff8b3c853339244d5840905312c2e23c84a6935f0a84857498b8882)) (q (ReplayFast.packedGroup 6 0x2e0ac804f001617dc0738e7f001e0732005c00900161802896c0b92259189e313805aa40b097c62552038d0638a407252019882072c026805502020984139825f188a3134118814f0be6399c0348c4323ff311c8fec207047147de034822d0bed072e8fb81cb01e2312a8fbd1f723f747e462a51f7876247dc62941cb97062fec080826104b631140e591f903ae315462c83b3076e314462d84c12199072e5fd8b830202096c12f8c4d23f231541d9835718a2017486685df095a072a8fcc0a31891072e73281caa3ef0ecc62882e700c20ca278fc2e51e3d47d604f8c48a3e7098462551f184ba312a76bc00100163b5a8f7cf33188d47ae32c915ea3cf0a9c03d814894e3165453851e38fa61f6420487e08fff2a6445d80cb13ed1f263ff87c901961ff28efc3e31cf929c62cb859914e13aee2bf8eb897f34514266802106612fc60a683f701c92f165fc8bef096a2f125e3c049062d00fe01f80d88743010c2bf83a09787011c06c43a185c20e824e9c57f00323aea3f2c7e50fde032c3e344b38afa12cc4e983fb0806286a4e9c4b30afa477c8f144b38afe15f425991e307fe2d9c0d38970896715fc2be83fb0806274a258c95112ea0ffc4ad44af895e12c42598bf0895f2f1c2578bc2a3c30ffc56951df87fe28da651cf331e62089a384c0430e11324607380e100220c72600cca31802075c64851cd8846047272fc7f50fd205843e34d0f9a1e473472f8c128f9f1f3c8eec7d307fa1f528eac90911ee24aa8e6cd0f03b2075460c51af871a3baa86ac341066a30d2821c5152085411e2ba8e149f13032c7264f55887a3b02755c4411e8539f61bd851521aa105a709c5771f1134ee2948e129987147470a435389ae0d1c1a94cb59eaa32d263dcc7b1a76049c6614e5f83ae07646bb441988820f8c20c4cbf8b3231f60b08fb898eb049c63e4b4b98ea32fa0b1c12502c52d1e2d08224895714942554aff8a4a128a4b6c5950a2a19d2276c4ed235d05b6153816c84830a442b840c58482031412841659cfa05924a2c57f17a2397c5ea4285850a15f44a2896d142125168e6894507de15fc2be8aff16a625840d3857f0afa47845a94aff850a10245a549458afe15f44a28b22943f02a4071418382fa060c12741c982fa074c0e449d3966e069c4aa4945963a479c8ef4285850a05cc8ee4285a3d60a144a2859f0b52119c2be8a2708160f5c4fe496d8f56287a4a2d1eb050a25142048a1e928b15f41428a269203244c51881a3130d23760248eab06291b36480896d13a50a168f580cb07de4734142888d0d9a2372142d1eb07de47342bf857d050a10244b08b530d9b069c8f042858b56030c2d4814900da47ac1f791cd0afe167c57f8b470d9a119c1e1828523d60fbc8e68573034e251428f904712bd1b363668958968f16ac2d481490afe3c5c8ea8901168d47562d4857f0b3e15f48f7846695ff16ac2d4814900da15fc2cf857d15fe119c8ea91ef9ebe0e8c2818beca3ab16a42cf8467078615fc8f08285960247542a3828507392bfe2bf857d168e2d3460285210a3e270478b8afea3db157c12751eba39a479c508857f163a15f48ef8b22a3d315fc2be8502a3cf15fc4a58b1d034e28428f2c57f037200ec0de81870b56169c04d8091044926060d18980a3c715fc596894f034e28528eec57d23ba21ba8f0c51909221b1432990ab1c4947768ee881282db08dc0b651dda3ba1fc40d391cd23bf146460251dd8afe21a28dac5212369476e0b884608cef19f433b43a187420c5a8ecc57f0afa28ec06588f0a3af027c1144b4b8afe15f42b98b1b169a2d1c1f785191a822d2a46ec57f11ba28828eac5190a362c028e9c513208d474647780cb16651c262bf8708a39f207c0d6887e91bb032c46e51cd8afe15f48e6896109ce256a8e6c57f0afa13c42758b52a39716a42cf91c987ae05cc23351c790261f540658856850f08f40f182869e0b11bc29784df1e09470e15a829d0b92470a8e2c29108ca38fa8e1d151213547062cc8e14a37f068c7e251bd85da10941c551bba236008a897c26d225e03aa8dcc19303e146de7b082bca36b06b460251b38ae2098c26a51b1982e0d146c74e9780323a5a8d7c1a7180946b629384a48e8b17143a28614a3570f242a344e18a5a1a2a25bc4e1096d343e6168d9b03a636220abc1530296055c687423f847e09428d4c5ad0b5e05128d3c1851de1469621a843d0235468e2d685b10449468610582389c570f7c23582fb1fce0dec715519f87c63d228cec5790af62042636c129024631b20e5c2310395465e22e80a108c13506273904698e731cc0938123190931ce63981291a8132fe65f8c50996f32dc6224cc5997a04946644cbf9996049465f4cb7996e04946625195a32e46544ba84d912ed466e4ba8919035a241a8ccc19f034628ea793cf270a8d465e27884e709be25ca840c03b2101465627584e316d9464e28e87c281a7446c069519183123bc28c7c2a5028946362148f9ca3170fdc3ea4e7d9cfa015a67ec14f19f9462616e83b9063d461e0138058a30b147428c89a6a30701cc4034c6f80d2019c6375181813a119a8bfc03b037a06dc29384a2a2fb172c233517b816e03aa8bcc03901ad45de1738330a07320d40b087d4885f10d4222842e980b30142a89038980b30142c45175839e) (ReplayFast.packedGroup 6 0x18ee2ab8e048c5f11e427b904a8c5b160c59e83bb8776160c2ba85c70b7a0aac15c82b714ca2a6c5a185112381189e153814289bb146427643bb8b060eec26e8b3c8be30ebc1d582e10715137629685f10b062b3c2e38583168614442ba862708762bf44b684dc8c4f0f5c2338173221118960b9845e8c1f0f0c22f45f18be210ec296860f0a22153c2ba853f0792102c579460f88162ca22f8c5830be22d0a305c89704e117de7eb82928be31444296854f0aea3cfc2e3858308ce05cc43244b58b0616045a043bb89e2160c4ab437f93ae0f2c4da42cd8b4216bc16642e787a2386a0e5c1cb03f721f443183fb10dd07b61218f248397072c87a885a8397102460741c58ade09aa0ddc57b1749043e2e782a50f1104360fd8643049d02f628890a6815b149c254408f8b2e15e4506408b8a523d6a007ccfb024a318a003c2a505a100161da8391082a0434307860b0d0e17c41bf800700ed000e2d1912a800331240008c45240e028c62a8001188a00140478c3d241e2fec001808d011208d490f8c5b00ae177c9108e828003312c0478c3d241e2fec8fa800f188600ac0018231189a3124162822b188e00140008239041202b461f828f1e5e3e8c08f400f800608c46268c49058a08ac8ff40058006483c5fd81bb188a08c411581d3189231346238c4318960b148fe400380060014628808b011e30f49078bfb037631148fd83b70762316c62982e70c5e043c74d8c588007000c62291f1001d000e6248003011e30f49078bfb013e31040a6862e8007023c61e920f17f6013408781d31892316462180a3013e3154620814d017a17cc2ef81c500060ea205ec08f187a027c620814d017907169078bfb06ae0162007c00f188a06ee0e291fa82f7061478f400f811e30f46268159241e2fec0268fc11cce075c6218c591892028c62a80bd0be617dc1d485df1cfe000c0078fab00b207346278341095a3b4c62840bd814631540478c3d241e2fec0348009188e39b40dd8e29189e17947d5408f989207b40478c51000203ac0e591f3188a02f425684b50a72316a05ed20f17f608c47338c43013e31040a780a318aa0d040268ee3017a313c62c81bb0776311a047d1fb000203ac0e5920f17f62e0c1ab817b18b6312404f8c410202023c12f825b188a31348668231029e12b426080bd18b117d62018409152105ee624920f17f60d5c00080eb1706027c080825b2402433417485df02f6008c01280588bcf061479143bba3ee39fc7ca41c5a41e07145fd42eb83a605f4015805b036218942f340e1839200ac313400d8766053419e83f701c2003464840e1867a0382124c365098a0cba070c14d07ee0382111c3b3066a088a0e2cc4b011f098412e8259187a47bc626405184c20402000c01f000231440e28c3f00a20ef41dc8c5718a610a41c54051849200046288051187a31240518c5523ea3104370808e849300046288051242907166248051187a054c033800118a2092405380a322c63152002c3b323f5000600f8329000a3114624801d05d60002002d20f17f60eec71485e50c06175c1998249000a075c62c836306be486462a400580b600140e243bb8776022c0008c488777014461e80a71cd902f60eb8ed70df100060288c3d0492029c00f8b830146026c04f8c5517f631040a68e6d075238a403380010bca30fc02c80bd017e0ccc1ac8e2718b10bae911914518b5014602881eda40a3132087c1d71892023e04d8bfa80a302dc61f80b900a218b4155801d1cc21e1c6234051821e02dc61f815523e631140288067017602e41248b83011e47ec1d983b118a2314c1759176821f316c05b8c3f02aa0aac8f98c4500a2019c05c8249014e007c00e8e61188e060413f83bb03da141462985f5011e182c0878413071517d600f83b7077e0e1462a8c5107a60ca21ddc0670492029c31d8e770c1617d408783bf0776104c6288e3318a539860fb8fa503e10a26265857084930a24124920d18b5113e12380b704ce181a124c289003a09240fb8c47045a481a124c289003e005c00e8b830492113c0e8873f899215c2227c01d017e113a303cfa5112e0a6a227c2b91f52413a144c0a7003e005c6228233046208ac62d8c4d1892311c8fc8c55013e026c6208bfb244a09f4124828f051230fc7f58c430b7214e401581d318ae113c7c683eb0716314c73086070e7d3e36256808d170615c41758f4118a231641a08eb31cd2314c1c68f8ca44b31141158c471c6300740fb417b8a5a05ec0108019095a12040e784d1188a026c11981cd17f639942ef922518aa3eac7308c4f1886127c718522586c60ca2911c3b701463152910c1590bc6013c8fb8c470bbe19f400480110be608c46228c4901362fec79984ad099a1b5c62851ef82b2013c90f92210bbe178c33e81a91cda0024008921d18b62fe462883b30dae47dc25691eea4432e0c7d58c4f05ca0164199834106b2314462c84c50659487e0ac804f0002001c001802b1cda310c30285ff1e62199c25686d718a2133462d921d876e08d42fb521b913646ca070c0e1063948667d58c4e9d9b0cd476652178d0638a45f8521587ee30f20c9c19303ed484e30b86710585484630286670645483e04d8c48a41b08d4903520b87f20c8a904c4cd0661481e8f88c4c8c03061479040e784ca15c417280bb07d9)))) (q (q (ReplayFast.packedGroup 6 0x2b3a055cd2b18e202aa0a9c03b1e6206146778369007601847988361030a233c68c8cb301ba3aec0bd80a70122026426785711ece02fc0a9826b0b72055c652844e82af03740a6815702b6351a227c09d0b72117c1b48591012204fc25683610666478c8a88b4a82a70ccc1b480610132026c048803b030a233c7988ebb06c205ec2278d19099e3d9c2b880bf1966037405384ad04ba054c65291511b85346601d8f311d7606140bd8cffa23633be23c81bc99630534736444f807606144678f311d7605ec227911b08f2469a227c03b030a3aec1b08f31119e0aac658817b014e024404d80990666113c67780bf1f5133be25689d50c7207e4677815922a133be6508d611dda3382227c03b00c23cc46598cb11d76061446782e502f60564048809906c20edc1d98ca51ece113c6b88ca7235e33ca652c3b1076633bc6528d6d025239ac74f4cb180c200ec1558369030a233c04d809101ba09ac88184a11d0208942d282a31eb5233e12391068c3f171c2de40ab82a60ecc8a8861f0d02462467f8cb11a5a02ac68c461f8c3e3a7c68248c7918e233c1ff88c8a2a345447364d519ac23544650845102c5462e1ff840912b144ae0c28fc9037935be02780531a3d32ce8dd8361013a026404d8091027e32cc6748d211ade31e43ea83f71b9d35be6a28d6f1912049c8c54ce980763aec0c2826502f602ec8954cb38132024409f809d19823334000812523b632cc1308ce8a3b7462c67851bb80763aec0c281bd0936458a7b3c2e1007606147808ebb224a3d9c1839102a32f0efc908516386063dac05f913aa2a30fdc90851458076061478082471d7606f424d83070ae20fac7ce513f816a44ae4ea81bca20f3dac0de510380763ae287fc0110601429628d83cb218a151a847c0b51fe539f6237852f1cf93c162e391969a7f3fcc5e184a89a1316047824cfd808206f20aac1730149054e0aa8153029a056469f415599fa052c0aa8d0899fb33f467b50238af6032c7ea45f78bee0a6a7b3c1d11f3a0fac39f4eef89ee3f22227d1251ce20e24227811707d60302766cecd1dde01e24d2c40b0812269277bc039237538260d68f5292ff27540e8477d8efa3bda45dc0850a52421229bc5371622148c4ee45378a42147c4da448f891e277428b8b6e834b0a9c47188d7034a0ff4462447387aa408a0d2c2a7034a233c14f88b50b3222c447184730b0a23cc7ed88f10a3243fa239c2a711c6235c1ee88b1053e22d411e85990af611cc4788519214a3822239c2a711c6235c1ee88b1053e22d411e85990af611cc8478e0888e70a9c0d288cf1fb623cc23788f4834b0a9c47188d707ba22c414f88b5047a16642bd872f0e620a8c45d8f6711e6161428d859d0dce382432985dd08e211cc44a84e3034a15043c385471c9a14dc1db82af12fd3d9e15388d711c60a7c45a85991162146c1fe88c51ece23c487fd0a311293d9e14f82a7116a166445885af1ece3f5a5d2c1a709d62e9287ac51b0df543ae2228ff4a1ab110470750a785d21352852c2a708d623d2851c4eb1821423e28888f4a0c7165c2cc89e6a09715dc8e9502380fe17c62d885af0be13fae1e585469f6f15d47db4fe78b0213942c44fd789ee3f0a7e7c47901593f2e288881c9f8314646084fbd820a418c7434fb59c762f0a7d1c8590196205202dc33300b53e36065861302593e1e43187e10196207a7bbc4e718093a0e11e81a71d053a760658e9c9edf144457c4f5f8ada091c8474f5b8b1a09ea79fc51910a53ce62b4856f03253cbe2b684d104c616f2796c3910da1058e0a581629e5314742a04f1f877a482a788c14d01c90cfe19f90d49daf145c89f4ed3854a3dba6efc3591bbd31562e78c548c4b0f5c3124ecd87663b321ddc44907753a6e2e58f2c98df019463743998b2e0e62745c2a121453a0e2898fb4998f147466345598af21562055c155015539fe42090fe9cef10ec7af4c2998524292729c5750af628ba214c429088d38460228e529bbf00ac0ec805a946b28d41a2833d066e30ca51aca3506a20d2461b4a359bbe0d5c6184a25887614941e88307074914de29b854094330a642948e10903b2864512881d07f628d2735c61f0bfe037a733c48509f908ce11981cc9c670ddc73583749c4f073c0cb4e2589ae45c2626c09722f928fe2fe80ea903b313451f85fd103935562e7843d054a3c42698c43b1d81324683d824305723f2a62dc105215d3166794858898af030c8754c55887a476a629c5290e79314628e85d4989f15fc7de4c4d94320ffc512412d819604b21c0c4370a4a0e0418283ac989701cc7008204989315dc2bc8ac8908321042029106908320fc1ff8840988f425c852885a83d701a40f54c45834e408c3ac4c4386f63e1c2834c418aea3a2a61fc2ab0b851b960b086e4987b069c28c85790dce175471286b11c8a0fbc7bb87589823069c5fdc57b0dce1674358865317f5303e29081ad0d7a192c5fdd1ed091923f60d388fc8dc30ecc3704ba5847a3f3a5c1c51322052d062e49151059d2bf66328d3095e7011c805831485d30ba41944acf87661e2a548c7dd10be032c40d43af875e10dc1c583a6891717542ab848a94cb354c60881d31aa9283601d806292af469476042ef85de0e223c4c5131e711e1e2bd8e148df328a4488898501b628aa343c2fb1fcd) (q (ReplayFast.packedGroup 6 0x1ac434686ef0d0e039c1bd90f90a7a0e5a343c2fb1eea1a1c57785511e9e24fa3d0cfef15d22bac56e83df0ab243d48218e0f0caa1a5c082844111860a043d0490180da04fa140c5c705023e2c0f1816f012e1e644d345e78bce294a410cac1156a0ffc55b47c18b0231023d0c40915c51d8e56983ff15d518e61ff89fc8ab3165456587630c72156480784451e0e2b923cbc43718a51e2e36d8f288ec716547f88aee8d9b1114782467f93fa0ffc4fd4677888a3c7231cc5970b2a2b7a30ec2c3218e3ca22acc2b90ab118062228f4282d30adc0b445f3888a171c23045e794920ffc52345598b3220842cc85591f76294a2acc599148e16641ff8a48850316fc2dd82ab0a5a0a042af8508899f165c70644cb851e047225fd12d01d512de23784b688d3173c0ba82ce889f139c8da43f999a630240e98cce825f04bc6cb43f383a6344a1dec4df0b0214442978c5887670a9c04283a98a5208a219fc2a70a4e4472192c519034e11a4879848c8647147c2348e2085af3f3461240b79dba02dc82c4249849230ec8ae8de884cb2ba40ca89a684931d8c19f8c38848f3ccc3b2422fa17a0af2106c55904a2156c2b087c082b702fc85a415388fa0614252414b96b627041ff89b8824f3dd45d190f881ff1b3448040e581ca32d2076c0ed024e049466640ed8002048c64440e7a0de404c5b740e598f604a40918c6a815710d41f640898c8e3b5a029c05309ce24ea029cfdd127613ac4a0400d862a0c442928fc2800b06140028f31001a092474a8152801b001401d809d001a3cc426484c3030a026475d80530076061475d8005141a3cc400684c9013a130c04c8153005e06f425081b70122022417285711dee1e5c07f82771de6398a044c2590486091c2c880ff1fe64454731405387d609642c8914f1cc500be13283eb01cd00360c2803b000a3cc42568a0d013a026c04c80911d7644ac25f802f0c0233ec0558053001a34740728c60801b0ecc19e800d07ee056c19186810d26022475d8185089203b464580e51ad502261e78d5f072a3202029c4ad029634346b48c891aea0fdc16c833700ca0efc0ad8053180e35cc6748d4501da46cc2fe80891135052e256822f041a03b42fe808902960fdc5f886050cce0b5c1df8c871cdd0b5e6f3833718cd052e2568d3918d234cc0328337159e053c0a58d2f24363402106c45f041a0fcc1de8ad10f420cdc7378d32845f112422680ed041b34dc6f78ca907ee0efc0328e6e81db111c1f58e6304b21c12055c09d0156026c6e740ab8122026c650803b000a3cc4506912b19f6026c3008099041a342c05584511a3e372407683951d963382055c20d0076061404d8f31225606f427a80ab029e347c1338dc2815700ec0028f31030a44ac25f809d01323aec685826704ca02aa106c09b0132358401d800501222834798912b0c0200bc106822f19e603dc6ee422f812200ec017809b1e6244ac300820d029a013c03283b70be617ac670803b000a2834798912b0c0203dc74081f900f23762106c14d00ca02a477583a9076e329a072c223006219fc24285ed0c7207e403c4031872a00c419a82d9044619dc17f402f80763cc40c2912b1e8e001404d802f19ee00ec7988185225612fc7408211041a027404c80911d76022426540ab87d633e2044c24307d6398c22f82b90f1500be740803b1e62061489584ad013a00bc055808d01120fdc07286050cce0c8c7d0833d1e42379a055c02f00763cc48958089095a027404d83f707f20cf419b85e71b9900be1928235007600147988a0d030a44ac1178211041a07e404684bf095a027404d809901223aec0178d1b1a42133c12e826323660cf407f8ef719660b5c17184cb01560a3c227402f846a02240028a0d013a026c04c809104ce03b464f8dc51aba3374228802f02521872192c09b1a4a09846e0422f80763cc425f8185095a027404d8ebb064a08bc6928cfb8076001479884bf030a027404c8ebb04ce09940de83eb09ea33e63c5845f1cc508be04d8235045e345c1338dac864b023404483f701ca1814333832506460b5c16e833d224a0fac1c58ded045e36da67bcdd3045e36ba677c3f707f3465c072415b82b60fe49018f1e99d305340ac8d6698ef01940358c76996715c41768ef6994f378c1ca8ca68bef07b42fb811e995b2d9c652cb5307f62cda638c3bf0645319e6f583211bcd319614f829298c725242758b1098bb0fdc6e14afd8a364702567c2d900a5233e1fb8ecc80a7014c1df8e748f17187c223403587de00d41804695806a0b648ad44cf9a42114468244cb9ce20892227c3cf0d261a543408621063e35421f5c57102af0fac1f4802282a700ec0de847922fd02ae6328afd02ae319a002cf31000a061405584c3099245fa055c153049202aa0a9c03b1e6206140a94157872a34d20a9ceef037902ae7988005030a132c8bf400f8a520b9a002c03b1d76061479888cf02f633fc0a9806100763cc41b48ebb030a233c1b0817b014e024404c8cb319d202ac75c826b09363f248b18f670b72341c67d8d2718c634a4007814b000902ae1b4803b00c23cc46748cb302a63aec0c288cf06c2026c0bd80a7095a024404c833304ba4514895873f017e3ea4055815718ba32b46858cf71a06014c1d981270f15055e6308d6f1a3e33e46578d170252) (ReplayFast.packedGroup 6 0x2944823910a80a325442bf8479007a18bc26b8b0b060644ec8928fc30b5e16b42d091ad0b0e16fc02883ed0176071407d827b156a111a07dc5ad14a2301a028c3eb084e41ec56e403d92a2135c5858fc30a4a15fc0288841180e05cc589826301f600f476a4b1388f23eb416f908681f70974133826322ae03ea028c95109ae3f0c2d685a1180e01442fbc09d22d901464a884d71f8616bc23c91ad0a4a2c2c85885a103e221042df8c07088a38ec2d681730bee119c8b480971f5a05147da8050892f13c424b44df89be2c4a625c43d0b9e38f2624c5271c592c4e288851b162530fe3f78c3987fe30e2446c3ff2046223261ec0b5223d24f62d685a108cd0b3e01082ce892f137c48b42cf803e006c72c852717410b362d785a1059a027c1674153892e054a277c4ef127930e627887f0980f13c455ed18b15792e8e2c38e6292773a8c028c05101f902be05780b112752bc62048af09743135c7b58421094525664ac8ba108062e8a4acc40907fe2d24272895897472cbc272894e97432c7c272894a82a7135c0a980e90841236e52d840314b90d861b080051f5917d62fa8a9d07fe2a52136c8db11a9054e2b6826d02a607425adc0a101f92bae83c88971501293e721911a90d3293c4344ae99ed202441bb4ae590be0ffc4354ae3886a16ca56fd05f12212b762408ad08c1738d478c8fc70c152b460e781f3032d2b26082904295872f0c07d4abd9296100c4a74abb9f260dc255cc22119fa089255bc81107fe204a4a8c4e712a12ad62e786cd87ae1b320b4c27302d12a1e2918c4a88e711cc6984a8184860ae4138917b01d60a6c00e8fa894a3171c8e44a4f87fe217249fc273127d2546278895b09e20ffc4a84a0387ae1532500c243054241ec15c89fba2f609c247cc2b711f127e6797857093db066481d49e3a3c22b224e0c43b08cd269e1538995810a10fc0a240078b9e05c4003493f82e2355249dc60704e124de7e3827092630ad414e8f43238a3c6248dcf810839242e0f190e685970adc13980a3059523e61398b40918714e42de48c1820a37f245ec5a50b7920c6418890a9147047c8c74889812e119a2e6c4430b99211e06188208db314b42de40bd83c614bc05e86d91e5120c60d688f8904340c478b42f3854e0bca343cebf0441049e2b5856f214d039e343812701ce09d48e146878d0e398a3c2c44721251a1e07381270d0e39fa366c17708cd1a1e0ba82732135153621e854c8c73160c62042fd82061df2132c5210d0d049e132863905fa18e409385fd106118e609386391f76156428c87848c731b3431c47cf82061e8614f907a8f07058416146cd824e312436685190ab219d436d8fb309ae43c43c14785901a428c3f547838ab238523b1c7cf01962032366c5fd108d118e8178462824f312409387628d0f06b48114127824e14642ac83ff140a428c4a041278ab2049a2a6c5c721f510be62990fc824f2b64273812713f904262228e8d085d039e13281090b1e039a17ecee9150d039e17e8c490ab2153434385190b3a194c07386cd07f622f48a989fc8d9b28048a988c08d0f153431c40e7821217142be80e71a76153417e91850c721a1c2be8d3b132a156470489ec8d0f15340848c4905fa039c2e2857d1a76461431c85590d0e13ac4858e0921b11a1e2ac90db23810a0e2758fc081cf039c14181090e0a09e46234639a1ca2b8a073c2830c02039a216c42d08610a0e14185190212039c62485590c72111433a86db0d0e04240738639088a3eec61446398506146408480e7189215641cb86750db618e4343cab5214a2b1a31cc2830a3231240738109072e1564838852d0cea19ac80782ab1f66135c29f86390796114415f8a808c732aec8e98ae4850704240738c490ab22af428d86750db60e5c14145e78a5238ba2a6c0e7072f10d436640e781ce163c08440e781ce099656489fb0a321564851893281cf0424862810901ce312417e839704ca46142a68559132a27b40d68bfa8a9b46142ac90dc84cb46142ac8a031e7a08f42968615055609921cbc57d0b8a156469d839715ba27fc45f85191d390e5e2e283971892153428c83df0ab21b9c62d85dd088241dc838454d8a3215f469d85591146428c44443979f76211a044c0891f890bf62ac8a4f0a32278c851891a85030aac661410982122b24566851913f613b4499410980a631242f3876305021464577855923a6042450283ef1c990bce2948085044d0a0662487630ab218e4093c5190dce1ac47db8c4107de1532084c23d1409022604486c4820f14b470940e781ce2afc55e893109d6406c0d389f881cf312409380e7158a2ae456f91d309d624da073c12701ce3124140810706f6156487a8e131c9614b40849070820f43140834281824e1564565893f09d630f440e41279fde039c0938c4915922ba456e83df0ab243d437390431c1e195434b85dd020a1104461828105074294571412794a2293c5238a4b020e13ac48d410785f60dec71590c1024d039e4108fef189215640738ac5148e1e1456587831592041c5664109888241a4561410786f643d46a08ba11c26392c32a82f305fa079c0f2852d0a62041c821841b0ac2110461f8282820f041c08485d081cf31242f387a105f63fbc0738ae11a822b7a073cc490bce1e8417d8fef0ab243d437385d50d2e))) (q (q (ReplayFast.packedGroup 6 0x6547b0899e999713ac4bc4cb592aa13ac59b4a8d8a36146454648d3924a13ac53d48d1996a23441f188d2999326fc4e383fb13ad33162ba8f3c997b147428c89028f1311bc0828788996f409c5864cb587be0f7446c432385f60c8a659cfed166132a65ac8b6b07f62cea653cabd12e225841fd8954994323bc46b83fb11c522ee21f88ba993f147479e48278b2e16644134c8b87aa387a3d9c5110f653226288852f133d321e7cb83ac99030f7c2674c7ba1da175263bc37b073131d65ab8b3907f62da2135c0eb04d531ce4df8afb00e6235a636cc73198a0002428c5990b2a29fa41ec851107909be13782949873154461c48db91b60ffc2048a6698d7147428c899a8e6f01cc39b4c69998620ea633c3fd11ad31862d885a52391316e1b38466989f147428c8804908b37c44224c438a3614645884c3f8a363cfa61cc577203130de198836e986701cc89b44ef89de2ff260ecc1d06b60d3c1aa8c32986b0d445fe4c3196962ff419d8c73000230c40928cbc9863332419d8cca983b30741a883491875307661a83571bc9211656083cb15cd20f641e83cb108913be07281d309dd09be8bd826e90a30f341e488508627012418940d3808e034a603cc07183e0cf460e4c07868a0d5c6d44b839fe22d6459d83fd15dd2c061038e36869700a4013800084930d2c1244af78aee2e0a54bc63103bd111621c8c4e885b10b454b443596020ffc57b442d87fe2a7a084c43517f2111421683850212007c08c4bf9857243aa4dec51d1881227e44f80cb13792e862c486ed0dde1af42454a5b886a3b022f9c4350be5017e04882288097017c025467f8cfe102c2028a10948f291c2028a5a8d871b0c57a49e38a4a3f6c1838a2507a20b9c8bb809106dd1d3e3a78a11080628520e2c1c513c52e4e2888674963b1f4c1ff87d49627027c1d94ae983ee089a572cf83106525ee3818f01011523de47b91d5034625ea56ec7db202e20e2568c57b12d910be21f842e8b37153c2cd4ac38a223422255c02f09552ad62ca881c94af007c89e402f88f600ba4fcc06718ed0a2e1458f38934b166462d499f8b2a3cd2245c57709151e2628a8c428c7716543c4459b8b3618ea005c231001503860e980e093232b9444049598b323d4a2c2c959225112de2c284b68a1b0bcc2868eda92b3267c4d2840d137109b613684092055254641183ff104924ee37a86730de617748db8f28923b0f0c3e148b388ce072a0dbc5990b2a06dc5c988b300e6295a484c171087a3b94058918e82b716b42b8911b02b523061eb8dfb229e0fb20cbc1ef032d22362e78e909083173c0ba8e76820305d4080474f881240a234fc40920b918961ba8377064e0c5a277ccb718da31d469e44e5a05a401a26fc3df1e91129e8bb9074892f0f7c460439b812e2ba21a9c69f07350d2e1a9874f18620d2c61b44738afe1494698426381aa000210dc405129506ee28b81ba838b10142058b1c836f16642ca899081830a9c627403d8b061604511402f860a2bfa00dc0c1092e00bc60384ef07ae0ae401e819912a2006c0db84df072e15345388262836f149c2bf83071a62086c007401b980e006c01e89510afe0e5c25340c1980e006c01782b9056e0aac01e89510afe161c2ba84d708f203042939011094606dc7af8ba106c227541f5911b017629c4239881d038a1444383815d01fa13c461f447389ae25442c3857f007a00bc15b801b180e11e406090110a4e06dc7af83eb1fb60ae488a8a711742446c25183610332098c07d8c3902e6449a131cf5309e2223448e41b789ae11e429384a3202215fc589826305ca0fac76a838b08760f5403f83aa8183135c72c81b7094e44940c28445210e189413d912e803700f426b801b009200ec0608f7d09dd03064a884d7007a0124017857f08f2128c2d085ad180e006c00b84d7072e3c142dc83ed13f100be01e89510afe161c26b802f09de030423985c71fea1114253852720223d7c5d081d104d209c4074827b054638bc11b845705a1129e77a8e59036e0fb40c44473805e2562166d05704d1030627784d70036012401d8f7c805f00f44a8857f0b0e135c23c802f180e171c7fa8445097e0b3406084732022129413d826b1ebe39fa252c23702ee0a8c16844739dea39641f6913a859b301c2e385bd005e00f42c384d7002e012401d82cd221a2fe41b98e7e859b00f44a884d708f2012425185ad180e3fd422280170afe006c1f68571059a096455a90868183149c77a8e59036e44940e7826920ae09ea017c95108f200f42bf84d7005e0304024830306c244ec6038a511fea280c0558457211e449a0e2c4f11211059e2c18a1081f7146c7b740c192a200bc23c84d701f6128a020c041008a0522028c167029100be4a88479007a15fc26b80510942012458981cf000a00bc0db8c071fea11140b984731c763b541218259222a2b0a028c95108f200f426b84a30a4e39648438005180e05cc49d403d92a200f4277805112b2030461f84e515c903061eb82b909ae280c1cb811d038a030425281538b5a2942060c30b0606449426b856b02a6108412f80c101ee0cc41ba41c589ae129c1b6847b0661055e2e488c280a300f446185c712b100f626b89510afe161c23c8fc3161646b428785ad007a18bc181913b224a014415582b705722b440ab8a71180e) (ReplayFast.packedGroup 6 0x32c59d4a079672032c47949fb819625524f2c9bf019622824bec1a7034625f24c0c1a7130126de22089a49367069c80d496d87f6101c49a495f85462d024abc81d034e255a4adcadf20be068c4c24957903a06b448247ed8fda0bec3f7494391921f8c0d387fc84d70074122826a926304148af491d897e390c07548f7888e3d0a416c5990b2a20b2191c577064523867618e95075923260d690e08d872bc4361421b84360ffc205893491830f4c61b489f890a23da3a3d01b103913b621e816b08cd0c2604282a7087e3c5c2768144810710fc04183088d3f1a7c659451fa02a047a0b6c5c9056a05b2276c0b1223d12e655e84ed0e9d121e21a8e1088af402c88f9084886b00847b942f79d0e315c8af415b8196224a084c1090096056c21a41098096056c27282f70036146c31c810885ef056c025859905ee2d7a084c01b0a36056c025857516a2165437d8c410d2e154408442f782b6012c5fc82f686db14d425c43118aea19ac33687470ce9056e0ad801b0b0e0c44463836d09da182c065894286db144c57c83ff16090c4650383ff1411059e1f7860a82b7115c00d851f236a13b40b3862f05e20bec0ad88fb157a090c15c8fa50036171c5fc83d7023616f48308d03003e482418884c306d9115e28f801b0aea0a5431782fb090e20742ca896d18821bec36d869702123fac50a416782ce006c28f8c0509da15d431782fb090e115c62086fb0d2e254c55e81098aa615d422485c7021218b41bd8fe31c1d059e00d851f0c5e0bec4f2859902ce3102317c575174215442a78f3a8c173edc2a7855b1fa5056e242815a8b6b02cc89f459b8b2e42ba1b0c36906c102be12580ae859b0adc16644a5926238d223ec5191749111639f80fa88070adc1f5c5c909490e6e15b90eb056e090c305430b9882160c4ad42f794be0ffc534425385f6094a105c2b304163c62171c44118a90a562cd8c39188109a60658fd083e3155436d864b2111056e17b80e682a70f5c03081548097012c23c8153015a149c7eb801b0afe15d40ad82690b620a9c5d1810914e2100c0f88b191e0a310422085530b06269467d4269a1622ba402182e30d0d07c652383ff224105ce153844482b7012c23c8153015a149c7eb8e3b0afe161c14f907b12ae398a0a9c04b02e613dc0ad858702a6006c11c827b1b7d06de80281f0832f0a8483c4153809626cc0ad801b0aea05cc7eb85a102a6052c2fa893b0b12153c0db41538096054c7eb41739366056c00d85870aea398c7f88a83136e16542e381b681d305cc07e404b8736227c15385270c5e0a542c380e9032e341402581ca832f161c14a81cb0736227c153852701d2065c00e88e0832f0e6c44f82a70a4e056c682862f06160c0c0749125052a006c2bf8f6b084215c469485f511b641442cc8439208e3314155852d04d209c42e1842721ad03a61cd889f0c5e0a542c380e91182072a074c89f07360a9c3178197022241ea025c0ad08fa15b4153804b119210841f580c1019e03a413881f70b6a2d1a470c1f700f6089a464c0ad08fa15b42b582a70a4e012c2108eb702722ba2460c0ad0ad6090c02591410841227e0ad839b052a26cc14c85f50296236c2cc8575157a19d4744866b0db6160c2c090bf16910fae2bf8a5707d518be5d182958736280c1cd843d0b8e030400d85871cfe10f42e3816b052a125c53889b30aea247423342958a7219da07dc24313f60a52040c89f07fe03ea025c08101a2012a0cbc52704860c2c7b584211a0a065a24bc2b91185100e28d8511160a101455f4247853e0ae412390788737006c1cd80fb062216548308b210212100c59844578b321654530439b88ae006c1cd829f057241e40f088c30b8e10241ff8cb315862d221cdc3ff07360c442cc859514d90e6e1ff839b0c5e042446086490ca6392c37a85890b020eec5aa88df092e2c0a460c8c10a2a28248a988c8918320748a988e0913f144428d8b048c5f295428a8a6c88af006c4d983110a9e156c2ca8589103a1bb47e9864b113e42244af83ff12a50c4662085830b02288c46f8d0d163d06de6618f611e79056e22b81b7054a0c4423c8b0b09ee18bc7eb91ad11820a640f98d1b060615fc892815b1ed523067eb85ad16160c0c3178479054a15fc0b888c1227522ce1eb88b29a5303ec1cdc51b15e106de22b801b062211e427b8fd7235a0e6c28780b7036e349e345852d1989115e2c38e631e860adc2e4857f0b0e349c29382a31c5e115c8198e7e9a4f1a2c296801b13663fc42ca8cc49a43446c69f447f84860a741598f19112e09ba188c5390d150b8e858831105c611fc0fb4d1b848a389a05bc24305663c6471a8897016e09c268cd1192159228e0b8843d1212228a5a0c2b71681345e18583031d15086e10d89329a1b032c7db48cd8a22146c4664d0b8a363faa585c4f7161534267288fe69a0f16c411447478a9e1d1a682cf330d0d340e49b8fa49a0307c41628292968f111c03d91e70b76027c5a3424984920dc4073442b814610ac0454cff96a62d845b7919f162133ee46c88e11c1e23221f5c42107d50e9e048809d074d322e1ea8c8b0126270267cc87906f62152105c20b000d323e1ca838f191d22464488c2699ef2c445b0837b16dd33ce28e8c5899d313ac4ee4cdd94f2298c1fd8a6e999b138c5b4419583c6)) (q (ReplayFast.packedGroup 6 0x16da1c7c7031836009c34080590bd219a42f085ed095636942288385072a3ab41c7872d0cc50ed68c68da2870b12ac6d28da70896369c41f8c930e0e12ac6d283b50d02237434983cf071a0e441ca8da31b3e0b841c248dd8d02178c8c34847992620fe04a8d908ec7355c04f8d908e0f306c381c09b1b211a062558da506660d2419e8d9f1d2a3682331ccd50b6f16dc6d145f3893e23722dbc121024a352c0588fe48957028c6c844698aee3c32215c57d0b8a2862210c271222e03aa1d9c57f0cc50e0676b8f570c8102260d184eb01110c160a381e120190a463b1883e822721445378b591646044c513426f88de3222089c5111d3902b61ab8e688117022c78b82a7132a02c405682f31eda06d40d980a312f502b60458f17054e265405880850afe02b4340830507023b6c7cb82911e4902b60458f17054e26540588113206a10840568305004607bc08f411387660a9c04589950afe045421581928117021421f82a70afe022c331826f0716028423490110956044c88981470b6e027c0598e611ed911a6381849f162509be29383051cad022e050808a801f09bc558846914fa211c47985f31672003c5b48161147a1c1c3e78f8c92ef0584758400f8be6003c293857f167215e42348a7d053e34c452d8b1516c6146c2cb86fb16e2392c3e790b2801f211c4798b390be62db44bb8519147a281c309820d05e20be47cd8aed001e01b4099815d0b8e39da4bbcb6d147a2dc4423826f156223cc5b48161167215e42f9846914fa165428990251f1a0aac0818fa68be7277c42388f3167228f450385f316e2145c4bb90228be709bc558884711e6165c2ad8b6304a2192c3358a6102ba05842f98b6894c309bc1618ab0908f2ce44238b6907f62d5a423cb5716720ff45018aec8e0f14445b842f78af6166428d90f50e0e167432a815d05ed11a642388f316e228f411e85990a2211a2423cb71150a28f411e857b04de2ac42cc8a610a2216747268673108d29861378ab116e22c5428a8a3d0b321e1c2cc8b71162a145451e857b0df6392c1558ad515a629847fa4ad596e22c5428a8a3d0b3209bc558857b19061b6c2ce867316d20f2c56c903115a92b6615587af0b792b5628a8a3d047a166472680c30f761a3454285a30006189c03681030e9a448c28281e115a92b5e2d185a1054e01ec8eb91e695ab2a1451e857b12b2320c0cc86db05e6422c58a4a8593be28f428e8a8495a70aac875420d8af2083217bc65305ed020e29483d3010625ea291c523110315ec2ea426f910205a41374a8592ee2562530c44116c6467c5ab4a49833e37ca4bbc19f12ed09be51e8b710a2209bc53e88f30b3208f4234cf89167109be1378273110109be78c8f33053a0acc137846918e927f64a48a0f033e26d226cc81909b2206a4d0c3fb102d22362bb888c926b27944c6489783722ef43c5c78b233509be159829d048609ba3c5c78b233241944c644cd899a0dd23c5c97523322772303c575207e3a222a8ceff0e551426152857f0b92198a0f8c59d207a31020dfce4f1d0d00364fe893515ae14440068ad50a5e15ec2ac84e31e7900362ac800d15a627f41418934817f303c3c5400d801a144456b400d950a14b44fe800d09ae24d427a8ad9005e268405f86db0dba06fc3778f4f0aa22b5c28481e103e22924186c29f20f107c605f86db13fa05ee2bd8c82817f2a142969083001900be28e8cf303e21502006c9fd08f215fc006802f017e090c15c82e913aa134c44b860720f2065c2d28465203d02fe4d08ad71492190c49a402f95ae144423c8527235a128c0cc81b51a5232da006cad70a2227f423c857f005e2bfc530830d210e44ec006817b1a3202fc0cc87a1196d34a62bf82431da9346e6618f1b1c05346623c802f15fe0c348439175001932de4ac8a489943069c6f986411c8a1adc844855f0eb12a16650868b1509328656b85110ab2039c3a28ad91cc6187c15590468c87067c76b8643226122f683c82b9117930568d88357067a305256ecc13068a360a340c1b50366008a33dc26d194117be65b8afa866b063c12c873e85ff0e5419a85ef0cf61a0416c822305fe12b473349f589d62b724cdcd190291227e44f91d513ea067c4cd4d19828a02c48bc4d0d86d2452a1b0c3611ec526ee27a91ac92fb26ec81b8a16906325f44184c7b8a3231ea286c5130aee412c80d86e705e20664364850c9a0b14142a14bab9756024c5c44cfb89e646aa660c5251e2532ce2e78ba498f306644ac4c578a3a380c64f81991e992e962bf8ba498ab15ec7ea4c399d2e3c8a61bc20703710e3e1d8838f1d5d0a361468f2497fb41440c443f391220fdc68883f31819219e81c8866842f085c11c4bf99dbe224419b8c2497b73e5c1c14ba58a4a37fa5d1c33d18552e865fe8af106822d2a5afc2b71a312d568e78806968f15ec89a4b41993e240a582c4f51c312be629c907095e303b46a280ed18f2330256fcc6d066e2d2a255d011004606d42554ac38b8e125a2e6c5970b992afe2be8abe86130c243814abf8b8a34ea253cfdb07a228942928307094e386a55ec46f133d2a0e5ef8bda94db13ec83e47c98a3a1f22331c43f0cc529a60e89051031d2986182830d224922362bc857b142d0b2e5a081750b620b2c4464a5f8472014c2818d8894ab13ac44a4a4791ea) (ReplayFast.packedGroup 6 0x10144184029921e068c4c140138b6e01bc2c4800b0a321bbc70b8239002613f401840138a323c9c62c81b90052004a018cbe50ba900a61ff898111f646d448640138b121bb435e8d7d1b121244702846d0026304c1b280f31b060fdc6884013895a0edc7718fab1b06177c2628e65046635da005c06f0b6e06e411c80330a06002c0098031006a354c75080f101f2333c6888c130052160c2c486f50ce60b0c216402980520ccc50f8e290bca016201ac06f0066140c11c8013037200d40544031837208e46be8d5b113e0b0c335866d0c961bbc2c485550b0600c40618251144100c60dc8d7d19b600c407f8035881225f2018c16b110a25f40658a20802706e4009400b837208e4005801384f635f4008c8051032067c3fb400b8066140c19984fd095a16dc03781b90472002c02780311826013402c85df0bc219f473286790022344413080ef04be35dc6678d7f0462073400980351b020d9c1af8d870dae360a008c33300b2178433c85df035232c45f88f110022360c1ff835f06023602026c02d00523604667836706be03bc6c38d83070a3442018c0310342240c0d5891480630ccc027815d095a00c407e826104be013402c80e10bc2334c33c80df1b320d9c1b18d930d2a365206fc1b908a202a607f80578c122942026c15d0372302460c8c2302fa08c40e686290cf20134199836706c6309434a8c2680630ccc02780ef095a00c402b80a9181a30bc61384c317e20fdc60c86030c0a05f42eb86671fee0732054c4ad00b203842ef81a90152130c6e98bf11a4902a66898bf11b29015e25684c1098a30bc0708d9c80630ccc02780ef095a00c4606814d19de309c0ae81b906c60136615845101fe18241da403181de0ccc256805901c2177c2f181a90062015c0268363098a2f046898d991e2214ec31c4057877e2fc47718d1c809b01642f086790bbe06a46e48d1f1e2232c41ff90fe806306a4256833301c20134077836706be00c46ca8dcf1a3e09740a68f1119623174004921c806319f42568030809f12b40dc8d7d184200ac02c80e10bbe058c33e84c3098a37046dd803181c631c2005c0330a0613f4256823906d20dac1b2800b1b7236f46dd803101223272005c0330a060da40dc823901ee03cc0058d11195e34741f7897c801708e4019850306ca03cc6b780f706d60da427e84ad0372013c06f86050cce015c054800b113d02a66c08d870446360a005c0df0bfe053401984fd00de16dc70b800b12061cec65e8b41198648743e1405797a62f7c1118bd6809f337c6708ce5242e088a019c5b700de385c0dc82391b1236fc5f2889f04f605fc019804f00ae348c05480f70016339a054c1b91b7e015c6918d89034230b468782590372362405480590bbe06a478880e387fe25f2054cbe306660d141748dd080af09840798d0e801705742568e1701ba037c07e860300aa175c0058589137a1bcc4c48633033a176c0ee82310399002e2568583001614744e1400b8b3a38543e18cc50c6a0edc00581dc809f2f9465e830a806708e42db8dbf04f606e46c4889f00de0b0c6b1866d1d4203c407c86ef19ce348c6168589006602a42c180e31c52179402b85b7047236fc13d8d6301e2348c70b806f0372362444f817f095a03e461682c30cda1bbc2c485831d42339c05480e30c06175c0e48d9b04ba371c0ac85ff009e19bc2ee89c3033e18746fb8761243905fe0dc8d8902fe0b0c33686ef0b1216044ec90e3147105fe5f2817f038625cc65e87c0838706e46c481c313b2067c51c41c39b7e30b407b8ce701e6348c06f8e290152013c0dc8d8900662f942c08fe70de61bac31981dd038626f44c4874b049a0054238856307c225f20bfc15d1b7e06e46c48055009a00ac34980fd1a46030c0a686e1038209747998dc71b6601a411686f702fe262451c851d0b023164793853506ae0f3a0bfc17f033e27642c08fe7077a3f4c37981eb0abe1b041b646f792e632f437b85810a6a3162370c0551a1e366c4b98fe10b02176a349c26104be366c84e8dc68c1310ec21e81088b6f006c037c06f0b6e33a448345b7847206e43c5806f176a123c78a8e170b3a380c4ac86090ce6191c32981e111a6330c161820504aa090c155812905260a840efca5511e101be0dc878b14be123c70b85b703be08e45da869300de2fec48c406f88920ccc5da8bfb13ee1d9c3b4806e8d272634851890683bf06e43c5823914be16dc2248333091e385c4ee89750f7e1ef4557806f976a16747018e15193e1f0c33986350c8e08b41db82c303be08140a7861b00de0f3a2dbc23903721e2c52f8333176a123c70b859d0dce182434986730c6a191c32985dd13ba28ec4ba8b670586077c10282551fd605842db4693847206e43c58bb5091e385c2ce86e71c462fec30486730c6a191c2ee8919131a28dc16181df040a37dc0b08ed08d032fec3a346698ab64222331c97116d6275c53c8643146d182649789f705062aba2dbc0291d9d12ae6bb8d7b1afe182468842d1856e0b42225c5c9200100e601c80f701ad0f3e0268e5d00b10ed62e3846687631d3c724438f926625b449c438587ee1b820b1c8470ec61c0c60d8027070a1a042558da508a201642f085e50bd217b4310866902c6352c1c78d9f07620e341c883b487631a042558da50e5a01dc1e78cd50762))))) (q (q (q (ReplayFast.packedGroup 6 0x43341998397089241448de81d105bb163c1d385290b0e45bc0dc802900220b746c2412f91220fcc20786a30cfa45ac09742dd91220fcc1dc82dd063a1a0c35284108bcb24b4449816112dd178e6c38d9903aa375a2ebca6507e6219a2dbc3cb0a3615e47858e150bba2b622dac57d09f6120c2b842d79dbe0b5a2c9c5cb1e1d159e2b3859303d5159e2908567060a00a4861882b072e209c14180de8b2720941fe88228acf208c1fd88248ac746fc014453b8aea0f2c867854f1e4d14d600d85888a432544417450d8b2a2e4a24bc49701bd13d672286ef049e15547a744d9833e25620f5c84b01ce136426b851103d6156427a88490a5e150436d905501bd13667d981ea892f069c01441eb909a006c2ac851103d511ee76f8c2680531fbc01487fb07fe1fc2014c02909221fdc3f6847b20961fe223dce2508f500a624b87fb09221fdc00d84d90fde0fbc01444d989221fdc24b87fb01be006c28c860a892f13643fa85cb0afa037c24887f7092e14343e3449789b21fd41cb87f30876172c2be80df092e314c3f383e10fdd125e26c87f5072e1fcc2cb84970fd2037c24887f706da1f8a26cc57d01be12443fb85c509b214362178abf0fce1f8c008850c89b3125c2248e5f09b214842ca87f88a43125c3f484910fee15dc7dc44d9892214643fb449789b21fec24b82750fc5125e26c87fb0a421f9c2be81f9092e1292290c0df09221fdc0d6850d8a42256226cc4910fee125c3fc85130036037c3f2860a892f037c24887f70ff2144c24b801121fa25643f3449789221fdc3fc846b0b2a143426b801b0b261fea060c43d018112463f884910ff60ffc3f7449188f6172c3f887ef07fa3c3c1c7447b8fea1fbc1fd87f088e300444ac41278ace049a013c0271d9d0d861b08fd6874f34341d342cf859e10d2236c3511dc111a623c89ba88a300742da442d8c024452163c2c71a01106e28d90ca87cf145486843e58a3a08021f0c0cb07be04147de898b23d50f3e294852500150e3e1c783c7843617f43f541f18aea07c210dc21b12810f0628e851b1352022c56043b785420a4a1dac57b18a2067c7c8427584ea257a0f2c1e5070b1d3c51b41e59f76205a05ec5c5092d022648980891466138c05e4089935628dc2e2881d130e022448990f7146226ac0b18a368113244c40e89ab146e261c296852f146617143a285bd14620aac04484eb060a46fc15a86c51fb227ca05ec81d135628dc4c380bd03ca0c120f3c3031ec507962e282b90c2a14b40f2881d0a222ad42a086db209200c20f2c4d721d2037a098c2b9048638fc232907a80e30dec28a81051c8e47ac743814f0c9e192432886c91c96195430b8dfd08363c0c098855d07ca0f9c0f281e700e2141c1e085d086db0db429081ad040a15ec0c5825502523ee21b6c1ad0a421ea21b5c1ad07010da62bf8fbe8483119412043578566088a185c51d15050c1646d8a79060a20a4536830b14e90cee622855705050c2e46d8a7913d20c1483e84f91242004c53b4305806229341fe8a668603069c6078a9685e7032c01842978a5e2782148cb8117de0cec5f6419d96c2069c4b5417f834e1fea06fc19d10322adc40f80df02fe13620cecab7103e06747d9426ba0b60ae41218de1017610820cecab7103e13ec0ce416389ea163206fcab7103e09ac0b180df101610ec1488597072e2052148cab7103e14642bb82638b3a1f0c33983c3058605748be40df81be05fc40d40df8aee037c3fe8397102a23242cb8c7a81bf203c06f8263103d037e8b884d701bd09ae13a817f056e2d7c13581d081bf15dc40e8511156a058c14887cb08d2392c06f852d20e219dc14b881481bf207455a857701bd0a5e2e2857d0882204c1f1919f134a203c40482958876314a148c16308d610f455f8813101e0a442968f05072e11048ef88148523185433b82b92229098e81082fb10210936065820c84970a44548831b238d08ce67c88828447090c68141eb8c7200320eec5b105260a5c12591a4839311ec25441c390aa460c3f04011928600420e0cf8704c506ae048899a834715fc62441a189ea3eca0cec81110260ff4406417f902605fc40683fd102105fe86981639022268440940ff95b2330a07cc5190a22382c59a40f3887e0a9c042830505e5013e21d900880671a7c6544031942a00cc018827710b5013636f87ba806303cc5968031137203e457a808b11aa253c0278a9500661e542e28591160a13ec5978247158e297458d832f063636ec04f80a31aca376c1e3804d02be08f42cc857b1c2a17544ac8e4d055a1afc0ce8123096e07ac89140f981e62cb4019857b006226e42e28591160a135c27d8247158e29742cc910e81e7013c019894f152a038e2758519050643cc2ab875881bf144479e40a9857203ea027c03304ea00c44af89b880672cc42ca8b33003600cc026c511166100ce6208583163500c6598859500662ccc28e801b0062349c54a40338062163c54a4031966200c458d8a5d0a2e165442d8033166600d600d86388067145c2ca81f904ee28542bd87870cea0aac31887651ea207042d290e909ae44cc4a74031929e190c50a40138a32069c851855b0f4d002e009800b0b6e01bc28c82948053146431740138026002c03785b7005246d447e4013806201bc2c1800b0026250a018c06f0016) (q (ReplayFast.packedGroup 6 0x4e62e282e68257019c03581390c22392c32a812b00f6171408b857d00121d7c109876f053e32442fe907b20f2407c5408465066a0d9209cc009026e1c2c2088714826f17f403d412b9df210741f18790822f04dc03d857d00120e5c2e2812b060a0a7c83d90790572090c80f8117084e09041b284210992230a095c137027204ac03d85c50afa0a7c39e816da0f6108c80f4137801204dc1cb87290e4600241fd8724826f04dc0338065072e07940b68030826f04dc77e86110caa084c3ad83fb0eb904de004810f00ce019409b872082db154410941518aee3f7a09cc76d07f61daa09bc7570426197430b872b0eed04d60b092131df901ee3e2807b021e1e0400487310b2a144409a87010c2e3bf41cb87b6826b15ec3b4407b8f5a1e74004873100ce01940c6806700d61844725816c801300240358067026a18f4725807b02da1eb203dc39700f504d600481350b061d4a09ac07b072e00243d681350d561b243e280090242069403d87b10f7e15fc2938f54826b0024033806b02d901ee00487c500121da43db81350f5a165c2bd807b0ea604dc35687010a2614543df808b0f1d04de0338e990f4904d60048135164a1dd209ac10f00121e043b4857b00f61d4c2cc82130972195c32a80c30cd6208487a878e80f7002403380690ed201ec3ba8f4b033e1d0203dc1f90531002608781ff001201ec14c4009801201ec0f9806700d208e46a6400980f607cc09c8137025610a42e2857d024200240328069201e326c64b825f18be147c7d7813502a231fa09cc07b00ce01ac034813903e6353a09cc07b051a04de2e2857d026e04e426d428d80d6019403481f3193101ee035806500d201ec207828f051a32644fc8e31023d0a36177840f00f615f41c48c6f157e403c1468bda87130a3c2078ff885df103c22342ed84ae1852147c42b081e0a3c177838905da416a147c07b00ca103c0358069193227e414790ee881f0a9c2be85c5081d136e09585b283ff136c0ff4581872e0e1a26dc2a709b5154e049888883ff154c0ff8743223a0a843aa85810eb5154e2a984da8b07019403483e48aa717f415085528b0316642bc857580ca01a41f2851d1c01154e03280690e1e1c44109865b02820f92087c58f021d136e095911c8823019c032872b01bd043e08787310f8a1e743b485110b2a019c0328b84858f3be4353872a831b1cac3b4410f8f8a1da408782c70f7e1ec436a865f04260632163c2c70822173c033806b00d205cc18a83990f590b1e08787530f8a1d043b4851700ca01a40cf82c70c7a080a163c0670caa0a1c0c6c2b50ee9043e3b4841100ce01ac1cb87ad021e1dd4109865d0d5a05b677c879c821f10440878007054a23e40cb8243015206340b682c689731964109445180ce01ac77c8df50f211046208858f0f4a0fec3ce44118b1e1eda207c12b1f5d1016242800a87ff256441743b981be3a1c2b340f981f207921d4cc15180e074c5d18890874f1a14114436583260ae42de431d8b3a3934329823d04aa24940cf8992862b1ecc8a6808b20e50bfe75282d480f30bfc03c42dd830a33f2164c3651fd107160e2832884db15f486641c5a1220cc20c8c0d5012202644cd4167861e0c5402183a88297037c0df856681d3037c0d38852817730d463640818d8e396c60e40579ff63a4a01ed1111e5100d60a5805707fe0c7401e8519006900f60a5805707fe0c7401e8b350a2200d202bc191007a052c164801b0102144405d81c51442015c0f840bb817619fc80d80578332015a05dd04b1366182c1f7894a810300f400d8b511642207428c81670c5d00f61d381910772102c006826d05ba04240cc814b010215fc164801b0aea19d437684050b1207c429381b3036a00f40f3802308f244ec1b080bb08a203a2165c273059506460a585970b2a0e5c0c84405821206642ba81f111522824543898287730e9c13682dd021206640a5808100360c740f88a10874f0ffc0a5831d05ba020401a431d872e418216ec14b05ba0ffc202831d13c62b2a18ec2dd0a22165401a42dd8a4a052c21d801b0aea0b7459085950a220e5c2e389e316321c0433a86ad0dda162478285530882105c1bc8c8a85bb052c20589e3001909b60a582c902d610f400d85870aea0e5c2e38467078609b458c8b830b2e14443e1426d9406052e1d3869f063a1394288858707621654731801b0bea0b74188860b03e209b406181990096329c410819f02950b7600d8c4103e200d430585810332032c16e8b1e874f0b2413985870762006c345895f0a5a052c0178ca6863b1a7c28984b885cf111c80f42c98592006c884886d0b2e0b9c43485130b0e39fc0e58c410aaa160c42b8ab71f12280c58e42e790da161c28882c92212165c73f801b156e31040f885810332264416ecfdb00950b262c38249872e072a0c8cb4307fe2ca207cce870609013e02783d10b8e27040c884fd0e0a095c461404f81f2013c83683d10b5e0e5c0498ef281f310ec1e885c7009e16ac86685af232a13f416e824905e203e4675827b0592119a07ccf8715223e1407c84da84930f44173809104910b762d585af054e312c005404f809e0f442e389c109fa064604c8e32809f0f441998397089215f48b8804f219a247418e857120060e9c1b782e50b6a064416e431d809e15f448e8e9b22e2) (ReplayFast.packedGroup 6 0x23dc1dd85350dda192c7428199009604ac8018a2483f715fc4e881cd92d607340edc0f3053212920e1c1c313a225ac5b08ca103c23c640e6ca730c862d920e1c1c30a32256c7bb41c392ca272c00d84e1005d068e0c689ff145e394c48881a31416146c0e1862d1e9e1bbc51685d48387146c278853a834728bc8548a2f1222068c4f8862d1e9e1bd43399031034607942e38a2f1222070c45583d109da18b47a789f109e20c2449d8984838727c40e181e50c5a171c7a786f50ce60b0c0ae8e76838713c40b082c30cda0c4437785191fce28a47ed8a2a834728bc50980df059610241c2418d8346070c0c6858f13e1063648890c3145213ac28c82bb142615e47d984f91456063405e906313ce0c8c5058abf115632fc0f2843b04c5070e0d181c30b8a3ecc38290c32122135c13b802910e60c9443a41c38b1e07067dd883683472b1442185fd001a0fec56d418d8df243cc4f8418383b63a140c1823105620b4c0e6417f854244720b9c51d18f9059640e81a716dd04de5b288f514fe45545ac413593f62462095ccc10095045e4a6810f964e069c2758519021e3014595410f964e163c0718a9281e70adc14e88f907d62baa06bc39716cd01ee0fd800781e6035c1cb8233000e070c7c380d5038202541c38ce2800f00241cb887901e6215406b87e1000e220c03d883b01be1c5c4318f87021e21fc0388521022e391434e8251229208ec17882b31c6a3c647e78f33126d043e43180d701e621543f0888301be05fc12940d781e6215403d883b0b9e10f40b880d7021e05cc52b880701be01ec41d82a5110614542ca8863219201a408181150cbe0a1c2b3410f81ae03cc42a8007110601ec41d80df10f2218c087812b001e2c2c7e781eb100e00a417a83c9033e36040518d8c82570f7c1718e7c821f21e443180f3046601ec41d8171087a0a9442a85cf11061b3417881eb1c76106c86490b90d11035e08780c310fe01ec41d8171087a03cc42a888310c60bec06b806d231e040c1cb887922921a6485940d7821e03cc8058f9310fe215443182fb018601ec41d81710242001c22480df0256295c76c917901ae32146018c8d004a069c0b2412b90aa220c28a887904660d4c8a4410f910621fc03d883b02e210f415280f310aa3b940a1806d0206218c1cb88790466145417d87b9216503ce003807b1076220c06f80f30256201c09a887f21fa043a09ac07b107603cc15285cf076504ae2948ed281e710ec003807b1076173c06f8f870256148414e8cb310fe04d462980d501e504d6441812b0a4201ec41d829d196621fc28980df0fc216545aa902310c504ae7c3812b100e220c28b8ffd01bd04ae7c3843b0a52035403d883b000e037c0d18e2d10fe03ce0bf8b94800f01ec41d812b000e030c0798f87010a3b92079c19901be04dc362865301e6001c7c381370d76392c42a8007018604ac03d883b110610f40b886271f62040c09a40079106001c43f85130332165462a80de826f001c43f8883033221543b988628257001c0dc410f86d6159a003c19900f620ec08780070c9e39140a0812b0a420a7408b8cb310aa201c44185950a46037a095c57f00f620ec09b88831dae201a003c19901be03cc06f818d021e15fc0cc807b10760a74659812b093a128424c824f04760acc78c847f20ce2c040c3800722fe00a475381c3180104ae03d812b10750636087857f00f620ec09bc5270257312c7c3410f8332037c7c8807b1076043c1518527022e159c659800901be15fc03d883b0b9e2b8c43c88830e2e21540388f550fc1045e03d883b054615fc2e7852715c621e43548cb30466218c1ef90a0821f1aa42bf8199110601ec41d8807021e148414e8cb310aa045c6258171025601b48d48103022a04d643c8f4510dd04ae03d883b0c82220c28887710405045e42a88070c8230cc3f0410f900e190444181991dad03ce742856680f701ec079887e80f7220c288824910f2165c06f857b00f6043c2ea8e45022e0ee412488790b2e037c03d810f01161f8444185110af61674293857f053e25dc698887c822f022c7c3410f80f6149c4418511049221e42cb80df0af6215411990f50b3a19d434b86730db61b3c0078029057a33ec155884d1fae3d8c0cc81b307fe315468b8f8680f7220c06f880700f6159c32187fa80f7201c4418511049221e42cb80df057615ec03d859d18d2315470186730c8e194c15581e1058608141278129021d01ee03d80de821f1f84086c23b076d03ce12488790b2e037c14187fa8113030c079407b833e1fea034c5790b39019e50788b100e62632032c24320f2065c14d85a508ca16fa004c035021e0024389810f001201ec2fe877b0eee0fec3bc40098012019c0328069026a1d22035c6170ce21e0a034c06500ce04dc38740658012019c03d806500d20f9432286171dfa043408b806b0111045e033807b033e0222086c7390bfa1c32035c57b00ca01a40354089811217f406f400980ce002403280690e361c8c2bc871d0e32067c035c10d0ab615d2033c12b022e0024087806700d601940c6875f0eae1c740f2875b07be058448d418d831a04ac03d8117021e04e410980cb03fe12e43b742138f2600c43bb84510d4e3bf20ffc06700d60194163418d825601ec08b800900ce01ac39387231df21abc32f82130e3e))) (q (q (ReplayFast.packedGroup 6 0x2fcc5c78393049a1bc2165c57f0afa0f2c4b884eb16cd0b1e2bf857d18c50ade5c08bf717ea3cb45c842b5835a4762147c57f046e06e2146c03500f50a1e2bf857d112d09962bf8c3684371e2c5ca41eb83e222ea0bfc17f0531039e0738fbb03d506de66190bd193d067616d81b6821b13ac74140e7806a2814073819d118a15fc08682a70a4e3d54731410d9352086c0ce88c5050e0a34544857b0ab216744ac8cc31c06194c52982ab03c20434127421b833e086a0cec0e7056a06744d4852704ca1404178824d159904c62e38131203d0676132828d151215642bd817315ce067414742b58ab209940cc828fa0462b32146ca05051a231414789a9159a032c28e85591ffa0c645298141051e26a45028f1903c229241c7428f95de281414688c50af61564288859d0ca60a3c529915315990a3e14682a301ce17241b482b50afe090c71a868b1e8605b446184650e7e0d5a146ce6315de03cc529843d140a039c1b4838f0c8626a2143c3c101cd09962888aee82b7217401a8fbb166d038e01a80e316d6056c01a8efa81c7163c071415b81c600d42c78b3a81c7056c119881d006a2cec071895282b7099401a8ccb02b50996862815b8a32207401a82870cd6056c5b58ab311ea291c0b0881d006a09347fe86131f1a0afc17882fb14fe04cc08182ab162e01b483d87a1209e16bc2d285ab0b620eb480f91bd2371056e40e828d02b6069c8558c1082b720740ad88930bca156c11e82651f1a248c3e78904851b17142be881d0aee193c3298e450d62167424585970aae166417d810f091a069c4ab89230f2e251a143c81d0aee192c33a8cbb0ab6069c0adc15b04a101fe294839707aa01fc779427985423d5213ac6c30bdd09a612184448493146c8b34145828a3e3c0a44167a08a059a0f8c2e5190d02fe15a83ea801f10342038b2a801b094c05f8591017e288c2bd800f160607c45a784d709f600341e4910f179a028c5f440bf84ee21aa007ca2303e22d3c58f800f04922d22007c00f0b96094a007c1f1169e02fc04588df163e032c1348aa10afe09d45a4843b18a629ac8ac815d10d639dc006840b0bfa003a13ac1f1169e0926204840710d6003c536800c83e307c40078a2309ba25720f8c86b04d22a8451185fd04922d2205fca2303e22d3c4e282691542113c00780bf03e209d45a741f190d6271413c85fd03e109e64e2827903e307c4007427996922714134895d14da09dc0068a23047215ec27983cd179a464a13ac4eb12b909a62c78253806a003a0f8c1f11445092658f824901c62572124c409001d07c628e81f1033e2572119c22f006a2a62118c51d09b108be7dd883284271d647ac819480cb15fc23c82430ae20ae471b806483e3006c0f8854f0ab639e20ffc8b50c862252038c57f1a410026004807083f7002430d41dd80122b3a0e1c009243906de00485d0802b002400a41a38012174a0cec3c7033e28120cac283034e42aa0c9c5dd1a1504e60c9905103ed045e2fe802f10ca0ff442c410f890a043c08b8a12821f043c01784e9080e04e457b88770bfa038c4b1413981be00bc20385fd03c9043e2c7810f090a04e40dc895b0a3200bc27485c50afa0ccc54989f104720be46c08195061e10bc0d141398b1e24a2087c10f04ea24a2087c10f0b1e20da087c10f005e284c4f884071e120792087c02f090a043c17c819d0bfa04e40d1c47d1485067613c895e832b09a445c40bf981e02fc335822e8307145c11e819482570354027404b81de03c40a4402f806a0634017804b14e603cc3c2404b831a068c84a8b650a22394c2ce8653036e05a403d402f831a2b8401781a316ca012c5b0812b155625ac3cf889d1f3214bc36286730c6a194c16182bd029e060a095c18d03462b840ce804b96ca2aac729804b001e09bc0f0812b061a29ca095ce531556012c0078b650a2242542ce86530a5e149c2bf817b0db606dc045812b161106de4769153165504ae1538f5521162d72025c52716ca144484a84f71fae3d8c8088b2b0332408c4ac878711da29cc1558d16805f068c0c68e530256070c01789d115c22aac02581b7212a07ec140861e836f14b40db89d10a3a394c84a8675001e274436d8f2909c625aa0dbcaab13a2394c7ed909503f60a040db81dc83f742544e88b5d053205cc47641dd96ca2c242e381dd14a222cc0ae82c315a219aa025c18d001500be09581fb034614740e1818d0096086c278819f005e13d429686410425012e005801b0a3a07fc02581990462153c0f842318096066428e858918b21bb4296863f042707f40f088bc83ff3f6c0ff819f046107fe7ed84b50a3a162411886ed0c9619a40f841fb8256268c4cc81fb1396006c0ff8fdb046507fe4d6851b0a7618b44e485db18b2171c7b041fb8256063420241c3831a068c0e1800b03fe084c0258fdb211a08c40fd8233939e0ef44e641fb833e07ea118c969077a259a109c9d114e6080e28e8e3912b107fe0cc81ff13a229cc1c08b6483ff06640ff851b0a3a26b44c78fdb1d0a23fc68489cc83ff06640fdc01b14e207c20e1c9a303460634570851d0ab2086c0cf86068257068c0c6812b0ab22b844d1851d0386292c11e81fb117e3e2456241fb81ce142463c804a8387039c2bf81da8257070c2bf81db0d1614b40fd801b0256247c017898e8257) (ReplayFast.packedGroup 6 0x24400c4043851e006401380f7172d009600c80270b56169c016805f004900b68f28018804b00640488019051e009407b802d01ce00d42d485ab0afa052416d805117522e1c0948c67050900960168035051e006401385a90afe16ac2be85a7141a02440d582291f0e009410d402d81320062012c019003703dc06a4019804a009c2bf857d00de12b4021801916ee2f245df8e731cca177c02e83331fba140c5f140198086169c01385ab0afe009406e81b91572006411284351ff601bc256801b0afa2f745bb8bc9177e075c5f18503066600b45e8894507422f1c5ec80851d5203643338b970bd244e2016c02d066612b402c85df1cca3e52021c01b004e15fc02181b9030e3a9c0fc8ee700922f745bb8b8b17a20e541a686d0808701bc25680250036009c2bf85650b5615f42d380dd17ba2ddc5d98bbf005605f407084d300f22f8c0fc822900a63f746ef82eb064e177c27384891cca32d44b08bd1038e010c0468317071a0fec05640e1804e2ecc0128bbf16ee15f403784ad0afe140c19980e081bb009c5bb8bb303a62efa028c57f0afa014203cc025004e343c03c857d0afe009c5d9878b09ce03aa03cc035050d01be013857f0afa01ba012c0270afe15f4012806f89fa46545f1402580de12b400d802717c62f745bb84c509862f545f38341004a2e2c5e5825d04c22f3c5cd823502b207742ec80dd17a100960138be317ba00945d9857f0b5615f42d3806d0452014601a878a804b009c2bf857d00a23aec16e81b917a200945c581f900f101be0138b7700362f741ac80e709ae14f42668be680a3012475d401b804e2ddc028806f0036009c5d98bd103b21224075c57f0afa12c2050c3ef1ff901be037835d05a6028400d8051004e15fc2be8bd51766076401582911d65028601380a1073e2f62050c027014203761d08bd8814315fc75e801b004e16ac2be85a7045202845e1810917662e2c5cb8c7300ce0ad449a40a1804e2f642d4857f0b560b847c980a1029101be132805185a60494199801b004e0144075806f06ce037407780f10bbe2ecc0138bbf03a6016a078c0270cfa399407880f484cf00d44eb40f197aa2efc5e882d903a60ada077c01b024a03c4169805101d601bc1b380dd01de177c0d3c33300b103be1b3867d0666009c5ea8bd106420fdc1338b9a81d7049401380ea80a3049401380eb024a03bc1b9801b177a12b407885a9034e0f444e981d100a216e478240ef895a03ba078c01b004e03c45d940f5804e2eca078c02716ee03d40138bd5024a009c078836717c503c607880f5024a009c1b98bd1066612b401382d9179e0b1c0e98bcb177e130c5f38235004e07740ac826117350b1e0158333095a009c02d85df0cfa399418f82b7077e2efc2618be6856f05f47cf412581ea009c5bb80e7004e0d145ea40f580de15fc2be83630a0503c60138be301df15fc2be84fc81bb0b1c5bd803716e901be0138be280370adc00d4051895e2f1200dc05101ea0aac077806f01ba0a3c2be857f232a12b42b4801b04e232d407883ef16f5014607780c300de03742d4857f0b5615f416e8f15003632d40658051024903d6077806f01ba0a3c2bf857d01ea0b2c8ca84ad01e10b2e12f8b7883af009c0eb8b7681eb03bc0618b5b00dd03be06e857f0afa465403780dd09ae0a3c01385a90afe15942cf857d0596134416d80ef01ea2ddc5cd8bad177e075c7f08bcf0b7211845f081df089a0fd42738b4c8597009c2bf91a7172d0a46256919480df03742be806e81bb0a4401380dd01d70d8c5f140dd85220b4c1b9828f004e15fc2b485ab0b3e15f47fd80eb01ba09ec05082ff0599037616580dd16b50b2e2bf81b9004e16ac2d38ef1012e0e9a075c28f004e03ac1658b9a81d703ac16dc027172d03ae2bf8ffb05b603ac2be8b9d07de00d443142db8afa15fc14784fd095a009c5cd80f1804e2f4413080f10afe06e40fc8027175a2efc23685df0bc239942f68f950e6a2f247538b8a85a7009c5bb42cb8afe03bc02b429181ce47a4148857f086a0ca215bc049004e15fc2d585a7037210d4773831707460e9a147cbcb004f0a3c15b80270afe15f404d805317010ade1698027056e47a4073916905950ade01382d31d8616a42d382db056e238216dc28f004e0154073857f061e3072169c02723d2009c07382d3068a2fba169c02706b6039a165c35b06a22fb2163c02d00562eda148c291058e2fac5be42c786720d1c5bd42b78e120e92147c02723d109962bf857d00a5077e2728cac804f009c0ef85a914a2099401a857d0afe069c5b98ca707620a0c6564265806a15f426b857f0b56066413287b320f215fc2be857310a21674340865314763a1453d41a78afe15f41d88ca70966069c2728b52846f00d47c341df8afa0a32013c0350afa009c03d406f803601ea013c0270136028c1ba4027806a009c03741258afe15f40ef4027866615fc2be809b013e028c04a8237051e1e2c1438bbb16ea2ea45c39195064e009c80e82c707222ee2013cb87230e17842f685a7071a0ebc013872d024204945ca8b9f01622f0a037c3330afe15f404d80a3012a472c15b901d071a01bc16581f917021b445c842cb8afa15fc65684eb194d0ade2d4857f0afa169c1d58c430b52169c1d5857d0afe01bc0fc82b71e2a32d416382cb16fe)) (q (ReplayFast.packedGroup 6 0x28fc0f680e707aa30e4020811b07da02e67fd818901fa02e2020c2a70f3201740208211213d07b61eb8154817705541eb81ab0b9611840aa8fb31fea028c00980bb086a3fec8d184ff051602ac07840bb8356172c23081551f661c147fa80a3234610f41cb84cb0b5a004c01d90c3092a127c0738071017609dc8ee41ab82aa116422d8f0482ab0554009817f086a063e2e581c482ff172c0b190c3065d055601d80a9002601247d9849f037a0e5c0c741398b96270418b40a9946a0dbc073403b80260e5c01d818f037a430c2fe8a0c81270a9c8a1401381260254051809f0136172c3828fb30a9a27048be893d0b62089c09c84fb2122328c054833106de3af47c98277234a037c01484ef002502a62d88397003e1bf451f80a880271f6c00987dc827304e41978e95041904e6073917d0b96270451a8e3b1f6a469451f8ba101fa4772049c09303e2172c2fb85fd02720f5c7d98093043e07c43828f0502aa02f40bf41558b9605540ed85b904ba049c0d541db8c2a12ec261812904e105561cb824504ae07b47d441398a9a024c0aa81da81f71f7473e87d08173035405d87df0fb61f4c71587d08127080c2d6843b0b62088421e809104260e5c049821d043603ec7e38a3f003a02e473040fb840616b42d8843b087a088404882130126087410d8f33072e03f407d813884370e5c10d80a8843b17f406a421b84be1c12054cf3301fa02a409c42138b96434c0b1830f012e083686980e71f6628d426084bd098a1854093828b00b1056e0ad916510bd080e0498c4c83fb0ccc23d8edf049630220f8c5ad1a0d07ae1f9812f07f21f5406580de83b70e5c0ed82b90f420a7c05e86151bf2075a0edc21f02ff0e5c09c400d93de003454f817f0aae084c493417f93de003454f8283124d00360f58aa313de15ec0bf8a8b03b62a741e5800d09ae41f441a41db8466249c0bf8a8b13de07ac55185950b020e5c0ed90c3000e22dc073837b067e13cc17a89970472067c6e58dd5093e3612006c1eb0a22165429f852d0a5e1d14006417f93de249c0bf88b7154616540f8417f8a4a2a8c0f5808b02fe265c3218a4083e308cc0edc0cb03b502267428e87033202220f5c0351549076e19d8a9f03b608347fe82f11482408c1da8e4d0332265c2aa8fcf1d1202f455241dd872e001a0edc5111545006600c81f083af00641344131803204c20e6c01904f104e600c8138838f00640ed41c18032293a0d5c01906c9068600c8bda831f00645fe418d803229a20c4c019090d061e00c8f9681a70064069415980323d52095c019189504a600c84be824b006469841178032179a087c01905d1042600c828881eb006439f40f180323d02077c019031d03ae00c919081c3006484040dd803234ea06cc0191d9102b600c911a811b0064866407b80321cf203cc0191c5901be00c821c80c30064172405f8032062202ec0190b65016600c857080a7434c095405183ca22c44f59161144d00f600c82430532021459281ea805f156c2ca881d15661934128400f886e001e007858f000e07040074007800e00bc515803d14520684007402f800e0144488851109c614bc2a086dd0d7e00bc25b8a1c80a3001c40e403d821e003a003c00f021e003c01e80530bfa200c0298051001e0cfc0034053801e0634029803107fa2cf2029c00f031a0ccc84b8fbb001d0146007818d167e0ff40ad40438486009a01ec03d001e07e42bd82bb0472259424885c521d209dc26b8050807b003c01781f90af60aec2798239007a010c13b8051979a06da021c02f09e6067c28e800710e2426436d863f0c9607f489881e1032e159a01ec117001d009e0cf857b1a35003e01a8007062a4254729800f161200bc1e4896b09e61f0a007c02f004e003c5ae40278032171c0138a73000e34ec4e88203145d009e00c842f000d00961e480e6800f00bc01a8007168a0ff45954007800e17f40124007800e144443b400790b2037c012803d10e600d400380431006164c07385cb0fae032c1268ffd05ea009a021c7d7004a00d4003803d10e63e8c28e80df0b96058c7fe8ac30acd00f601a8025021e001a013c567005a213a012c051004e009401a8aab045e0fec54d402580a2009450e8401005d009601e8051004a010c01a88ec808700f4028802500a200bc1e687d7021e239c021833311d209dc46c832f063636ec0518dda804b00bc2068025079a3ecc26b81610f0619bc33885dd0d6a15148608452804b29cc012816122b101464388fbb006a2d72021c5c504ee2c1201ec019005e0ae401a824300862d740f288e50c2a403c296896309e600f402c89c8807b067c179803c808700d402880530086058402e8e530a1a2d9202ec02f079a0ae4807844108a63ac435c40598f42319411180bd09920902021c8ab0af6010a029c6b3005e0f3415c8053111e058422984010882403c5a240538db619ac1e684f30586151c0b0851111d5014601782b9004e2aac5538615079a14b449484f300a21b6c2a24051804e27c42bd850d1551010e28688ea805b006414a40278b1e00d401382a311f201ea013c01913a20734517402581962caa00cc02d004e030c01a828f0afa00947c381cb003215f40488ee504f5009601280610031009e00c85a90b56010c0c885a7004e16ac0288229006a15fc2be821a80a3) (ReplayFast.packedGroup 6 0x364451809505a1013e02780d681a700d406b817101a5035e01a80d914fe207406b89e1008a06b47428e45091e00d440e80d910a2220206bc39701b24452069cab3009f034c00380d9009d034e1cb8032809f00d4069808b162e29fc428804f16d620742bd83151e6e0f2c7fe86750d5a030c36d805301ae3cdc34782a70206051c313806d02ba1d3420a824881a700d453f881d13c208c44bc404f806a20742bd83970b8e0304003907313c2330c7fe8675009e167415580c30cd6392c32382c301a60574081827f20fe04fa06cc0d901b700d418a40d9806a2c9484a8007054241ec08182b9103a013c72580d316d6035e74c8b5881a700d47fa841916b10346220860e817703444bd40b9887e044408a845680d30e5c21e816f07aa01a203ec1c122f101ee15d800a808b011443f406980fa17c40a24045808a32b2029c5a315b21e1a022c069008a23c42e38397000e01ec53d8b110b2e385c87a8e4b203e110467f404582d610f42e38069008a0734295914700a501160228a7a80d332b42e38b5300d205ac73b80e707fa2cda034ccad072e001c2e3806911e201ec53d802d0015029615589b71fe901a6052806911e102960528a7b194a035c00385c900f502960e382a311f221fa03dca3b07c22cda034c1df05762abc0348aaf13ba28ec5b789af14f6190c4ba4069885a173c21e820b00f5011659b844901ae0114557812b0a1e001c2e38f43088205c421e808f0206154c8c74045966e171c70b8121057601a41558ff508822d4c029804510fe05ac73b807987fa039a029c44901ae001c2e380dd0f6633dc02940699476171c557843d024201a40d280dd05ee2c42034caaf0b32330c4ee4053966e385c640404f8af61bea022c9dd0a6e166458880690ce62abc15782ad0556385c3de85bd0a5a0b0c66385b7078a07ea01dc10303c20e6200fc0cb23d5005e294843b00f1004e0228fb300260b7c1af832880271c147d9804504ee02e430a80130dfe28fc094825b002e007c24984bb01b2013c18b40138026163c7d98705017208e4807804504ee343406d803b017610ec22a8f69014900ee05c86151f660e5c01d84c3031900ee382827701b602e47d9809f201e116404980451a1a00ec1cb8587089209c41d4856d01ce13ec0298f9d01a607aa06dc43d02de02ee05c87051f66011413b8d0d0076004c2e5846718b6028c0738add0022058c46140b98e0a09dc01487050026163c7d980b9047201141b384fb0666095c030825d04ee097c686803b072e172c2c38449017627048be81391f3a10f402381ea8177004c3828fb3008a02e42c7823904ee097c12e8d0d00760fcc006836709f60ccc15582f1072e001c2c3844902ba0b04335869b0a9a014c7ce812f03d60f7c7ae40b98e0a09747d9804504ee097c155803b0b1e004c0738d0d09ae08e401483a907e60f0c00690df1001024e3828277005101163828fb3008a024c05d832e8127011404980130b1e08e438285fd00763ecc1cb80070b9613ec848826d0476091412c825b04ae090c79281f50022037c2b38d4902b60f8425540458126004c2c782390bfa011401d85cb015202e41eb80e681771304176810e81731c147d98bf904ba09640ed88c281570b5c07340938bfa00a2031c57b1e79011602285fd05923eca022c099013a00ec2c780130472011405c809301cd01163828fb30026163c031889f22fa22342e589c1087a117c2208045072e007c1c180ab0122135c0038597047226c405c80410176040c0db888d20a6166a05cc5cb138245f42d8843d08be01141cb801f070602ac00980910172035409891cd017502e6048815280c7011400b80628157005c00980ab110a018e86185fd00c502ae00980910b1e3ecc02a803b09ae024c07384fb015501162c78013127a117c220917d087a172c4e080910e0a3ecc02a803b09ae0e5c00391a50072011405d88d10392221404980e7212202e4055889906f2068420b823b0d52391435b824f110e22bc06d88ac817700ec7d9801315be039407384fb01750116382917d0072163c7d991a5087a004c2e589c10122015401d84d7072e0e0c02284fb0156039405dc5fd002102ae11c8885017202ac6c340b984723602055c8851132323c465888b06022292022d17d08be172c4e08705234a110421e8013012200ec073804115be011444280938126363419b8d8e81270cf41a48d8a808b0e5c46880070b96058c2fe80fb2201010607b8f7a80773ecc0098ef51cb206e424f803b02fe02a404c80e1015645f201dc0131f6606e486180e70b1e08e424f85cb02c6396404e832b05ad004e0aa809700261c147d980bb1ff601048388615072e0554315803b04ba110422a8435147e0e2c0c4818f07ae3fec21a84d7000e039c093804501fa0fb4049811b0171049e0de805f024e13fa0c7c36706250626020907100261c147d980bb086a063c1cb81550c56115430a825d0a5241b41d684ff1e46120426a40bb82aa0f54020801302aa41c422a85cb01820e5c293807b023a430c0738163065e3ecc24f862b00761c1426b858f000e165c13b80d51862467446682630f9901060aa803b00263ecc2e5804102c6430c29380c1092a127c05180e7065e1c14038827703f9010605d85b902aa115422081ab1f66004c01d84d7072e001c2e584351ff6)))) (q (q (ReplayFast.packedGroup 6 0x121403d4071876207742e381fb00e205941ea8177138101c607983b103ba15dc2cc8fcb0df61a5c03884410b36133c0818379134a39040714071876215dc131890b005d01a613e83b103de094c2e38ba5044207cc0388069055101c623c852503ba09f4284810101c601c408e8105197107be13e810b005e088413741e782b20ec20dac16501c60a042208268826303640984167824e032c0944125a24a016206dc43f009e014e13c85970216167433986e70bba168c092805304662b6415e405384f2165c029810b0df6392c06d8166832f3ff405080c312023dc2092c43d04f2165c08586fb1c96036c029812502cf137c0174125879600c2029c43d04f2165c085859d0ca61b9c2ee85ad009610fc2d181a5025e063c4ac81990f0e014c155820d0b7a14b40878bff00c6011427181159fae094a06dc43d04f210fc06d818d0886068206dc51b0b4611042df82ab021610f413c859701b6110c70a8aac81b7036c0e441118356043c0d28643025d02ee14780250a8d025e21e8171231e025c39940b9803243f2042c019010a06ac150803d010611cc005408584860064041808504a600f4079800b0af627541ed808f83ba0ae47fa90d5005d021601e84ad1585020e00c89ae80970a840ac803d853200661508019032e078483d8115020600bc0258045036a14b47ff84410a26023a00cc19703de0a8483d81110486012c2948085087e049401e8083003202e40b3408f811e31dc0db40b981ba027c4d380030222028c05d80b8836b012c022863b005d036e3c3800c81170a0c0a2404b8a4e041c04580db05460ad40258243203e065c7ff81e1036a094c7e78fd700c2395456b41b58a5a15ec55e802e809706d40d982a10a4e056402582b91d16079c731404b83660a8c15a81d10542090c80f81970572091c1388a010b46083c02542b58542149c0ac84c6854704543d04273828a0fec07d42378b2a00ba0bac2830089040611b80c304e605d42e78101054616c48c042a38b9e026c16a4135826a05fa11bc58f054608da157c1530272067c05b42a3927e163c146428180a203cc1d8828119860ec41558ff48503165c0ee426383ba165c2e3852d05021702028c0e3002e069440e8051020e05541318ac880a3041c0aa80e31f9601440b28c830cd607743c181e480a301440ee83b080a3100c08381550b323f2c37d8e4b00a1005e08381550b32038c7e586fb1c96005c08b800f02a604147558f2a802f041c0aa8fcb002e038c641866b03ca1e0c0b24017820e05542cc80e31f9610ec2e381dd002e05940e483e3134a11047fa82ab07aa118a073c34501cd0a761a880e685370d5407342978686039a14ac34f01cd0a4620380e6851f13cc073428b88260fb2144c413070d0476209811c823f104c08f40078862001a143c433000d0a16212800684ff107c0034115822a001a13dc3e9000d09e621c800684db13e419440bf817e0e6a083c29f020e04941d84107820e0ec2134c1610491041e0d2802f072e001c1bd8269008a041c0178269034a0e5c0038e171e3a07242208eb484d3149c14f826503ca056406c42658f56054a131c3e303910986045804483fb15ec33a866b0f0607f212dc18f031a231c126c2fd0f41020604080e68307060c07241258a520492125ce15031d091632b864b1d0a27b476242418c4a38ca01ac03523a1011601a804480a300d40284235806a33220ffc03503fd019e01a8066845f00d414b4135806a04d2113c0350639089601a8662822700d40894223806a27f2110c0350c19087601a89e4843700d46664213806a234a108c03519b9083601a8844841700d44284203806a0dfa0fec0350ffd07ee01a904c83eb00d43b341f1806a1cba0f6c0350ea107ae01a87b483bf00d459141db806a29ba0e6c0351699072601a8a26837300d452241b7806a2bea0d5c0351369069601a8a0e834300d4583418f806a2a3a0c6c0351619062601a878c82ff00d444a416f806a23ba0b6c0351141059601a89f682ab00d44f54153806a286a0a2c03512e104e601a89be826f00d44ce412f806a2962095c035132504a601a8a62824f00d445a411b806a2492087c035129103f601a89c681f700d44b040f3806a2632072c035120d038e01a88b081c300d448c40d7806a24ba069c03511c502de01a8954811300d446b406b806a1e6a027c035229900ce2ea86fb1c8a1954044402f806a00cc0178ab301a629fc05b803500d600bc559836901a629fc14e804f0b9205b43c240d3806a034a027c035005e2acc06b804f017e29fa06bc035005e2acc019804f073629fa035c03512f205940358b6b006a00bc55980d701e629fa06bc035072e001c0178ab30b9200cc47a881d04fa3a1408286490d96392c4c5813680d700d402280330892038a017c035103a035c15c8243005e3e94081803311ea03845b58161167601ac096402f806a00cc47a80e116d6058415d881d0af627840b98a47005d038601a8397000e207406b8b5907c600cc47a82b90c3e14b47fa8441212a090c2bd80d913c204c4839836d0b5e166c022810305361dfc0f08c5681b30ae430f85c7072e090c7d282231bf203d446140d7806a29fc069c0d3009e2daa069c0351df62cea027c035072e001c2e3881d006623d41f08b3a806700cc01a8397009e2acc15280d30b8e) (q (ReplayFast.packedGroup 6 0x391401d8e850332000c1e580250dce1b24346806680e700642cc810b009e00242ea8e4500763a140cc80030796009437386c90d1a08cc033c02f000f0f9c1bd82f105f61b3c0f7804480070024001823307f60032001c019009e1664004810b0b3a19cc00180070f060222003c003001200ec00c85990216013c22485d51c8a454c33d400380120f2c01d8019009e1664224810b0df6195437385dd0d1a001c220824902ba019c0ab80a1032e0e74081806d22be000c56c40678032042c00485990892001c220824902ba013c1e5803b0df6195437385dd0d1a055c029810322be448c56c80030a8601b401785050e99014e02780530032166408586e70bba189c0a181390b4a03fa003c04f00a600241e58019007608f42cc810b0b3a19cc37385dd0d1a393406180670206001c1bc874d00da04fc0a3815d0b4a2b6415f406780321664085804f00761bec32a86e70bba457c15587af0b8500ee1328008804b1ba4004c009007600bc01280451c2e006403381dd06f6166487a8e131c9614b4123406780320694086810e804b171c00c804f018200940d281b71ff900962e380c103ba0064017804f00ce094c085805108f2149c2cc86e718f21a342548fd705e200941f3406783ba0dec00c8599009e14bc36786c90f761b9c071854b0f1100ee00c8009009e07944ac81990076135c03380450a4e3f0c10d814480cf079400c8599011500ee0f2804f003225642cc8009005e022c0cc87bb0bba06342cc80450a4e051405d80631fae0982004c01904fa00241128019005e013c033807303561eec7fe868d018607741bd857b03f6441410e904302d6040c09f806d007501ce03381dd0b8e00bc00c81e30af6166402787bb02f6448c5a3859d02821b2433582ab0ca61b64703850b0312063c1be82ad07ca0b0c8b985fa80cf05940ee802f034a0dec00c827d044203cc2e3859902161b8c7b08cc2801300bc00c800903ca099c321814480130064017804f03ba00240f18067034a01cc071810518ed01ce017801903c6077413e804f087a05c403986d50c8e0804036810680e707740178067034a0dec00c81e304fa381c296861f03e60a246da82c51b61019e00c81e30202077413e8e87037e193c15586c90c3e14b47038110801304040ee8019009e03cc0d581ed023a3a1c1bd864f0c9200243648e4b02da141c2ae8417083a11040818096809701ec0b24043854a09e402e403d8462035a01dc4cf01a21b4a00cc0190076012c0d581a5021e010c2cb855b03ba422401e818d0c96231c3358783038e063a021c04b0356019c0e3818f0542043c0d2804f0085019e02581a50af606ac0878223009e231c0e3800b031e092c0a48e0302e60aac12981e1031a090c7fa89d508ca413a025c1c70095019627181ef051d012e0278065010a012c01e82a10b4200bc0ee806700e6042c01e81dd03920f8c04740738b2a15ec291819f0e0239141278e030d5a158411d904080cf165407080d701f615ec70a83e31316383a032c2390572019403980f302ca072407081f501c6019c0cd8237010e07940da81611755021e11b804f03ba187c7fa83e30a5a1104043854923be00ba043ce150e6e331c2cd8e0f078a17e2039c0650572013c2bd8073033e035c07d817f046e05cc39b814503c207747fa904f07c61104081859a80e7013c09b80e5046e05b42bd86e70b3a177433980bb0f060a341338c610261019611c804f00ca2ed45d8807318aa087411c8bb5176201cc37385dd02820ae4121800b1c062a1c10281e102fe01b414980d9017616bc08a407381e62a1c07140658572002c11c8065010e094c08f80f301c6019c5c48072823f15ec08f80e500e605fa08fc04f09c6036409b816d023e077430f85970a5a018a08fc26704061b9206cc4e30af601cc0a485970ab6077412780d902dd00ee00c804f025e0554095811b033e00ec12984e3023e0526271857b02ee327a08fc5970ab60774127830501b3064c327403b82360554105817502aa04ac08d857b0416167432990890abe1b9c0cf8141040a1b2438086ad005e11e401d83910796141c182852d048e077201dc20b02aa04ac08d819f00760bc406c4107a31e242408f40d982aa04ac08d819f0af62a1c373859d044e464c06c8127028219cc06184d70372014c10282c3094601b40ae85af029103660aa857b0dce177427085428077082c01781550af61c043738e030d1e17746828f7e8033013c0178019025e08440aa857b0b2a07741bd90f50dce1a5c2ee86cf04a6171c0aa811b0506011405d85271fae03040cc8127204604a200cc0830032041c0178595009e00ec0ee80d9006a07f433d40d9853e41e40f087a102060064083857b009e16540ee859d0ca61c04350825b1c9a083c2af8ba70f460e4c5c2867a8077041c2bd8019005e165402780d900760dec0db825a8077013c14f87a1007641e2130c52f04a5036600c80d8848f171c2dd81fb216d075e007811682af030c1d8803d04223ff428e851b0a3208d4130827481070a7c2c780831c6a0acc0ab9093089623e423281d682af0acc0ab420f811208cc3be8030841b144401741ef9616094a0dbc1b70196231a0bbc52f005d01ce0398239171a2a1a08ec4e103ba0e34296857b04fa00bc1bd861f03e60a24155823915fa36c40f1813680f7) (ReplayFast.packedGroup 6 0x2a32028c00309ae151429682550c9619ac028404f81ba0352026c025000613e427d84d7009a013c6a1866b0db6151c2a285190a5a24ac028d0bb0579013e48b89150a323d94348404d8056013431185e100b50136012817d0056135c02681b103f208e4185404d82fa146401584d7009a14642a386db0c9615dc83587c2809b00940d781f904722a0a022c185234e126c0568f6a80773394001804d008a07e401d803d09f213ec10382151e6233640008cd7030208ac04f8ffb0136302c1a581a70bbe178431b85ed03d201d413e812102322bc2026c003007600f40228cd103f213e40188ce50096027c04d8095181600041a581d319ae069c07785e104ba02f42f6900f00ea226c578404b8126000a022c02504723392021c02513ea397a01ecfb3000500ee0018031007633d40218cf101ce302c01e82771a19010e74a803d99ca33b414e809b181500ee01d8e95052e33c201dc29519d900b601687d2806b00d46d581d9183e00de04d85e2806b07540e98c3b0136375a019c02d114d00c63828002805b00b4017cfbb000500b60168013006200942bd82330f0619ac2868860805b037c0128003046617f413b803102c20b0c339802d02a2285c5368e7a805b2ebc04f8bcc8027004c00140258b1e000a00cc0ad223d005e04680a8802b037c0088c54801b000c2c782390052002e001858f02f2175a004c3310151001e040849f0151000e0058009000e000c0068155017202fc1d8400d80d201c4022400b8012001c0018117021610fc00b4009802a006400681670012002a00cc007010600640048234803308dc00c81f9055e0054094857b000e08343324019805e165400c8009001a15ec003820d0dce05040128135033e1dc46f9402598aa067c139401983f20054006857b041a059c1134009800e00540068003051a02fc4208009025100562bd820d0b3208f400a859d0ca609440068007020200d200ac00d0af6083400a8441000e000c00c81d7089207ec4d2867a80330034012800d0af608342cc859d0ca608f413e80191f120aba00acf43000d00362bd80070006172428480dd008a00bc235800d021a060a006c0070006142405c85c901ba04ac017804504262c3a005c20d1ffa0842003c0330006042c003815300a200f40aa81c900f2010c1d840078066042c106802f0b2a00342ce86530a1a19ac00180070abe11ac237847508ee01141298525001600b40f88e4d049e03340638199002a3f0c31084d70f860b0c15e814f1d3d00b62af8595041a3e22005c003005e001c23580450a4a11bc129847708ea157c019810b041a1654006859d0ca61434335806b011200dc062824f0192068c0cc8fc309ae018c3e18e150586057c0e14007806608340178595000e022401b800b03fa00c2005c033000e0224085820d005e16542ce865f03ba07ec0058129014a24c2005c10b0066171c044800d000600bc2ca82b9005a1b6405b81390076002a01bc0330112042c106802f0b2a0034286866b000631547fe8129055e1e0c0168030800f00bc2ca820d000e15841ee8e4d0066032c06940078066001c01b802f0196000c0ff816d00fe19ea01bc0cb051a042c019867b0572000c01785950b8e10ec01686d902da294464f829b198d001e1068033000e3ff409380d30cf6010c03c4007821608340178595001a1c0435083f1000e044c15c8037039a05cc1268234806f000c2ca85c7005a010c36c80fd052a327a003c10b041a00bc2ca80330e021a841f882f10b3a194c30c800307f601e401b800703ba171c21d83d11cee11740ae84410266133c0368379079e0eb201bc20d005e1654006807902160fec2ce86530c32010c0f582430572408c062823f006e012c1338fa718ca040c0f0812d133e1e8c0af85310a660672025c3b50289010e001802d13c6002a006c28d0466003400183fb00f22ab421d8a508077327c0b984d7051e129c0184033800602e4090803303720f3c01d82a702b202e4108403b8252042c106812b008605541c68675198619ac161803b029e1b9c0a08c551c060814066822d00ee0ac433085ea80670f3c019803d054e079a01ec04b00d20112019c033041a2562019c20d021600cc01e804f0b4a06642cc810b009a06b46618045055616f42968c9f09ae3f0c461404d821608342cc86750cd6013c2d280330332019407282bd051e0aac36c804c809f083408585990cea19ac019819901b6056402780530b0a01960058fd7060e03941298065045e0132029cffd01860b0c0ae8143020606ec017404f82160834019803d807a04da019c5990065010e2cb81dd042100b62e3802c8077067c08d40199d0a059c12a400980f2076a003c03501f1000e01d804f00323ff40048449009e00642cc804304ea0f2c08586750d66014c2208453000e022437d86550dce177400185c902462b648af40539e86000a003c00907f6001a021c0090892072c0b48002800f000c029810b0012172400c8599009e077c0e481a107961754722802f05221eec364868d047a16647428f890332034c003804301f6149c0ca804480a700640e480fd046203ea012c16d046205fa001c009089209d400180090796006401d823d009e11242cc810b0df6392c72680c300e600940ef8e9922c21734081867b02ba014a012c0190b32042c02780090baa))) (q (q (ReplayFast.packedGroup 5 0x28c0554033807a01b4198402f857a011a013c03104ba00f402a84c30047014446140218092017c0de849b0606049200ec031008a037c3658566802f0af4012400381be07e4001802901aa00dc5cc83b4800700743f2801700063a3c2ca851701be190c2b3824300261b9c33a80270d6219ac2d282c300d63e14021856280072a443f281f9002e1f2427180030b2a3a3a00dc01b00c5007601280de8037008400e828b04fe0a141d54019808200c200bc5790af600ca004c031008a004c6234005801201440188005005e00ec020803f00d62bcc054900b00d90026002802f0076005c0188041001202a200bc03b000a00bc028803f00232bcc24980188013402c19640058096008c01d80170062004402280050062015c06a900b182e00d40298c2b006e03747c980390011004601d8017000a00c407b80570122026c04c801b22f202c48d48011054e08a2008c031013603dc02b80111b0d008e01d8031004603dc8bc8ec7016a02cc12e81d101ea0152011c03b002e0014615803100e6469c60b804501aa0044153803104ba09640228039004501ce0e880451d8d000e86e800280e30714001406d84da000a035c163000501a6848800280cf09ac0014065957e000a031caf9000500960128ae480c300948d0405da186000a02dcf790005015630a800280a7162c00140518b8a000a027c02502f101360128838808f00943e6403989f2000a01bc025047100ae27d8002800b000c27d803700723a8c002852718760b3c0154039804a000c01c8c2b0472404423481d0807300c407b91791d8e02d4059897e806f000c27d8039006a00dc60b4039804a00c402382391dea00e461540478006149c02682a7006213ec19f8047185603dc0c8827906c2131c57c40478136011a026c003006213ec00d8ff306ee126c0564047854e085402381b3009a033c7b58376809b000c0128217223a027c8a18e9304f202d405984c713aa2be2023c03106ee011c1208045013e0c22022c2770005005e00b803c807f1634001402386ee009404a8239039e011c61e8061004627540848ffb015e2aec8b78ae8805701147b1833106e1005e001803b006213e40268277002e015407781d1187a00840044017800613e40158003006209dc02a856f187a005a015c003006209dc6cc803f0dfe00aa01fcd99013e3562015c0250006345427d80eb1af200ac11c814d034e177c2f081a90bda39b405380030062162c02a804f007e04ec09e821900b9013e00181f909f2325403a81210dfa2f0c004404d809a000c018827701bd013602681d3006200ec8888003004a135c27d858b00a209dc2a38c6b009e) (ReplayFast.packedGroup 4 0x2d2a002c0310046095c046804501be00542b3823d0af60aac01e80050332093c324864b0caa19ac01789310016003c00c800d0056001a005c03100460aac02280df002a159c11e80050332093c32486550c9619ac0178931003a040c12b808d002600b400b828704f6002c61480a907a6003200bc0310046095c0c3804501be00542b3823d000a0664127808d007a014400580a9001a230402d8063092a46f402c400d8062011406f857b007a004c00c802b07b1002e01e80510be60d9c024849f1c3a00840de831700de14a400d40058062008c12b808d008a00a412f82ab0026013c0088027001a002c04a8017006a0014012802d00c610a42778032800b14a40024025812a028c1d580058062008c051804501be15ec00a85670556004c0128005077220f402e8018804b00c4022802d01be15ec01280cb15fa1f4201ac5ad0b621a1a00bc031002a01142b380df03c20824030814b048a19ac00b40338faa0fec3ec40198062005402285670b3230fc0c54015804e00f412182b900ce01542b580f10a71004601880450022017402b805100d2402c7638027090601f40e08067223e3b640fb8015043e028c03880a8802b00c402280270022017402880691d8e402c24180670186276c4168014802300c4022900b007a004400c80330152)) (q (ReplayFast.packedGroup 2 0x15ec014800100a2000c032800900ba056c00c8e85092e03a402685b710f5000e0188045007a004c001802b188d000e0188015008a159c06f8c4f08e100060188045005a00c4002803d008a02740488d0d0046095c04680df002a159c12f82ab0026013c00880030066007c07680cb020600046558c6d119e) (ReplayFast.packedGroup 0 0x201440348008800300c4009804501be00542b3823d0b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25096 : (runProg 6 (evenMask 217) (s25096,get4 s25096 0) p25096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h24 h28 h30 h44 h46 h56 h64 h72 h84 h90 h91 h106 h107 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25096 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4775 u12 12) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5356 u90 90),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u44 Z2247 44),(R Z6720 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3427⟩,⟨⟨Z290,(R Z4896 u12 12),Z290,Z290⟩,⟨(R Z1469 u30 30),Z5587,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2548 121),(R Z6935 u24 24),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3645⟩,⟨⟨(R Z598 u108 108),(R Z5066 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1736,(R Z5719 u107 107),Z1736,Z1736⟩,⟨(R (R Z2717 u84 84) u120 120),Z7183,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R (R Z5198 u90 90) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6022,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7514 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4814 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R (R Z5384 u90 90) u107 107),Z1124,Z1124⟩,⟨Z2323,(R (R Z6829 u24 24) u28 28),Z2323,Z2323⟩,Z3472⟩,⟨⟨(R u72 (R u71 Z369 71) 72),Z4935,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u126 Z1536 126),(R Z5620 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2605,(R Z6985 u24 24),Z2605,Z2605⟩,Z3713⟩,⟨⟨Z652,(R Z5108 u84 84),Z652,Z652⟩,⟨Z1789,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1789,Z1789⟩,⟨(R u62 Z2790 62),(R Z7243 u24 24),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4071⟩,⟨⟨Z876,(R Z5249 u107 107),Z876,Z876⟩,⟨Z1957,Z6247,Z1957,Z1957⟩,⟨(R u126 Z3201 126),(R Z7590 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4840 u12 12) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),(R Z5512 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,Z6886,Z2401,Z2401⟩,Z3530⟩,⟨⟨Z436,Z4995,Z436,Z436⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z5661,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨Z2645,Z7063,Z2645,Z2645⟩,Z3780⟩,⟨⟨Z700,(R Z5136 u84 84),Z700,Z700⟩,⟨Z1825,(R Z5791 u107 107),Z1825,Z1825⟩,⟨(R (R u56 (R Z2900 u24 24) 56) u64 64),Z7299,(R (R u56 (R Z2900 u24 24) 56) u64 64),(R (R u56 (R Z2900 u24 24) 56) u64 64)⟩,(R Z4183 u84 84)⟩,⟨⟨Z917,(R Z5278 u107 107),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z6407 u24 24),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7696 u24 24) u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z4864 u12 12) u106 106) u117 117),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1375 91),(R (R Z5547 u106 106) u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2503 u108 108),(R Z6906 u24 24),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3606⟩,⟨⟨(R Z515 u12 12),(R (R Z5025 u107 107) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),Z5685,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2672 56),(R Z7121 u24 24),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3830⟩,⟨⟨Z774,(R (R Z5163 u84 84) u107 107),Z774,Z774⟩,⟨Z1848,Z5826,Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R Z7437 u24 24),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z1023,(R Z5308 u117 117),Z1023,Z1023⟩,⟨(R u57 Z2091 57),(R Z6522 u24 24),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,Z7801,Z3352,Z3352⟩,(R Z4749 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4785 u12 12) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1104,(R (R Z5364 u90 90) u107 107),Z1104,Z1104⟩,⟨(R u44 Z2254 44),(R Z6737 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3445⟩,⟨⟨(R u7 Z314 7),(R Z4909 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1475,Z5596,Z1475,Z1475⟩,⟨Z2576,Z6941,Z2576,Z2576⟩,Z3671⟩,⟨⟨Z618,(R (R Z5075 u84 84) u90 90),Z618,Z618⟩,⟨Z1751,Z5730,Z1751,Z1751⟩,⟨Z2741,Z7193,Z2741,Z2741⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R Z5202 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6057 u24 24),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7520 u24 24),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4535⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4819 u12 12),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5391 u90 90),Z1128,Z1128⟩,⟨Z2336,(R Z6833 u24 24),Z2336,Z2336⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R (R Z4943 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1547 u90 90),(R Z5628 u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2611,Z7028,Z2611,Z2611⟩,Z3737⟩,⟨⟨Z663,(R Z5119 u84 84),Z663,Z663⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R Z5764 u106 106) u117 117),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u126 Z2818 126),(R Z7254 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4095⟩,⟨⟨Z880,Z5256,Z880,Z880⟩,⟨Z1973,Z6294,Z1973,Z1973⟩,⟨(R u126 Z3205 126),Z7613,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4631⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4844 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1279 121),(R Z5523 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2454,(R Z6890 u24 24),Z2454,Z2454⟩,Z3563⟩,⟨⟨Z457,(R Z5003 u107 107),Z457,Z457⟩,⟨Z1644,(R Z5666 u106 106),Z1644,Z1644⟩,⟨Z2652,Z7074,Z2652,Z2652⟩,Z3789⟩,⟨⟨Z704,(R Z5146 u84 84),Z704,Z704⟩,⟨(R u44 Z1829 44),(R Z5797 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u57 Z2935 57),(R Z7309 u24 24),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4227⟩,⟨⟨(R Z941 u27 27),Z5285,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u56 Z2042 56),(R Z6450 u24 24),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7705 u24 24),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,(R Z4734 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4870 u12 12) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5553 u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u57 Z2509 57),Z6912,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3613⟩,⟨⟨(R u91 Z522 91),Z5031,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1700 65),(R Z5694 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2678 56),(R Z7132 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3854⟩,⟨⟨Z796,(R (R Z5168 u84 84) u117 117),Z796,Z796⟩,⟨Z1860,Z5845,Z1860,Z1860⟩,⟨(R u121 Z2953 121),Z7463,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4307 u90 90)⟩,⟨⟨Z1044,(R Z5333 u90 90),Z1044,Z1044⟩,⟨(R u121 Z2126 121),(R Z6551 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z7825,Z3359,Z3359⟩,(R (R Z4755 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4789 u12 12) u90 90) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1109,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1109,Z1109⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6782 u24 24),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3451⟩,⟨⟨(R u72 (R u71 Z361 71) 72),(R Z4915 u84 84),(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1490,(R (R Z5608 u106 106) u107 107),Z1490,Z1490⟩,⟨Z2586,(R Z6960 u24 24),Z2586,Z2586⟩,Z3679⟩,⟨⟨Z631,(R (R Z5080 u84 84) u90 90),Z631,Z631⟩,⟨(R Z1760 u106 106),Z5741,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z7204 u24 24),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R Z3995 u12 12)⟩,⟨⟨(R u65 Z853 65),(R Z5231 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R (R Z3121 u108 108) u123 123),(R (R Z7578 u24 24) u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4826 u12 12),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),(R Z5397 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2345 u125 125),Z6856,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3509⟩,⟨⟨(R u65 Z418 65),(R Z4950 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1579 u27 27) u63 63),Z5645,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2620,Z7047,Z2620,Z2620⟩,Z3756⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5127 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R Z5770 u106 106) u117 117),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2828 56),Z7266,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z4115⟩,⟨⟨Z887,Z5262,Z887,Z887⟩,⟨(R u7 Z1981 7),(R Z6357 u24 24),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),(R Z7637 u24 24),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4655⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4852 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5528 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2472 44),Z6894,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3569⟩,⟨⟨Z477,(R (R Z5012 u106 106) u107 107),Z477,Z477⟩,⟨Z1656,(R Z5673 u107 107),Z1656,Z1656⟩,⟨(R Z2661 u123 123),Z7090,(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3806⟩,⟨⟨(R u7 Z714 7),(R (R Z5151 u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u44 Z1833 44),(R (R Z5803 u107 107) u117 117),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u57 Z2939 57),(R Z7346 u24 24),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4245⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5290,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2067,(R Z6502 u24 24),Z2067,Z2067⟩,⟨Z3319,(R Z7716 u24 24),Z3319,Z3319⟩,(R Z4740 u12 12)⟩⟩,⟨⟨⟨Z265,(R Z4876 u12 12),Z265,Z265⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5562 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 Z2521 57),Z6923,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3618⟩,⟨⟨Z578,Z5045,Z578,Z578⟩,⟨Z1712,(R (R Z5708 u106 106) u107 107),Z1712,Z1712⟩,⟨(R u56 Z2684 56),Z7153,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3861⟩,⟨⟨Z800,(R Z5176 u84 84),Z800,Z800⟩,⟨Z1867,(R Z5864 u117 117),Z1867,Z1867⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7473,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,Z4403⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5344 u90 90),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2161 u46 46),Z6650,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3376,(R (R (R Z4759 u12 12) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4793 u12 12) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1118,Z1118⟩,⟨(R Z2318 u46 46),(R Z6807 u24 24),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3458⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4926,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R Z1498 u125 125),(R Z5615 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2593,Z6976,Z2593,Z2593⟩,Z3707⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5086 u84 84) u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1764 u106 106),(R (R Z5753 u106 106) u107 107),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7232,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4051 u84 84)⟩,⟨⟨Z864,Z5239,Z864,Z864⟩,⟨(R Z1948 u46 46),(R Z6127 u24 24),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7583 u24 24),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4832 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5403 u90 90),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u126 Z2384 126),Z6867,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3519⟩,⟨⟨(R u65 Z427 65),Z4983,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z5655,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2635,Z7056,Z2635,Z2635⟩,Z3764⟩,⟨⟨Z687,(R Z5131 u84 84),Z687,Z687⟩,⟨Z1821,(R Z5781 u106 106),Z1821,Z1821⟩,⟨(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),Z7286,(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120),(R (R (R (R Z2874 u87 87) u103 103) u117 117) u120 120)⟩,(R Z4163 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5270 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6378,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3257 127),(R (R Z7689 u24 24) u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4675⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4860 u12 12) u106 106),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u91 Z1369 91),Z5540,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2489,Z6899,Z2489,Z2489⟩,Z3593⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5021 u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1663 1),(R Z5678 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2667 56),Z7113,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3826⟩,⟨⟨(R u7 Z722 7),(R (R Z5158 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1837,(R (R Z5812 u107 107) u117 117),Z1837,Z1837⟩,⟨(R u57 Z2943 57),Z7418,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4271 u90 90)⟩,⟨⟨Z986,Z5298,Z986,Z986⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6510 u24 24),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3328,(R Z7741 u28 28),Z3328,Z3328⟩,(R Z4744 u12 12)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4881 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1439,Z5570,Z1439,Z1439⟩,⟨(R u121 Z2535 121),Z6927,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨Z589,(R Z5061 u84 84),Z589,Z589⟩,⟨Z1726,(R (R Z5713 u106 106) u117 117),Z1726,Z1726⟩,⟨Z2700,(R Z7177 u24 24),Z2700,Z2700⟩,Z3868⟩,⟨⟨(R Z807 u79 79),(R (R Z5188 u84 84) u117 117),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7496,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4435 u107 107)⟩,⟨⟨Z1076,(R Z5352 u90 90),Z1076,Z1076⟩,⟨Z2207,Z6710,Z2207,Z2207⟩,Z3386,(R (R (R Z4764 u12 12) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4776 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u30 30),(R Z5357 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u44 Z2248 44),Z6723,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3428⟩,⟨⟨Z291,(R (R Z4899 u12 12) u117 117),Z291,Z291⟩,⟨(R Z1470 u30 30),(R Z5588 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2556 u117 117),Z6937,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3647⟩,⟨⟨Z599,(R Z5067 u84 84),Z599,Z599⟩,⟨Z1741,(R Z5720 u107 107),Z1741,Z1741⟩,⟨(R (R Z2718 u84 84) u120 120),Z7190,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3877⟩,⟨⟨(R u1 Z825 1),(R (R Z5199 u90 90) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6030,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z3021 57),(R Z7515 u24 24),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4473 u106 106)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4816 u12 12) u106 106),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1125,(R (R Z5385 u90 90) u107 107),Z1125,Z1125⟩,⟨Z2325,(R Z6830 u24 24),Z2325,Z2325⟩,Z3489⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R Z4940 u90 90),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨(R u126 Z1541 126),(R (R Z5621 u107 107) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2607,(R Z6990 u24 24),Z2607,Z2607⟩,Z3725⟩,⟨⟨Z653,(R (R Z5111 u84 84) u117 117),Z653,Z653⟩,⟨Z1790,(R (R Z5759 u106 106) u107 107),Z1790,Z1790⟩,⟨(R u62 Z2792 62),(R Z7246 u24 24),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4083 u106 106)⟩,⟨⟨Z877,Z5250,Z877,Z877⟩,⟨Z1963,Z6269,Z1963,Z1963⟩,⟨(R u126 Z3202 126),(R Z7591 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4841 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5513,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2402,Z6887,Z2402,Z2402⟩,Z3531⟩,⟨⟨Z440,Z4996,Z440,Z440⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5663 u106 106) u107 107),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7068,Z2646,Z2646⟩,Z3782⟩,⟨⟨Z701,(R (R Z5138 u84 84) u106 106),Z701,Z701⟩,⟨(R u44 Z1826 44),(R (R Z5792 u107 107) u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R u56 (R Z2902 u24 24) 56) u64 64),Z7300,(R (R u56 (R Z2902 u24 24) 56) u64 64),(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,(R Z4191 u90 90)⟩,⟨⟨Z921,(R Z5279 u107 107),Z921,Z921⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7698 u24 24),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,Z4703⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4866 u12 12) u106 106),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u91 Z1378 91),(R Z5549 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2504,(R Z6907 u28 28),Z2504,Z2504⟩,Z3609⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z5027 u107 107),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u65 Z1694 65),Z5687,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2673 56),(R Z7122 u24 24),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3831⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5165 u84 84),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1850,Z5830,Z1850,Z1850⟩,⟨(R u57 Z2948 57),(R Z7442 u24 24),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4295 u90 90)⟩,⟨⟨Z1032,(R Z5328 u90 90),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z6526 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3353,Z7802,Z3353,Z3353⟩,(R (R Z4751 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4786 u12 12) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1106,(R Z5365 u90 90),Z1106,Z1106⟩,⟨(R u44 Z2256 44),Z6743,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3446⟩,⟨⟨(R u7 Z315 7),(R Z4910 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1484,(R Z5599 u107 107),Z1484,Z1484⟩,⟨Z2581,Z6943,Z2581,Z2581⟩,Z3674⟩,⟨⟨Z620,(R (R Z5076 u84 84) u90 90),Z620,Z620⟩,⟨Z1754,(R Z5734 u117 117),Z1754,Z1754⟩,⟨Z2743,Z7195,Z2743,Z2743⟩,(R Z3975 u12 12)⟩,⟨⟨(R u65 Z847 65),(R (R Z5204 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6058 u24 24),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z3115,Z7539,Z3115,Z3115⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4820 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5392 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2339,(R Z6834 u24 24),Z2339,Z2339⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R Z4944 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨Z2612,Z7037,Z2612,Z2612⟩,Z3738⟩,⟨⟨(R Z674 u46 46),(R Z5121 u84 84),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5766 u106 106),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7258,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4103⟩,⟨⟨Z881,(R Z5258 u106 106),Z881,Z881⟩,⟨Z1974,(R Z6305 u24 24),Z1974,Z1974⟩,⟨(R u126 Z3206 126),Z7625,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨Z87,(R (R Z4845 u12 12) u117 117),Z87,Z87⟩,⟨(R u121 Z1280 121),Z5524,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2459 44),(R Z6891 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3564⟩,⟨⟨Z459,Z5006,Z459,Z459⟩,⟨Z1653,(R (R Z5668 u106 106) u117 117),Z1653,Z1653⟩,⟨Z2655,Z7075,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,(R (R Z5798 u107 107) u117 117),Z1830,Z1830⟩,⟨(R u57 Z2936 57),(R Z7322 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4231⟩,⟨⟨(R Z942 u27 27),Z5286,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u56 Z2044 56),(R (R Z6494 u24 24) u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3302 126),(R Z7706 u24 24),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4735 u12 12) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4871 u12 12) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5554 u107 107),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u57 Z2512 57),Z6918,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3615⟩,⟨⟨(R (R (R Z541 u67 67) u79 79) u107 107),(R Z5032 u117 117),(R (R (R Z541 u67 67) u79 79) u107 107),(R (R (R Z541 u67 67) u79 79) u107 107)⟩,⟨(R u65 Z1701 65),Z5696,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2679 56),(R Z7135 u28 28),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3858⟩,⟨⟨Z797,(R Z5170 u84 84),Z797,Z797⟩,⟨Z1863,(R Z5848 u117 117),Z1863,Z1863⟩,⟨(R u121 Z2961 121),Z7465,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4383 u106 106)⟩,⟨⟨Z1046,(R Z5338 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7826,Z3372,Z3372⟩,(R (R Z4756 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4790 u12 12) u90 90) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1112,(R (R Z5374 u90 90) u106 106),Z1112,Z1112⟩,⟨Z2295,(R Z6795 u24 24),Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u72 (R u71 Z362 71) 72),(R (R Z4917 u84 84) u117 117),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R Z1495 u125 125),(R Z5609 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2589,(R Z6961 u28 28),Z2589,Z2589⟩,Z3691⟩,⟨⟨Z632,(R (R Z5081 u84 84) u90 90),Z632,Z632⟩,⟨Z1761,(R Z5743 u117 117),Z1761,Z1761⟩,⟨(R u62 Z2777 62),(R Z7216 u24 24),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3999 u12 12)⟩,⟨⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6095,Z1931,Z1931⟩,⟨(R Z3123 u108 108),(R Z7580 u24 24),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4828 u12 12) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),(R Z5398 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2346 u125 125),Z6858,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3512⟩,⟨⟨(R u65 Z421 65),(R Z4975 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1580 91),(R Z5648 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2623,Z7048,Z2623,Z2623⟩,Z3759⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5128 u84 84) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1818,(R Z5772 u106 106),Z1818,Z1818⟩,⟨(R u56 Z2829 56),Z7267,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4123 u84 84)⟩,⟨⟨Z897,(R Z5264 u117 117),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z6358 u24 24),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7641 u24 24),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4853 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1312 u28 28),Z5530,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6895,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3570⟩,⟨⟨(R Z487 u90 90),(R Z5013 u106 106),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1657,(R Z5674 u107 107),Z1657,Z1657⟩,⟨(R Z2663 u123 123),(R Z7096 u24 24),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3808⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5153 u84 84) u106 106) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1834,(R Z5805 u107 107),Z1834,Z1834⟩,⟨(R u57 Z2940 57),(R Z7400 u24 24),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4247⟩,⟨⟨Z973,Z5292,Z973,Z973⟩,⟨(R u72 Z2069 72),(R Z6503 u24 24),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3321,(R Z7717 u24 24),Z3321,Z3321⟩,(R (R Z4741 u12 12) u106 106)⟩⟩,⟨⟨⟨Z267,(R Z4877 u12 12),Z267,Z267⟩,⟨(R u91 Z1426 91),Z5564,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u57 Z2522 57),Z6924,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3619⟩,⟨⟨Z580,Z5049,Z580,Z580⟩,⟨Z1718,(R Z5709 u106 106),Z1718,Z1718⟩,⟨(R u56 Z2685 56),Z7157,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3862⟩,⟨⟨(R u72 Z802 72),(R Z5178 u84 84),(R u72 Z802 72),(R u72 Z802 72)⟩,⟨(R Z1868 u108 108),Z5899,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2965,Z7480,Z2965,Z2965⟩,(R Z4407 u117 117)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5345 u90 90),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z2194 44),Z6654,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3382,(R (R Z4760 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4794 u12 12) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R (R Z5380 u90 90) u106 106),Z1119,Z1119⟩,⟨(R Z2319 u46 46),(R Z6808 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3469⟩,⟨⟨(R u72 (R u71 Z366 71) 72),(R Z4927 u106 106),(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R Z1499 u125 125),(R Z5617 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2596,Z6979,Z2596,Z2596⟩,Z3708⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5103 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1773,(R (R Z5754 u106 106) u107 107),Z1773,Z1773⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7239 u24 24),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z4055⟩,⟨⟨Z865,Z5241,Z865,Z865⟩,⟨(R Z1949 u46 46),(R Z6190 u24 24),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u62 Z3181 62),(R Z7586 u24 24),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4581 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4836 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R Z5406 u90 90),Z1235,Z1235⟩,⟨(R u126 Z2388 126),Z6876,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨Z2640,Z7059,Z2640,Z2640⟩,Z3775⟩,⟨⟨Z695,(R Z5132 u84 84),Z695,Z695⟩,⟨Z1822,(R (R Z5784 u106 106) u117 117),Z1822,Z1822⟩,⟨(R u56 Z2881 56),Z7293,(R u56 Z2881 56),(R u56 Z2881 56)⟩,(R Z4167 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5271 u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z7690 u24 24) u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4861 u12 12) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u91 Z1370 91),(R (R Z5542 u106 106) u107 107),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,Z3594⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z5022 u107 107),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u1 Z1666 1),Z5680,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,(R (R Z7118 u24 24) u28 28),Z2668,Z2668⟩,Z3827⟩,⟨⟨(R u7 Z723 7),(R (R Z5159 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 Z1838 44),(R Z5819 u117 117),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2944 57),(R (R Z7434 u24 24) u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z5299 u117 117),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2083,(R Z6513 u24 24),Z2083,Z2083⟩,⟨Z3333,(R Z7749 u28 28),Z3333,Z3333⟩,(R Z4745 u12 12)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z4883 u12 12),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5575,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6932,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨Z593,(R (R Z5063 u84 84) u106 106),Z593,Z593⟩,⟨Z1729,(R Z5715 u106 106),Z1729,Z1729⟩,⟨Z2706,(R Z7178 u28 28),Z2706,Z2706⟩,Z3873⟩,⟨⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7501 u24 24),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4443⟩,⟨⟨(R (R Z1097 u24 24) u30 30),(R (R Z5353 u90 90) u106 106),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u44 Z2243 44),Z6713,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3390,(R (R Z4766 u12 12) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4778 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z5361 u90 90),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u44 Z2250 44),Z6732,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3430⟩,⟨⟨Z293,(R Z4904 u84 84),Z293,Z293⟩,⟨(R Z1471 u30 30),(R Z5589 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2560,Z6938,Z2560,Z2560⟩,Z3651⟩,⟨⟨Z609,(R (R Z5069 u84 84) u117 117),Z609,Z609⟩,⟨Z1744,(R (R Z5721 u107 107) u117 117),Z1744,Z1744⟩,⟨Z2735,(R Z7191 u24 24),Z2735,Z2735⟩,Z3878⟩,⟨⟨(R u65 Z840 65),(R Z5200 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6039,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3032 57),(R Z7516 u24 24),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4475 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z4817 u12 12) u107 107),Z35,Z35⟩,⟨Z1126,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1126,Z1126⟩,⟨Z2332,(R Z6831 u24 24),Z2332,Z2332⟩,Z3495⟩,⟨⟨(R u72 Z386 72),(R Z4941 u90 90),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u126 Z1542 126),(R Z5623 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2608,Z7016,Z2608,Z2608⟩,Z3729⟩,⟨⟨Z654,(R Z5113 u84 84),Z654,Z654⟩,⟨Z1791,(R Z5761 u106 106),Z1791,Z1791⟩,⟨(R u126 Z2815 126),(R Z7247 u24 24),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4087 u107 107)⟩,⟨⟨Z878,Z5251,Z878,Z878⟩,⟨Z1971,Z6271,Z1971,Z1971⟩,⟨(R u126 Z3203 126),(R Z7592 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4842 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5519,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u127 Z2430 127),Z6888,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3533⟩,⟨⟨Z446,Z5000,Z446,Z446⟩,⟨Z1637,(R Z5664 u106 106),Z1637,Z1637⟩,⟨Z2649,Z7069,Z2649,Z2649⟩,Z3783⟩,⟨⟨Z702,(R (R Z5139 u84 84) u107 107),Z702,Z702⟩,⟨(R u44 Z1827 44),(R Z5794 u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R u56 (R Z2903 u24 24) 56) u64 64),Z7302,(R (R u56 (R Z2903 u24 24) 56) u64 64),(R (R u56 (R Z2903 u24 24) 56) u64 64)⟩,Z4211⟩,⟨⟨(R Z938 u27 27),(R Z5280 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u56 Z2033 56),Z6442,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7700 u24 24),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4868 u12 12) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u91 Z1381 91),(R Z5551 u107 107),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2505 u108 108),Z6909,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3610⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5029,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u65 Z1695 65),(R Z5689 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,(R Z7123 u24 24),Z2675,Z2675⟩,Z3832⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5166 u84 84),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1854,(R Z5833 u117 117),Z1854,Z1854⟩,⟨(R u121 Z2951 121),(R Z7446 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z1038,(R (R Z5330 u90 90) u106 106),Z1038,Z1038⟩,⟨(R u57 Z2100 57),(R Z6527 u24 24),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3355,Z7810,Z3355,Z3355⟩,(R (R (R Z4752 u12 12) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4787 u12 12) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1107,(R (R Z5369 u90 90) u117 117),Z1107,Z1107⟩,⟨(R u44 Z2259 44),(R Z6753 u24 24),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3447⟩,⟨⟨(R u7 Z316 7),(R (R Z4912 u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1485,Z5602,Z1485,Z1485⟩,⟨Z2582,Z6951,Z2582,Z2582⟩,Z3675⟩,⟨⟨Z621,(R (R (R Z5078 u84 84) u90 90) u106 106),Z621,Z621⟩,⟨Z1757,Z5736,Z1757,Z1757⟩,⟨Z2744,Z7197,Z2744,Z2744⟩,(R (R Z3979 u12 12) u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5206 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z6059 u24 24),Z1924,Z1924⟩,⟨(R (R Z3118 u108 108) u123 123),Z7541,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩,Z4545⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4822 u12 12) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2342 u125 125),(R Z6837 u24 24),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3503⟩,⟨⟨(R u1 Z398 1),(R Z4946 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,Z5636,Z1555,Z1555⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,Z3739⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5123 u84 84) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5768 u106 106),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2825,Z7259,Z2825,Z2825⟩,(R Z4107 u117 117)⟩,⟨⟨Z882,Z5260,Z882,Z882⟩,⟨Z1975,(R Z6306 u24 24),Z1975,Z1975⟩,⟨(R u126 Z3207 126),(R Z7634 u24 24),(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4847 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1296,Z5525,Z1296,Z1296⟩,⟨(R u44 Z2461 44),Z6892,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3566⟩,⟨⟨Z460,(R Z5008 u117 117),Z460,Z460⟩,⟨Z1654,(R Z5670 u106 106),Z1654,Z1654⟩,⟨Z2658,Z7077,Z2658,Z2658⟩,Z3803⟩,⟨⟨(R u7 Z710 7),(R (R Z5149 u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,(R Z5800 u107 107),Z1831,Z1831⟩,⟨(R u57 Z2937 57),(R Z7332 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z4235⟩,⟨⟨(R Z943 u27 27),Z5287,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u56 Z2047 56),(R (R Z6495 u24 24) u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R Z7707 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4738 u12 12)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4872 u12 12) u107 107) u117 117),Z247,Z247⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5555 u107 107) u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u57 Z2516 57),Z6919,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3616⟩,⟨⟨Z574,Z5034,Z574,Z574⟩,⟨(R u65 Z1703 65),Z5700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z7147,Z2681,Z2681⟩,Z3859⟩,⟨⟨(R u72 Z798 72),(R Z5172 u84 84),(R u72 Z798 72),(R u72 Z798 72)⟩,⟨(R Z1865 u108 108),Z5855,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u121 Z2962 121),Z7468,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4387 u107 107)⟩,⟨⟨Z1049,(R Z5340 u90 90),Z1049,Z1049⟩,⟨(R (R Z2131 u106 106) u107 107),Z6622,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3373,Z7836,Z3373,Z3373⟩,(R (R Z4757 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4791 u12 12) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R (R Z5375 u90 90) u106 106),Z1114,Z1114⟩,⟨Z2310,Z6799,Z2310,Z2310⟩,Z3455⟩,⟨⟨(R u72 (R u71 Z363 71) 72),(R Z4919 u84 84),(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R Z1496 u125 125),(R Z5610 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2590,Z6966,Z2590,Z2590⟩,Z3692⟩,⟨⟨Z635,(R (R Z5082 u84 84) u90 90),Z635,Z635⟩,⟨(R Z1762 u106 106),Z5745,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 Z2780 62),Z7222,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R Z4011 u12 12) u106 106)⟩,⟨⟨(R u65 Z856 65),Z5235,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7581 u24 24),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4561 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4829 u12 12) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),(R (R Z5399 u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2377 126),Z6861,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3515⟩,⟨⟨(R u65 Z422 65),Z4977,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 Z1583 127),(R Z5653 u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2632,Z7054,Z2632,Z2632⟩,Z3762⟩,⟨⟨Z681,(R (R Z5129 u84 84) u107 107),Z681,Z681⟩,⟨Z1819,(R (R Z5775 u106 106) u117 117),Z1819,Z1819⟩,⟨(R u56 Z2831 56),Z7278,(R u56 Z2831 56),(R u56 Z2831 56)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z909,Z5266,Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z6359 u24 24),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z3246 127),(R Z7646 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩,Z4665⟩⟩,⟨⟨⟨Z141,(R Z4857 u12 12),Z141,Z141⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5533 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,Z3589⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5014 u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1658,(R Z5675 u107 107),Z1658,Z1658⟩,⟨(R Z2665 u123 123),(R Z7097 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3809⟩,⟨⟨(R u7 Z719 7),(R (R Z5155 u84 84) u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1835 44),(R (R Z5807 u107 107) u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u57 Z2941 57),(R Z7412 u24 24),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4259 u90 90)⟩,⟨⟨Z974,(R Z5294 u117 117),Z974,Z974⟩,⟨(R u72 Z2071 72),(R Z6506 u24 24),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3323,(R Z7721 u24 24),Z3323,Z3323⟩,(R (R Z4742 u12 12) u107 107)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4878 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u91 Z1427 91),Z5566,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2524 57),Z6925,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3620⟩,⟨⟨Z584,(R Z5052 u117 117),Z584,Z584⟩,⟨Z1723,(R Z5710 u106 106),Z1723,Z1723⟩,⟨Z2694,Z7165,Z2694,Z2694⟩,Z3864⟩,⟨⟨Z803,(R Z5181 u84 84),Z803,Z803⟩,⟨(R Z1869 u108 108),Z5974,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7482,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4415⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5346 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u44 Z2196 44),Z6666,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3384,(R (R Z4761 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4795 u12 12) u90 90) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5382 u90 90) u107 107),Z1121,Z1121⟩,⟨(R Z2320 u46 46),Z6811,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3470⟩,⟨⟨(R u72 (R u71 Z367 71) 72),Z4931,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R u126 Z1530 126),(R Z5618 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2599,(R (R Z6982 u24 24) u28 28),Z2599,Z2599⟩,Z3710⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5105 u84 84) u106 106),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1787,(R (R Z5755 u106 106) u107 107),Z1787,Z1787⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7240 u24 24),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4059 u90 90)⟩,⟨⟨Z866,Z5245,Z866,Z866⟩,⟨(R Z1950 u46 46),Z6202,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7587 u24 24),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4838 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1242 57),(R Z5410 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),Z6884,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3527⟩,⟨⟨(R u65 Z430 65),(R Z4993 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z5657,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7060,Z2642,Z2642⟩,Z3776⟩,⟨⟨Z696,(R Z5133 u84 84),Z696,Z696⟩,⟨(R u44 Z1823 44),(R Z5789 u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2884 56),Z7294,(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4171 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5273 u106 106) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6394,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7692 u24 24) u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,Z4685⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4862 u12 12) u106 106),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u91 Z1372 91),(R Z5544 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2501 u108 108),Z6902,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3595⟩,⟨⟨Z493,(R Z5023 u107 107),Z493,Z493⟩,⟨(R u1 Z1672 1),Z5681,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2670,(R Z7119 u24 24),Z2670,Z2670⟩,Z3828⟩,⟨⟨Z758,(R (R Z5160 u84 84) u107 107),Z758,Z758⟩,⟨Z1845,Z5821,Z1845,Z1845⟩,⟨(R u57 Z2945 57),(R Z7435 u24 24),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R (R Z995 u24 24) u28 28),Z5301,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u57 Z2086 57),(R Z6514 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3335,(R Z7753 u28 28),Z3335,Z3335⟩,(R Z4746 u12 12)⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z4887 u12 12),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨(R u121 Z2542 121),Z6933,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3642⟩,⟨⟨(R Z594 u108 108),(R (R Z5064 u84 84) u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1731,(R Z5717 u107 107),Z1731,Z1731⟩,⟨(R (R Z2714 u84 84) u120 120),Z7179,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3874⟩,⟨⟨(R u1 Z814 1),(R Z5196 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7512 u24 24) u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4451⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z5354 u90 90) u107 107),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R u44 Z2244 44),Z6715,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3422,(R (R Z4768 u12 12) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4782 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1103,(R (R Z5363 u90 90) u106 106),Z1103,Z1103⟩,⟨(R u44 Z2253 44),Z6733,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3443⟩,⟨⟨(R Z298 u69 69),(R (R Z4905 u84 84) u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1472 u30 30),Z5591,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2570,Z6939,Z2570,Z2570⟩,Z3670⟩,⟨⟨Z615,(R Z5071 u84 84),Z615,Z615⟩,⟨Z1750,(R Z5723 u107 107),Z1750,Z1750⟩,⟨Z2740,(R Z7192 u28 28),Z2740,Z2740⟩,Z3879⟩,⟨⟨(R u65 Z843 65),(R Z5201 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6046,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z3071,(R Z7517 u24 24),Z3071,Z3071⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4818 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5388 u90 90) u107 107),Z1127,Z1127⟩,⟨Z2334,(R Z6832 u24 24),Z2334,Z2334⟩,Z3498⟩,⟨⟨Z387,(R (R Z4942 u90 90) u106 106),Z387,Z387⟩,⟨(R u126 Z1546 126),Z5625,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2610,Z7021,Z2610,Z2610⟩,Z3733⟩,⟨⟨Z657,(R (R Z5118 u84 84) u107 107),Z657,Z657⟩,⟨Z1794,(R Z5762 u106 106),Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R Z7251 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4091⟩,⟨⟨Z879,Z5252,Z879,Z879⟩,⟨Z1972,Z6275,Z1972,Z1972⟩,⟨(R u126 Z3204 126),(R Z7594 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4627⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4843 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5522 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6889,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3534⟩,⟨⟨Z450,(R Z5002 u106 106),Z450,Z450⟩,⟨Z1643,(R Z5665 u106 106),Z1643,Z1643⟩,⟨Z2651,Z7073,Z2651,Z2651⟩,Z3787⟩,⟨⟨Z703,(R (R Z5144 u84 84) u117 117),Z703,Z703⟩,⟨Z1828,(R Z5796 u107 107),Z1828,Z1828⟩,⟨(R (R u56 (R Z2904 u24 24) 56) u64 64),Z7304,(R (R u56 (R Z2904 u24 24) 56) u64 64),(R (R u56 (R Z2904 u24 24) 56) u64 64)⟩,Z4223⟩,⟨⟨Z940,(R Z5283 u107 107),Z940,Z940⟩,⟨(R u56 Z2036 56),Z6446,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7703 u24 24),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,(R (R Z4733 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4869 u12 12) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u91 Z1384 91),(R Z5552 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2506 u108 108),Z6911,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3611⟩,⟨⟨(R Z519 u27 27),Z5030,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u65 Z1698 65),Z5691,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2677 56),(R Z7126 u24 24),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3833⟩,⟨⟨(R u72 Z795 72),(R Z5167 u84 84),(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1856,Z5841,Z1856,Z1856⟩,⟨(R u121 Z2952 121),Z7456,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4305 u90 90)⟩,⟨⟨Z1041,(R Z5332 u90 90),Z1041,Z1041⟩,⟨(R u57 Z2102 57),(R Z6530 u24 24),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3357,Z7811,Z3357,Z3357⟩,(R (R Z4754 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4788 u12 12) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R Z5371 u90 90),Z1108,Z1108⟩,⟨(R u44 Z2263 44),Z6764,(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3449⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4913 u84 84),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1487,Z5606,Z1487,Z1487⟩,⟨Z2585,Z6953,Z2585,Z2585⟩,Z3677⟩,⟨⟨Z625,(R (R (R Z5079 u84 84) u90 90) u107 107),Z625,Z625⟩,⟨(R Z1759 u106 106),(R Z5739 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2772,Z7199,Z2772,Z2772⟩,(R Z3983 u12 12)⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6082,Z1925,Z1925⟩,⟨(R (R Z3120 u108 108) u123 123),Z7547,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4824 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5395 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2344 u125 125),(R Z6838 u24 24),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z4947 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1556,Z5641,Z1556,Z1556⟩,⟨Z2619,(R Z7042 u24 24),Z2619,Z2619⟩,Z3741⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5125 u84 84),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),(R Z5769 u106 106),(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u56 Z2826 56),Z7260,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z4113⟩,⟨⟨Z885,Z5261,Z885,Z885⟩,⟨Z1976,(R Z6311 u28 28),Z1976,Z1976⟩,⟨(R u126 Z3208 126),(R Z7636 u24 24),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4851 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5526,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2463,Z6893,Z2463,Z2463⟩,Z3568⟩,⟨⟨Z467,Z5010,Z467,Z467⟩,⟨Z1655,(R Z5672 u107 107),Z1655,Z1655⟩,⟨(R Z2660 u123 123),(R Z7084 u24 24),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3805⟩,⟨⟨(R u7 Z713 7),(R (R Z5150 u84 84) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 Z1832 44),(R Z5802 u107 107),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u91 Z958 91),(R Z5288 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2052 u8 8),(R Z6498 u24 24),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3306 126),(R Z7713 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4739 u12 12)⟩⟩,⟨⟨⟨Z264,(R (R Z4874 u12 12) u107 107),Z264,Z264⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5557 u107 107),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u57 Z2518 57),Z6920,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3617⟩,⟨⟨Z575,Z5040,Z575,Z575⟩,⟨(R u65 Z1704 65),(R Z5703 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2683 56),Z7152,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3860⟩,⟨⟨(R u72 Z799 72),(R (R Z5174 u84 84) u117 117),(R u72 Z799 72),(R u72 Z799 72)⟩,⟨(R Z1866 u108 108),(R Z5858 u117 117),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2963 121),Z7469,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4391⟩,⟨⟨Z1054,(R (R Z5343 u90 90) u107 107),Z1054,Z1054⟩,⟨(R u44 Z2151 44),Z6646,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3375,Z7847,Z3375,Z3375⟩,(R (R (R Z4758 u12 12) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4792 u12 12) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R Z5376 u90 90) u106 106),Z1115,Z1115⟩,⟨(R Z2316 u46 46),Z6801,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3456⟩,⟨⟨(R u72 (R u71 Z364 71) 72),(R Z4921 u90 90),(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R Z1497 u125 125),(R Z5611 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2592,(R Z6972 u28 28),Z2592,Z2592⟩,Z3696⟩,⟨⟨Z644,(R (R Z5083 u84 84) u90 90),Z644,Z644⟩,⟨(R Z1763 u106 106),(R Z5748 u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 Z2781 62),(R Z7227 u24 24),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4041 u12 12)⟩,⟨⟨Z859,(R Z5238 u107 107),Z859,Z859⟩,⟨(R Z1945 u46 46),(R Z6126 u24 24),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7582 u24 24),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4830 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u72 Z1222 72),(R Z5401 u90 90),(R u72 Z1222 72),(R u72 Z1222 72)⟩,⟨(R u126 Z2382 126),Z6864,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3517⟩,⟨⟨(R u65 Z424 65),(R Z4982 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5654 u107 107),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2634,Z7055,Z2634,Z2634⟩,Z3763⟩,⟨⟨Z686,(R Z5130 u84 84),Z686,Z686⟩,⟨(R u44 Z1820 44),(R Z5777 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u56 Z2832 56),Z7284,(R u56 Z2832 56),(R u56 Z2832 56)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5268 u106 106) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),Z6370,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z3247 127),Z7673,(R u127 Z3247 127),(R u127 Z3247 127)⟩,Z4667⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R (R Z4859 u12 12) u106 106) u107 107),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u91 Z1368 91),(R Z5538 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2484,Z6898,Z2484,Z2484⟩,Z3591⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5019 u106 106),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1659,(R (R Z5676 u107 107) u117 117),Z1659,Z1659⟩,⟨Z2666,Z7102,Z2666,Z2666⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R (R Z5157 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1836 44),(R Z5809 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u57 Z2942 57),(R Z7413 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z980,Z5296,Z980,Z980⟩,⟨(R u72 Z2074 72),(R Z6507 u24 24),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3326,(R Z7725 u24 24),Z3326,Z3326⟩,(R Z4743 u12 12)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4879 u12 12) u117 117),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u91 Z1430 91),Z5567,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2525 57),Z6926,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3632⟩,⟨⟨Z586,(R Z5060 u84 84),Z586,Z586⟩,⟨Z1724,(R Z5711 u106 106),Z1724,Z1724⟩,⟨Z2695,Z7173,Z2695,Z2695⟩,Z3866⟩,⟨⟨(R u72 Z804 72),(R Z5185 u84 84),(R u72 Z804 72),(R u72 Z804 72)⟩,⟨(R Z1870 u108 108),(R Z5986 u24 24),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7490 u24 24),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4431 u106 106)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R Z5350 u90 90),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u44 Z2198 44),Z6682,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3385,(R (R Z4762 u12 12) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4797 u12 12) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5383 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2322,Z6813,Z2322,Z2322⟩,Z3471⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R Z4933 u117 117),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u126 Z1535 126),(R Z5619 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2602,(R Z6983 u24 24),Z2602,Z2602⟩,Z3712⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5107 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1788,(R (R Z5756 u106 106) u107 107),Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R Z7241 u24 24),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z4067⟩,⟨⟨Z875,(R Z5248 u106 106),Z875,Z875⟩,⟨Z1951,Z6238,Z1951,Z1951⟩,⟨(R u126 Z3200 126),(R Z7589 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4593 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4839 u12 12) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1244 57),(R (R Z5413 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2394 126),Z6885,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3528⟩,⟨⟨(R u65 Z431 65),Z4994,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5659 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2643,Z7061,Z2643,Z2643⟩,Z3778⟩,⟨⟨Z699,(R (R Z5134 u84 84) u117 117),Z699,Z699⟩,⟨Z1824,(R Z5790 u107 107),Z1824,Z1824⟩,⟨(R (R u56 Z2899 56) u64 64),Z7298,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5275 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6406 u24 24),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7695 u24 24) u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,Z4687⟩⟩,⟨⟨⟨Z182,(R (R Z4863 u12 12) u106 106),Z182,Z182⟩,⟨(R u91 Z1373 91),(R Z5545 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2502 u108 108),Z6905,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3596⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5024 u107 107),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u65 Z1689 65),(R Z5683 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2671 56),(R Z7120 u24 24),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3829⟩,⟨⟨Z761,(R (R (R Z5161 u84 84) u107 107) u117 117),Z761,Z761⟩,⟨Z1847,(R Z5824 u117 117),Z1847,Z1847⟩,⟨(R u57 Z2946 57),(R Z7436 u24 24),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z996 u24 24) u28 28),Z5305,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u57 Z2089 57),(R Z6515 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,Z7798,Z3351,Z3351⟩,(R (R Z4747 u12 12) u117 117)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z4892 u12 12),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1461,(R Z5582 u117 117),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z6934,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3644⟩,⟨⟨(R Z595 u108 108),(R Z5065 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1735,(R Z5718 u107 107),Z1735,Z1735⟩,⟨(R (R Z2715 u84 84) u120 120),Z7182,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3875⟩,⟨⟨(R u1 Z817 1),(R Z5197 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z6010,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7513 u24 24),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4455 u117 117)⟩,⟨⟨(R Z1099 u24 24),(R Z5355 u90 90),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u44 Z2245 44),Z6716,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3425,(R (R Z4774 u12 12) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25096 ok25096)
