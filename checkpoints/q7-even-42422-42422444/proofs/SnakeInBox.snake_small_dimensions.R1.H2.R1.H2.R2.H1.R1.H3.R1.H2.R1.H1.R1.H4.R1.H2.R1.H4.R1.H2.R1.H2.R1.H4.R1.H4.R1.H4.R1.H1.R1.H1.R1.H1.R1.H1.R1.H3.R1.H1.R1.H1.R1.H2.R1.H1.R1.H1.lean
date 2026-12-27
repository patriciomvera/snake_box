import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16588 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 909834886935248918) (lf 548899) (lf 548899)) (lf 9076653869361651925142) (lf 57731273498697) (lf 1867876)) (node (node (lf 12013756563) (lf 111063828398148) (lf 12013756563) (lf 12013756563)) (lf 13624713411) (lf 7986798647) (lf 9150539933640156676168)) (node (lf 15101075601) (lf 118760746303624) (lf 3277119) (lf 138001058709546)) (node (lf 1351106279510409228) (lf 6376022043) (lf 3539325) (lf 7305793433487435923464))) (node (node (node (lf 13221601413) (lf 882795693897973796) (lf 13221601413) (lf 13221601413)) (lf 12685107373) (lf 1941677) (lf 102266795671606)) (node (lf 12215050386) (lf 117111478853765) (lf 1121531563521802424) (lf 126458870415456)) (node (lf 15235080355) (lf 14966972619) (lf 3473749) (lf 1130512370872401982)) (node (lf 4228259887) (lf 139652943691934) (lf 7084387479601361141788) (lf 6124985642184786214924))) (node (node (node (lf 85771571798148) (lf 855775195645329446) (lf 85771571798148) (lf 85771571798148)) (lf 140200686117051) (lf 1949872) (lf 126456051843126)) (node (lf 156132597465100) (lf 113263121064130) (lf 1720444884563640382) (lf 1130507969201946632)) (node (lf 127005875364007) (lf 119311307530437) (lf 3457381) (lf 5460866824533992112136)) (node (lf 1450033) (lf 1035953273856082082) (lf 8486403088396713525292) (lf 101164465848332))) (node (node (node (lf 1187981) (lf 107764488405060) (lf 1187981) (lf 1187981)) (lf 9371806279240076607646) (lf 1859795) (lf 8265096210403906191418)) (node (lf 1302683) (lf 48933703852101) (lf 3293455) (lf 138002266538010)) (node (lf 1333122666856742920) (lf 5973385289) (lf 3252619) (lf 738665112659066888)) (node (lf 837769598262853778) (lf 61029808136231) (lf 125357211287616) (lf 882786896194338836)))) (node (node (node (node (lf 1597573) (lf 972878684917268506) (lf 1597573) (lf 1597573)) (lf 136902151184567) (lf 7047274569) (lf 125359358771296)) (node (node (lf 117108525670547) (lf 107759119499332) (lf 117108525670547) (lf 117108525670547)) (lf 14161600707) (lf 17114783975) (lf 9371954905720602493000)) (node (lf 1008911880251736208) (lf 13826089154) (lf 3440961) (lf 1130534359763107882)) (node (lf 103915728511141) (lf 15101305045) (lf 3441023) (lf 882780300735184904))) (node (node (node (lf 7231862348606289805445) (lf 792724800862027814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992669) (lf 13503584176538181550126) (lf 9150422830154240180278)) (node (lf 5972877333) (lf 954873085387358340) (lf 3113076) (lf 139653412798566)) (node (lf 6778363941) (lf 16040845519) (lf 3440987) (lf 1130534361105285182)) (node (lf 4228243495) (lf 15101321433) (lf 100067101294636) (lf 7010429357724455305228))) (node (node (node (lf 1216014783430770704) (lf 8781650069469870669862) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 140200686117023) (lf 811091) (lf 9371981917422762115126)) (node (lf 10537312397) (lf 126457663250626) (lf 1148555360443678910) (lf 137997836746760)) (node (lf 126456052433063) (lf 121510599237781) (lf 3309929) (lf 828743704423596040)) (node (lf 12953460911) (lf 13134604255219359170596) (lf 109963377180726) (lf 6494001592850987663380))) (node (node (node (lf 1450129) (lf 1071965575314260038) (lf 1450129) (lf 1450129)) (lf 21475369008) (lf 991349) (lf 9371981919621785370682)) (node (lf 10671579287) (lf 48933166948361) (lf 3326231) (lf 134702523777060)) (node (lf 102816082665643) (lf 8120967257) (lf 3449251) (lf 747672311913824264)) (node (lf 65425170161687) (lf 127008828350631) (lf 1638472) (lf 111060607172628)))) (node (node (node (node (lf 106663500726404) (lf 7969741127546529169444) (lf 106663500726404) (lf 106663500726404)) (lf 16644571321) (lf 8121032777) (lf 126459138850916)) (node (node (lf 116558702747794) (lf 972886378143219782) (lf 116558702747794) (lf 116558702747794)) (lf 1613893) (lf 13872496543863466164312) (lf 123159530176596)) (node (lf 2885984291) (lf 1695823) (lf 3211591) (lf 134703329247300)) (node (lf 130303739076749) (lf 1826911) (lf 1277980) (lf 111059801866248))) (node (node (node (lf 9664798852) (lf 111063023796262) (lf 9664798852) (lf 9664798852)) (lf 69823350956091) (lf 17114718415) (lf 8412580088802280210486)) (node (lf 3959660571) (lf 1630279) (lf 2007277) (lf 16845979765)) (node (lf 125355869642914) (lf 696403) (lf 3375457) (lf 1130534361642156102)) (node (lf 12819243183) (lf 6913040483) (lf 1409068) (lf 666609716033650700))) (node (node (node (lf 1433759) (lf 101166881570864) (lf 1433759) (lf 1433759)) (lf 140200551866543) (lf 2007219) (lf 105565599039546)) (node (lf 14832345229) (lf 57729259987013) (lf 3318163) (lf 1130484879725854732)) (node (lf 7046750245) (lf 9002984002601856041108) (lf 3457387) (lf 666607518621007880)) (node (lf 864788446912544912) (lf 1099008066820260036) (lf 136351656640566) (lf 7969786154746709934100))) (node (node (node (lf 1812127763) (lf 12348883024) (lf 1812127763) (lf 1812127763)) (lf 12953575601) (lf 2007269) (lf 116561118134336)) (node (lf 14966579351) (lf 57729796874249) (lf 3162407) (lf 1130500274633703462)) (node (lf 102266125508770) (lf 136903762026697) (lf 3187075) (lf 855785093397463048)) (node (lf 105015777091751) (lf 135805189808295) (lf 136352864600136) (lf 7969732112650693017622)))) (node (node (node (node (lf 11074084997) (lf 855785095276511268) (lf 11074084997) (lf 11074084997)) (lf 9224227824150619963546) (lf 199018987405354) (lf 139653412798566)) (node (node (lf 1252030385236402194) (lf 118754235842640) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 117111478853827) (lf 136905775325369) (lf 9371954912317672259668)) (node (lf 12013838499) (lf 6375989319) (lf 3457357) (lf 134704671424600)) (node (lf 8707709976289488486540) (lf 139653010940110) (lf 6863008536317934354460) (lf 972852293282758664))) (node (node (node (lf 109960827576452) (lf 101166210678822) (lf 109960827576452) (lf 109960827576452)) (lf 96114251522628260181950494) (lf 16040960177) (lf 9371846809433940754486)) (node (lf 102815008776339) (lf 1468229558850871362) (lf 1810621) (lf 1130496974085505032)) (node (lf 1368103) (lf 12544308436063486623812) (lf 3514795) (lf 16845979752)) (node (lf 16040452267) (lf 15369789635) (lf 136350985551916) (lf 8781316788803793485836))) (node (node (node (lf 5435957261) (lf 999903583229689918) (lf 5435957261) (lf 5435957261)) (lf 9371810785588751548590) (lf 2023603) (lf 9150449853951027707962)) (node (lf 6375596059) (lf 44535120453641) (lf 3383707) (lf 138002266488852)) (node (lf 3288637449) (lf 53332287332425) (lf 3482023) (lf 675614717875765256)) (node (lf 12282388643) (lf 1892455) (lf 1523770) (lf 999900282278887444))) (node (node (node (lf 14161191059) (lf 999903577860980798) (lf 14161191059) (lf 14161191059)) (lf 869299194305118384) (lf 8121147495) (lf 9371972915721065496640)) (node (lf 15101075615) (lf 119310502125705) (lf 3195179) (lf 1130512369261789222)) (node (lf 26941055131661) (lf 136354476007636) (lf 3416479) (lf 972878683709308936)) (node (lf 105015642841255) (lf 1108012517094375590) (lf 126458065109076) (lf 7969786155846221561878))))) (node (node (node (node (node (lf 1161964990027153412) (lf 111060741390358) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 9076626847213796245654) (lf 7047274597) (lf 1884262)) (node (node (lf 14161240211) (lf 111063828594756) (lf 14161240211) (lf 14161240211)) (lf 14161584323) (lf 17114800375) (lf 9371900862525073948744)) (node (lf 105563720745104) (lf 118760746287240) (lf 3309887) (lf 1130507971483648042)) (node (lf 97318390292645) (lf 23220437074) (lf 3359103) (lf 909834885995724808))) (node (node (node (lf 11074183301) (lf 972867686445547556) (lf 11074183301) (lf 11074183301)) (lf 12685107357) (lf 15906676909) (lf 8264979114614571089974)) (node (lf 12215107735) (lf 125907571875973) (lf 136905573990584) (lf 136354475212896)) (node (lf 15235113123) (lf 16040714443) (lf 3490133) (lf 138002266832958)) (node (lf 3154468903) (lf 1843297) (lf 9371783744745506291740) (lf 6272559594774731063308))) (node (node (node (lf 94567664820356) (lf 8191246172719034187814) (lf 94567664820356) (lf 94567664820356)) (lf 106115691372703) (lf 1933488) (lf 136351656640566)) (node (lf 10537361557) (lf 1035941177416278210) (lf 1720444884563509310) (lf 1130511267736879112)) (node (lf 100067236438178) (lf 119311307530389) (lf 3506533) (lf 909804099669688328)) (node (lf 4362477613) (lf 1876069) (lf 116559775957036) (lf 6051207677487115059220))) (node (node (node (lf 11879456909) (lf 108863999836230) (lf 11879456909) (lf 11879456909)) (lf 1581121) (lf 1859763) (lf 125356808634426)) (node (lf 1302679) (lf 57729796874309) (lf 3326223) (lf 137999044902938)) (node (lf 1400875) (lf 8120901717) (lf 3375481) (lf 6494001586253917896712)) (node (lf 1499191) (lf 108203214782563847118798886) (lf 126456722931776) (lf 882786897804951572)))) (node (node (node (node (lf 1335443) (lf 101165405372442) (lf 1335443) (lf 1335443)) (lf 12886417590) (lf 66527500738633) (lf 126458870415456)) (node (node (lf 117108525670533) (lf 972885278631592004) (lf 117108525670533) (lf 117108525670533)) (lf 15235342531) (lf 17114783927) (lf 9150611991234194735176)) (node (lf 123158188507280) (lf 5436383245) (lf 3506497) (lf 1130507971886301232)) (node (lf 97318390243469) (lf 15101304989) (lf 3506559) (lf 891787498379329544))) (node (node (node (lf 1122313) (lf 855785095410728998) (lf 1122313) (lf 1122313)) (lf 864795044787617948) (lf 17114718439) (lf 7379562420672666271798)) (node (lf 5972877321) (lf 1026930679425286276) (lf 2056429) (lf 139654620758136)) (node (lf 125905692565667) (lf 1071978770998051014) (lf 3473755) (lf 138002266898502)) (node (lf 7449600047) (lf 15101305049) (lf 102266124582956) (lf 7231790286609372577804))) (node (node (node (lf 1302673) (lf 972878685991010346) (lf 1302673) (lf 1302673)) (lf 105015911309487) (lf 13651122103079349665842) (lf 9372062982216054931510)) (node (lf 12684861589) (lf 1646665) (lf 1148555360443547838) (lf 1130522262853320712)) (node (lf 1035927981531652258) (lf 119311307415701) (lf 3359083) (lf 7010429355525432049672)) (node (lf 12953460909) (lf 13134604253569890156580) (lf 116560447045686) (lf 828753600833699860))) (node (node (node (lf 1204243) (lf 118760813297752) (lf 1204243) (lf 1204243)) (lf 106115691421873) (lf 958565) (lf 9372062984415078187066)) (node (lf 12819095707) (lf 57729259970569) (lf 3195163) (lf 138001058660388)) (node (lf 837765199746654370) (lf 8120901705) (lf 3473785) (lf 828759097586614280)) (node (lf 11437512784544503578662) (lf 135805726941383) (lf 123158724870216) (lf 81370840432660)))) (node (node (node (node (lf 4630814725) (lf 747687705076613156) (lf 4630814725) (lf 4630814725)) (lf 34638576050203) (lf 13282196222757368004680) (lf 136354743648356)) (node (node (lf 116558232961156) (lf 999907975907491910) (lf 116558232961156) (lf 116558232961156)) (lf 5704851525) (lf 1693419988264583272) (lf 125358553464916)) (node (lf 2886000675) (lf 5436465223) (lf 3227975) (lf 16845979832)) (node (lf 6936768500368374268044) (lf 8523620447) (lf 125354795368476) (lf 111059802062856))) (node (node (node (lf 109960827576452) (lf 101166210482214) (lf 109960827576452) (lf 109960827576452)) (lf 69823350956087) (lf 17114718383) (lf 8486367065097252634678)) (node (lf 10404224882845128286226) (lf 1468216364308684866) (lf 2007229) (lf 1130480481410842632)) (node (lf 125355399856260) (lf 14295916739) (lf 3408225) (lf 16845979728)) (node (lf 16040468655) (lf 827491) (lf 123156845821996) (lf 7969660049559096819724))) (node (node (node (lf 1695903) (lf 101166881767472) (lf 1695903) (lf 1695903)) (lf 140200551833775) (lf 2056439) (lf 8265006138411358617658)) (node (lf 8117414155484147122316) (lf 40136939708425) (lf 3350935) (lf 1130494775330652172)) (node (lf 3288653833) (lf 9003002017000365523092) (lf 3285391) (lf 6124994647185017716744)) (node (lf 1466419) (lf 1099008066820260004) (lf 139650191573046) (lf 792714905257377812))) (node (node (node (lf 10134659219) (lf 999917876880851032) (lf 10134659219) (lf 10134659219)) (lf 106115557171377) (lf 2007253) (lf 123158187999296)) (node (lf 14966841503) (lf 57730333745161) (lf 3227943) (lf 134702523793446)) (node (lf 102266259726498) (lf 136904298930377) (lf 3219847) (lf 882806691161735176)) (node (lf 105015777091735) (lf 1108016365720846534) (lf 139651399532616) (lf 828753600967917590)))) (node (node (node (node (lf 13221568645) (lf 882806693040783396) (lf 13221568645) (lf 13221568645)) (lf 9224218816401005428890) (lf 24294211626) (lf 139654620758136)) (node (node (lf 100615985488019) (lf 1071978764487606352) (lf 100615985488019) (lf 100615985488019)) (lf 125907571876035) (lf 136905708437720) (lf 9150611997831264501844)) (node (lf 15235063971) (lf 7449731143) (lf 3490125) (lf 16443179112)) (node (lf 8707709974640019669132) (lf 123160269275294) (lf 7084369465202851627036) (lf 5534689831825006821388))) (node (node (node (lf 3020136461) (lf 1071957877524906022) (lf 3020136461) (lf 3020136461)) (lf 106115691405495) (lf 1949932) (lf 116560447045686)) (node (lf 86871888846994) (lf 127007083520195) (lf 1126034063100707004) (lf 1130500272620437512)) (node (lf 6912663591) (lf 12544308436063486623764) (lf 3375461) (lf 138004682850414)) (node (lf 12819226791) (lf 15369789603) (lf 139649520484396) (lf 909809597496344588))) (node (node (node (lf 3288473609) (lf 104465953521726) (lf 3288473609) (lf 3288473609)) (lf 9371810785588751548574) (lf 2056419) (lf 7822320309438543102010)) (node (lf 4228112407) (lf 57730333745223) (lf 3211535) (lf 138002266505238)) (node (lf 7046832165) (lf 66526963769429) (lf 3359091) (lf 6125057697579801018376)) (node (lf 12282388627) (lf 61029942616135) (lf 136351925076026) (lf 7969849205141493235732))) (node (node (node (lf 10403111059) (lf 891820483728162884) (lf 10403111059) (lf 10403111059)) (lf 1597507) (lf 8121147447) (lf 9371981922920320254016)) (node (lf 12953297041) (lf 119310502109321) (lf 3457325) (lf 138002266636326)) (node (lf 24741897609229) (lf 136354006204616) (lf 3441021) (lf 999900281473581064)) (node (lf 100617327796375) (lf 1108016365720617126) (lf 136353669906516) (lf 101165136740374))))) (node (node (node (node (node (lf 1204357) (lf 972859989864153110) (lf 1204357) (lf 1204357)) (lf 9076653869361651826838) (lf 66527500755017) (lf 2031736)) (node (node (lf 1220629) (lf 972885277557784644) (lf 1220629) (lf 1220629)) (lf 15235326147) (lf 16712130791) (lf 123158724870216)) (node (lf 123155906789520) (lf 1687755) (lf 3350935) (lf 1130512369530224682)) (node (lf 130304007577771) (lf 23220437018) (lf 3383707) (lf 882780299124572168))) (node (node (node (lf 13221666949) (lf 828755801064947750) (lf 13221666949) (lf 13221666949)) (lf 12953559213) (lf 1957999) (lf 8412553067204515938358)) (node (lf 100066162565266) (lf 125908377182341) (lf 2089211) (lf 126459138850916)) (node (lf 8338730055520019054755) (lf 14966972615) (lf 3359067) (lf 1130525565012131902)) (node (lf 4228243499) (lf 193520556818520) (lf 9371810766343270563868) (lf 6493920523659648335884))) (node (node (node (lf 94568470151309) (lf 972868785957175334) (lf 94568470151309) (lf 94568470151309)) (lf 140200686117047) (lf 974947) (lf 139650191573046)) (node (lf 10537361549) (lf 126457260597442) (lf 140203773386943) (lf 1130512367248523272)) (node (lf 126455515504802) (lf 117112149942421) (lf 3359079) (lf 6124985639985762959368)) (node (lf 11215908654132681342992) (lf 57731139018789) (lf 123156845821996) (lf 6124994653782087483412))) (node (node (node (lf 1187977) (lf 972886383511928902) (lf 1187977) (lf 1187977)) (lf 175926223028272) (lf 1728691) (lf 139650460008506)) (node (lf 1564831) (lf 44535120437257) (lf 3227927) (lf 1130494776941264932)) (node (lf 3959791659) (lf 66526963769417) (lf 3408249) (lf 828753600028393480)) (node (lf 34638307680279) (lf 131407143526599) (lf 136352327729216) (lf 891794095449096212)))) (node (node (node (node (lf 1597587) (lf 6494001601647080685604) (lf 1597587) (lf 1597587)) (lf 136352328261814) (lf 8121032805) (lf 136354475212896)) (node (node (lf 85771907383428) (lf 972886377069412422) (lf 85771907383428) (lf 85771907383428)) (lf 14161633475) (lf 16577781943) (lf 9150620998433449492552)) (node (lf 123158188490896) (lf 22280798276) (lf 3522881) (lf 138002266718256)) (node (lf 130304007577741) (lf 14832803997) (lf 3539327) (lf 7969885227341442498568))) (node (node (node (lf 598025) (lf 882806693175001126) (lf 598025) (lf 598025)) (lf 1564735) (lf 16040911055) (lf 7822284278442500816950)) (node (lf 5972860937) (lf 1026937276495052932) (lf 2056413) (lf 9372063005305799114848)) (node (lf 125905692565637) (lf 6510223433) (lf 3490139) (lf 138001997496390)) (node (lf 11879702699) (lf 123709958095064) (lf 105564659515436) (lf 7305577262904345001996))) (node (node (node (lf 1433745) (lf 101166479114282) (lf 1433745) (lf 1433745)) (lf 105015911309471) (lf 2023669) (lf 7379562422871689527354)) (node (lf 14832345237) (lf 44535120453701) (lf 1148555359906676926) (lf 137997836943368)) (node (lf 3288653861) (lf 9003002018649834406084) (lf 3391851) (lf 7231790284410349322248)) (node (lf 11879686289) (lf 125909316706469) (lf 1490998) (lf 7969741118750436147220))) (node (node (node (lf 1543675923) (lf 13557497960) (lf 1543675923) (lf 1543675923)) (lf 106115691389105) (lf 958549) (lf 8486403099391829803072)) (node (lf 14966579355) (lf 57730333810761) (lf 3293467) (lf 138002266619940)) (node (lf 95669055742114) (lf 123709622493385) (lf 3506553) (lf 7969786148149640167432)) (node (lf 105015777091763) (lf 135805726941351) (lf 125357748158536) (lf 972858890352525332)))) (node (node (node (node (lf 9463472261) (lf 828759099465662500) (lf 9463472261) (lf 9463472261)) (lf 9224227824150620029098) (lf 7449894955) (lf 139653278580836)) (node (node (lf 116558702747780) (lf 8781650087062056714310) (lf 116558702747780) (lf 116558702747780)) (lf 6778593349) (lf 1693419988264583256) (lf 126458065109076)) (node (lf 11208532131) (lf 6376005711) (lf 3293511) (lf 16443179088)) (node (lf 8707709976289488486564) (lf 140202833862863) (lf 136349911810076) (lf 972852292208951304))) (node (node (node (lf 109960827576452) (lf 972878685722574886) (lf 109960827576452) (lf 109960827576452)) (lf 69823216705591) (lf 140203773452495) (lf 9150449851752004452406)) (node (lf 102815008792731) (lf 12027736546106405347394) (lf 1941725) (lf 1130493675550572552)) (node (lf 1026915284114751620) (lf 14295916691) (lf 3440993) (lf 122059347632222)) (node (lf 11745452199) (lf 843875) (lf 125355869110316) (lf 8191020978444014092300))) (node (node (node (lf 1695919) (lf 111063426596926) (lf 1695919) (lf 1695919)) (lf 140200551833759) (lf 2023651) (lf 8412580091001303466042)) (node (lf 1302559) (lf 48933703852103) (lf 3449251) (lf 134702523580428)) (node (lf 7046832167) (lf 9003002018649834291348) (lf 3309935) (lf 6493929528659879837704)) (node (lf 3959873587) (lf 9003074083391570215076) (lf 109963645616186) (lf 101165002522644))) (node (node (node (lf 10403094675) (lf 118759604682840) (lf 10403094675) (lf 10403094675)) (lf 12953559217) (lf 2023543) (lf 136352327729216)) (node (lf 12953313437) (lf 119310502125765) (lf 3309863) (lf 138001058676774)) (node (lf 1417261) (lf 1117015867454554312) (lf 3375485) (lf 891813890416492552)) (node (lf 101717107859607) (lf 1108016365720846502) (lf 1736788) (lf 7969741119849947774998)))) (node (node (node (node (lf 10000375941) (lf 101166076264484) (lf 10000375941) (lf 10000375941)) (lf 9224227823600260169882) (lf 199018987405354) (lf 7379535399074901999670)) (node (node (lf 100066162565266) (lf 1071978764487688286) (lf 100066162565266) (lf 100066162565266)) (lf 125908377182403) (lf 136905708437688) (lf 9372062998708729348180)) (node (lf 11476983971) (lf 7449862223) (lf 3391829) (lf 16845832296)) (node (lf 8707709976289488437388) (lf 139653010940062) (lf 8412535038512355262492) (lf 5682263784414951669772))) (node (node (node (lf 95118293082253) (lf 7969849215037097885734) (lf 95118293082253) (lf 95118293082253)) (lf 106115691405487) (lf 15973843120) (lf 123157516910646)) (node (lf 102265185853586) (lf 127007486189767) (lf 69826438225983) (lf 134702523547656)) (node (lf 10847144912193109418018) (lf 12544308434414017740820) (lf 3391845) (lf 138003608305758)) (node (lf 16040452263) (lf 15504007363) (lf 8412535047308448284716) (lf 828752500785184780))) (node (node (node (lf 5435957257) (lf 891820490707484740) (lf 5435957257) (lf 5435957257)) (lf 9371810785588751483038) (lf 2056403) (lf 8486403096093294919738)) (node (lf 6375596055) (lf 48933166964745) (lf 3244303) (lf 1130494776270176282)) (node (lf 7046733833) (lf 6510288981) (lf 3391859) (lf 6493992579054663139336)) (node (lf 12550824099) (lf 61029942616103) (lf 116561118134336) (lf 7305793440084505690132))) (node (node (node (lf 12013723795) (lf 7969885260326791331908) (lf 12013723795) (lf 12013723795)) (lf 4765294659) (lf 8523800679) (lf 9372062987713613070400)) (node (lf 15100780689) (lf 118760746303684) (lf 3309873) (lf 1130525563401519142)) (node (lf 26941055082509) (lf 136354476007624) (lf 3473789) (lf 101164197412872)) (node (lf 7010591510958326464662) (lf 9076870067985174806694) (lf 139652204838996) (lf 972878684648833046))))) (node (node (node (node (node (lf 1335429) (lf 828753601236353050) (lf 1335429) (lf 1335429)) (lf 9076653868811560468630) (lf 8121032807) (lf 2080894)) (node (node (lf 5704491029) (lf 999906875724660804) (lf 5704491029) (lf 5704491029)) (lf 13624729795) (lf 16712130743) (lf 136352864600136)) (node (lf 123158188507292) (lf 1663170) (lf 3408193) (lf 138002266669098)) (node (lf 130303739125901) (lf 23220338714) (lf 3408255) (lf 7969876220142187741192))) (node (node (node (lf 13221798021) (lf 828759099599880230) (lf 13221798021) (lf 13221798021)) (lf 12953559197) (lf 8523735143) (lf 8486340043499488362550)) (node (lf 1543675913) (lf 1026937276696404162) (lf 2056379) (lf 139653278580836)) (node (lf 1351717) (lf 16040714439) (lf 3391835) (lf 138001460822078)) (node (lf 7449468971) (lf 15101321437) (lf 136349911810076) (lf 828743704692031500))) (node (node (node (lf 94568470126724) (lf 999890383721447462) (lf 94568470126724) (lf 94568470126724)) (lf 140200686117039) (lf 974931) (lf 9371972910223507357750)) (node (lf 14832345243) (lf 126457663258823) (lf 1148555360443678942) (lf 138002266390536)) (node (lf 126456052375714) (lf 121510599237829) (lf 3178857) (lf 6493920521460625080328)) (node (lf 11879702701) (lf 13134604255219359170628) (lf 136350985551916) (lf 828744804740546580))) (node (node (node (lf 11879456905) (lf 108864000032838) (lf 11879456905) (lf 11879456905)) (lf 21475369022) (lf 9224480056518695862450) (lf 9371972912422530613306)) (node (lf 1826975) (lf 57730333745221) (lf 3293463) (lf 1130500274499485732)) (node (lf 10994520702001000833058) (lf 6510288969) (lf 3424633) (lf 7969741112153366380552)) (node (lf 34638307581975) (lf 131407143526567) (lf 116561655005256) (lf 891794097059708948)))) (node (node (node (node (lf 1597603) (lf 828753601907441700) (lf 1597603) (lf 1597603)) (lf 16644513974) (lf 7047258185) (lf 139653010145376)) (node (node (lf 954848892909928580) (lf 108858631127110) (lf 954848892909928580) (lf 954848892909928580)) (lf 15235375299) (lf 2039929) (lf 9372062992111659581512)) (node (lf 1335331) (lf 22280699916) (lf 3547567) (lf 138001461477438)) (node (lf 103915460010125) (lf 123160135106716) (lf 94568469331996) (lf 891787499989942280))) (node (node (node (lf 110510650499205) (lf 891813892429758502) (lf 110510650499205) (lf 110510650499205)) (lf 35738356244535) (lf 16040911023) (lf 8265006136212335362102)) (node (lf 1269787) (lf 1026937276696404100) (lf 2056381) (lf 9371981942711529554020)) (node (lf 94569074278532) (lf 1728595) (lf 3318163) (lf 1130525565549002822)) (node (lf 11879702695) (lf 1859683) (lf 116559775957036) (lf 909808497984700428))) (node (node (node (lf 1695889) (lf 855785096081817648) (lf 1695889) (lf 1695889)) (lf 140200551866551) (lf 2007267) (lf 7822284280641524072506)) (node (lf 12684861581) (lf 48933166964805) (lf 3195139) (lf 1103463281961631756)) (node (lf 2617548809) (lf 9003002018649834406036) (lf 3441003) (lf 666607517010395144)) (node (lf 12953460881) (lf 130307497435301) (lf 125356540198966) (lf 747678908983590932))) (node (node (node (lf 1812111379) (lf 118759604551760) (lf 1812111379) (lf 1812111379)) (lf 12953575609) (lf 2040053) (lf 9371846814931498893376)) (node (lf 12819095703) (lf 48933703852041) (lf 3440925) (lf 1130496976098770982)) (node (lf 102266259734699) (lf 136904298930389) (lf 3539321) (lf 792708308187611144)) (node (lf 101717107957927) (lf 131407143297191) (lf 126457259802696) (lf 6125057705276382412822)))) (node (node (node (node (lf 10000343173) (lf 792723701350400036) (lf 10000343173) (lf 10000343173)) (lf 9224227824150620029082) (lf 24294309986) (lf 136354877866086)) (node (node (lf 1237015) (lf 13556842576) (lf 1237015) (lf 1237015)) (lf 6778691653) (lf 1693419988130267224) (lf 136353669906516)) (node (lf 11476967587) (lf 7449747535) (lf 3342663) (lf 16845832272)) (node (lf 8707655931444491223180) (lf 140202833862815) (lf 139648446742556) (lf 74773770665992))) (node (node (node (lf 13422952585) (lf 999900283486847014) (lf 13422952585) (lf 13422952585)) (lf 96111964126363120197550110) (lf 1144045712428351662) (lf 9371810780636921724982)) (node (lf 102814874558611) (lf 1468229558850879559) (lf 1941693) (lf 1130494775062216712)) (node (lf 125355869642884) (lf 116562394103954) (lf 3490145) (lf 138003609108574)) (node (lf 12819226795) (lf 15504023779) (lf 126455380754476) (lf 666609717644263436))) (node (node (node (lf 113261375897744) (lf 972881985465417790) (lf 113261375897744) (lf 113261375897744)) (lf 7084410014100092207262) (lf 2023635) (lf 8486367067296275890234)) (node (lf 4228112411) (lf 57729796874311) (lf 3514795) (lf 138002266423308)) (node (lf 7046750217) (lf 1777753) (lf 3342703) (lf 828744803935240200)) (node (lf 12550856883) (lf 1099008066820014244) (lf 116560715481146) (lf 972878684514615316))) (node (node (node (lf 12013707411) (lf 130854232637544) (lf 12013707411) (lf 12013707411)) (lf 12953526449) (lf 8523817079) (lf 8486529200181396406336)) (node (lf 15100797085) (lf 110514274869385) (lf 3408169) (lf 1130507971215212582)) (node (lf 26941055131685) (lf 123159866671304) (lf 3391869) (lf 101164197216264)) (node (lf 135802102669479) (lf 1071983720075411622) (lf 125358553464916) (lf 747680008495218710)))) (node (node (node (node (lf 11074117765) (lf 101166076461092) (lf 11074117765) (lf 11074117765)) (lf 12953559227) (lf 1941733) (lf 7822257256844736544822)) (node (lf 10604437650) (lf 125908377215173) (lf 1121531563521802424) (lf 125359358771296)) (node (lf 12013854883) (lf 13893198023) (lf 3424597) (lf 1130511271360757822)) (node (lf 3288719403) (lf 1144037465621381278) (lf 9371765730346996776988) (lf 6051198665889813790732))) (node (node (node (lf 774704907479523460) (lf 8191210143922015158310) (lf 774704907479523460) (lf 774704907479523460)) (lf 106115691405471) (lf 15973843120) (lf 125356540198966)) (node (lf 1286173) (lf 127007486173379) (lf 1720444884563640414) (lf 138001058430984)) (node (lf 127005875298467) (lf 12544308436063486509076) (lf 3424613) (lf 1130534363252768862)) (node (lf 16040583343) (lf 15504007331) (lf 109962706092076) (lf 828753600296828940))) (node (node (node (lf 9731940489) (lf 107764488208452) (lf 9731940489) (lf 9731940489)) (lf 9371810785588483047582) (lf 2056371) (lf 9371846811632964010042)) (node (lf 6375858207) (lf 57729259986953) (lf 3260687) (lf 1130512368456482842)) (node (lf 7046832137) (lf 66526426865737) (lf 3424627) (lf 828752500516749320)) (node (lf 12550824083) (lf 57731273252903) (lf 1572928) (lf 909834886801031188))) (node (node (node (lf 14161207443) (lf 891820485338775620) (lf 14161207443) (lf 14161207443)) (lf 13356277955) (lf 8523800631) (lf 8486457146985404858440)) (node (lf 15101075613) (lf 110514207752328) (lf 3408183) (lf 1130500274902138922)) (node (lf 1351106279510458404) (lf 1117015867454554312) (lf 3506557) (lf 8191210127429340741640)) (node (lf 9076653869361651925158) (lf 66527500755045) (lf 1835104) (lf 999900282413105174))))))
set_option maxRecDepth 524288 in
private def p16588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7a639088dd0e45025e04b80e50e4600fc4a884d301aa025c0f487290e06069c024805300a20c2413d82810e3d071620a81c4812f00fc4a8897b0e0e07a44bd84fd007e254426980d509b2012426d857309f2084c11b816702ea025a11bc1e9007e0ac4028810f08b6114c1f98144812f07a44bd84fd042600fc4a884d301aa136402484df0aa6140415880970096014422d845307e605240e881e304c608da27ec0e10dc113660d2870884f713742b0851304f6003c16989750569134e0f4831b0632039c39f41e980a607a418982b9860a1cca0f4c05303d20c1439c41e983d2014c2528051086e0f6401f895105be0adc06a80530a26158426e8049034a0c1438341e980a6039437f4097812e014c182870c83cb12944bc41a1801e050a04bc03f01aa014c02884a5121a10dc1ec83ef012e068407381e5009213742b0851303d2057c39c82b904f60c220f4c05312ed0796029897700a60c644b9409781ce243401f805300a2129421b83ef07b2254406a80e5012e1c9c390872505be0c6426982b6838b07a40f284d8812f1c2c0d08702807f038c01f405b89fa1cda01fc03f12f61b6a01fc45f08a6025c01f81c50ab608b410380e102ae1b8c0a7815303ce039c3228051094a016c10986e70aba09dc31b80b10726166c07b862e8abb1c044b186ea838b07142adc03f012e01440ab855b0e4d112e2bc855d0895071601f809708be114c1168207038919160ab873c838b079c252805b0462191202dc4a70c4100fe04b80e100a6014422f8453094a129c36e855b040e1bdc01f86fb0612003c0b986ef042618841198664807f014402984a7007e1bbc0b9800f06121bea01fc051012e156c37b80e10dba129c109865100a2025c2ad86f7034a039c37e86f901ea00fc37882770de900fe06a804b00b607140ba817902ee1b4c01f86e492f7014c182470b834a067c385497987de10da4bbc3050e551c260d5870892eb0f640a24915863a24524b9c3050e6d25c62a985008dff0c1439146e7894e1b9c49486fe92df06cc21b4963822e258a4b6c0f1013d13b606b84ec92d701cc28b4969822e066228bc0e3013d140e282851689db08dc05985030a5e13b2493c2130092249c059496784ee08424b2c1b30875258e253818302e125860de843c8ae304542b8495f836209724a1c46912852576216890c92b7070c1344959835a05ca4a8c4a712a1255e00b88bc92ab018c0c5803e92a7006445e45098ace14224a8c11d036a05ca4a7c1af02852536249894b895215942bc857689cb012c272494980e6028219dc46906620d8c19d4947835e243a29ac5350749251625284a704da09624a1c4770925149e2bc85269283109421e45678ad2159a28ec5790a3924660748918922f018448b45838b0a160c483493f838224f237cc3190df107ce25284a701de07cc130493d8956110a49dc70711ba1c1249cc6c711ba1b1237cc6fb11ba1be2268c04909a2026249bc05304c122ce00b80328ab7129c252845f08a60394490820304c1136622584a91166156a261c4d9098524d623484d9120d00fe00f803e89a7145c02484d309c524ce26e80489263158428944fd91ba1cba272c01700611346272856109b9071602484e1038a134427e49178192245a497c2bb07e515c60dd81f1028513c62b884f0925b2494495c4af0956129c0cc819d036e24a608b8172924f13ac2b984da924b039425384a5036209c412e492380960742490c4a7094a0394137825c923f017c018491d802a00c248dc5870a9b15e42a64919894e246209bc1b702dd04c60988007026d246603d80bc922f007401f491586321cee39888dd0e75244e025804d04c124460dd890f822a050a486c4ab0875242e13f82c4921300242bac00f025d13662c184d909af15d4254425b864a0e8212cc25b00a2096224dc42b0991048608f812108cd1256237837109350cee19d8523092a135c2b6440588f21014248490788ee130a26ac56709aa14241324905890e11bc104849e9207046c008490188d212522afc55f089513be277851f8ad2147a47fc4a509061322292c5850a4923f603481d091f711bc24d48f9889614a42b4855e91ef129c10b821903ba05b247ac1cf0392015a479c12311e306e40b648ef844e12ea476c1b502d914d62b385690a6923ae23883d1096a0d32474c005001a0aa2473c119022e235a472c21711ae045c471c1b702d92386120821691bf019c01848dd863e0a1c18448db80e6023216dc2db0f2a0b5c3c642db919e1e5c16d878a91b3023400581328437129c110821a91af129c10d48d58096013c1cd48d3844a12ea468c04f00a60412467c2ed05aa1e3a019c06500652336254853f0ad215ea08dc1190236119a465c31f058123261908308918f126c24282c8918b10ec22181b311870ca402b48c181ce0e6a250c485094122fe0718104917b0194018410d80ca0bec0194107821a012c08344a386e6128a45dc46f094522e60288108873b019c01a4399873a014c1cc4507895209942bb85790a0d22de23d8369092922d611484ba916716142ba48b1837205ba29ec5790a7905fe0bf84fb895213ec2ac857c915f1304456c563115716142c148a9810602ea453c46108ae0fe41f988a5837a050a451c46908f61252450c333066a004244fc11d036a052a248c4690921) (ReplayFast.packedGroup 6 0x15b6291856d12011bee23b89008df3022c1a946f787760ee400840d9838e0362378c22109751bbe21980568a13142413340f781fa03dc02b46ed839610fa375c94b12011b9e294856712011b961d9841a8dc70cc41c346e180c2015a36fc005025d1b7613f82f505811b6e01080408473084c11c46d988e204ca36bc02100851b4e071827102151b3621c84ba87d70f941f584668d970f04233401d80d20072364c4b708750a2e1c684ba85130a2c14484668af70694493401d803a15ea363c28505511b1613a84ba8d8710c426346c1836201a413881d08d7f03bc02b46bb8016023235cc27309751ac612e825f04461ac235bc1b303a11ad600e80408d67097c358c1d711ad08fe11f80568c8b03cc3224665804e0aa2328c325059119160df88c283230c94163418f8322063c25d463784fe0aa2310c00f0555168623784ba8b3312dc221458591ce04ba2bec57d04ad160613f82c88aff007c02042c3864e09fc161457d837e131a2bdc0c90081065e00a80408327065c25b81928af313141cf457780c2010a2b9c4a90ad314341334561819e034425d4285850a0a0c23344e580e6139404f455f861a146c2aa44af80e6027a102c01d019212ba0fec1fd08b208122aec46f118d156e01188d88ab3129c4724557804604ba2a9c2ef119d154625388e0894711bc25143cb88d60f2a19fc46d067d0cf6236833c892711a4249449788d2125a19cc46d06710f1e23583c6879311ac1e4453f8ad2157a29cc5690a7d143e2bc85528a1b143c28645378a7214da296c5390a59148e29c85228a3714e428d454b8ab2154228cc5590a3115062ac85408a9316142a545458b0a1512282c5050aad14be2978548800715cc00144a98b0212a22aac57f0951154e2bb84a88a2715f425444cf8af612a2001c4cf0005126e252849a894311bc25043d388e20f4a266c4a50999132625284c8842f129c10b44c7894a131a265c4a509950d3e239834e87a311c41e843d788e20f5a1eac47107a90d56239835486a311cc1a8434d88e60d321a9c47306a51276237849c893f11bc24f421d894e087210cc4a70431085625382148003000449c4501890a23ea27ec28711950e7600c839c821b006c08644f980021b2a27ac0010d9113ce00086c489d7000436144e780021aea271c0010d71138600086b689bf000435a44dd80021aca26dc0010d81136600086cc89a708940ca44d181c6028a01fc0e3007d12be0308040882b039c1d481048703039c1d0431181ce0e7a15cc4b904f109ee492806b80d6000425380e1017a001445e86c684c3129c4ac41f380021afa035c93d00d201ac00086c7123a01a40d78951095e12ac0f9827712a6066c0e841f380d206bc22f845311be001c4a78145040225740f4c0e300ad0796025804f074107160dc84368353006401a406b80d624f2024c4df0091059e00a891e80d71b840b3806b08be114c07182070e1e069e13b820a82eb006446f4167921a01ac06a805300a2129421b83d90df61ce407186db02ce05440ba416783ce01c40d48113027a069c27a406b80d62432087c067038901ae0b3810f064e01aa087c1ad021d01ae0b381ad094e05cc035804f013a07160038030834f14bc2738098833f166411985a082cf1b840b3819f0e0d06860338056833f117c22982070e46129c10986db0df6079c310409d80021b1a01fc03f0139059e00086c7013e00fe00288bc8073006c01c4001927a243400081b3007e059a000c323000200fc25386e1123202f436d8075014e1b620bac70712c61bb20b3c06900ad043e253816f01b3073402b40b380d20412000c001094a00fc05983a0812f018c04b40b380020ca44864097835e015a035c45b08a612940d981a6808b0124270852f0aaa10a2000c90d03421cdc00081bd03660154182870d02a61bea000c045060a0004391892512790116000806b01b200fc25284a706220c8c39181f30e66098436d805d03c601c4268819f008901ae0358305007e129425387230e0e09744a8816f0df6072c0a9870c80d7129c1918096808b24943864001834207140d2806b01b207a425286db0e6601c402e83150092136c26e85730ac213ac27c851309e602cc000843707b2043c39581e50df6079c089813c80031ccc18a804f064e1cac16c8001008a059a035c1e9038a06940d080d9094a1ccc02e8315009213742b0851300d610dc1ec810f0e56079437d81570e71043e18a82d9056d01ae399805d01b20c5402484dd0ac2144c26d857309f213ac01f804f064e1cac16c800102ce0114059806b013d0006087800102260ad44ba86fa808b02fc0ba804500761b5a04bc70712a2025a0f4c1a103d21c8c0df89210e2507ce39181bf03e61c4a11bc1b902e6003c191830883d3084c0e2c1a1094e1c1c4a881b9012d069e1fc843683430c8c182409782e61bec08b814f0dd900fe01f805300ba0ae201fc0e1012e00fc36f88dd09f9016e2718048807f025c01f895101aa014c02880e301ca039c0f481a71276016c02484df0aa6140411b81a111ba1cec36d82130e6e1ac41c084bd038a08e20d0c9511276084c398872f097a1cac11c830903c6068211bc03f00a2014c04b81e512ed069e11b81a5034e1c840f28728846f2544381870503ca136202dc05300a208dc48a805a846f079439783150e59)) (q (ReplayFast.packedGroup 6 0xcc423685270a9a112c3718a23083912fe213847d097d1b9619887068b170cc41d9847708da277c1c985290a5614b429f854b0b16074c3728737120d1b9e37386088d631ac447b4a1b943616ea512c22d03a60852511c163015e074c46b4a2194060c12359c0bb0d65287e50489df0c151ace3598218912b019c44a4a1d877e253a50dc4cf0c2925964b2844292df25bc221455988c6156250cc48d0405256e286895a942f121c50ac37711f5284e1af86848e0f11b43834a1188de25d2507c17b0dc91c0e24184c68a730dcc47d451b83821102267c29708da155426787030a3614e4187817b07952836289854b1411251e3b783f7088222444a34a0b86b61a7a4ccc00f001226620e8c055009e0742504c3b5084e105a503c32300ad281610f81d70476085a0e8c1d113ad280e191843a93330a3c14089989403072c22149ff884a10ea4fec281002127964f28308861b0cb418649fb88b215424fcc24f0916132a4fbc4a703ae1cf24fac2fd00360c02359c0bb0d6527ce23886f0919b0ecc46683c892f30ecc4bc49f191420d341a7828101120042378c4a70de1271e008808d138d276e4f689da93df014c12f49ed88d211ac3094509846614224e1c00b001a270c0b949bf80a2014c4df49eb81d609724cbc99704d127a646380bd01a5279e0b187028a870844374447f88fe08cc26045238a46150a4f2c28f05020f42091c123022e0f4a4dfc9bf02e51b9e23b835b0dce277a074c0e900f602ea4f1c3b713c312141f949df86620e0a2a9c4830d850b6e16d855293bb00c417f49db8e0618024ecc0090265113622684ba93af0c8c21f49d580a2042a2b1c563120110761da84270839274e08b83d48a13142445149d188d211b42fd49cf81c2015a4e6c50f0aca250a248c50f0aca12424e5c1b9088127260dc843c9383120c265470387661c0a4d8c4770dd5125e4a584968ba711dc23d85d293170d641ad85f08af7035c2bd44b3896212ca4c3c065006d0c3614a830c8473069411c46d380d21b4a44ac1af130d224e16f889281bb262c44a409981ba0262472c1b111c9047e08f89b0930301ec4c04551843e154245bc469116d061e0c389c0938b1084182804f0086002418349c19382271402149c785020d4a4e2c007001205b44e1c05506112706026804f02da26fe0078308937b0ca40dc805693770c9436e49b986da0eb24dbc1d703fd26d6122897a8e5b100c094872c8a7b06bc0a444f7880604a40b0c1610e5a14f427b49b38016001409949b183de051a4d7c115028d26b6246820308c60fe24d5c465040515e613b89a0827b0ca407985788227044c09e43cb852e0f2a4d4c389069d269e16c8992912312341db83f285b7224416d489d91ae060c2ac455391221e5c2a9879891232274448419780be065a4d2c3bf002123b608e88ec934710840e849a180d2040c08581d1055f0e2c157499f835e0512469c8d30205267601b8033009e0024160499b86620ce2456c4bf115a24024ccc12f07a9265e29b850a932b07cc25d499393260b94175888e91270b5c449499390f60bc443f4991883e10024c7c50d04c9263611180ba924324840354895912a21f4179887e912b0ba444a498b85a60b7c16e888a913b0b7416f82d911312256172888c9123225417782f11121225644682f3111d224e168878490930ecc1e4476f876e0f4a1fdc76f0ed109ce25d827304210f1e1d883c687ef0fec22a83f6908f11c43904843883e0f423ffc487041212723f7c42309751f1605687c48fb302ac3f7477b8ef61ffc05387d88e5f1cbc423884307b62122397c72f11260f7444a472f87be0f8444e45318e5e14c22c6c2650a1a16323b7c14d0edd1f4e25d838d05511d1e3e9874702ae1f224c4c153029e205236cc3b707f112ce25986d8930f00c40038142930b075c4c1c221042d2606074809e92ff014c027810a92fb0a04184497b891613220d1c121028504f60d1813c92f3144c2a584168e63087c39845f78b26021c2fb40c1807603024bbc48311f525d6253821f097525ce21589638912131a4acc3b3078d254624582450995124623b849088030edc1e8430d88020ec41e3830d0a36150a385c3d307a2009c385438387260e0a277c29b05460042060c0c109de0cf249dc021008d24e6215843a8937122424d49278906127248fc48509391f6e1cd84cc8e9704cc0cd41e78e9602ac0f387cc8e971d2c05587da8db31b640cd491d8a2615041e347078e0e0ce248cc1b5023a051248ac1af121b04540a248eb80d209dc0e848e788fa1302472c06911c3039402b48d980d2233e07380568b070c9c163416b835a060c08b816a8ac7160c2b143cb87660f2a465c94b1145231e0118092915706ec0a1406d80da01c43ce473f804e004239ec3bd0e77123423342b586360f6c15a473981d201ec0524737845a058c10a406380c6010a399c0cd09751cc611d81d704291cbe45584be8e5b0ec41e445458a8a14ea395c38909751ca61c4834c8e4f121c24e4091812a001404841b7836e097a392c5390a9d1c8e20f84428e43107c25d471f88de0abe114842109750a9e1538009055d1c3622d84ba8e170a04154470991f611541e947078a461552382c39307491c0e289854b08351c0623083d307a2009c14182a88dff08b410b46fd853e23aa1c2c3930709) (ReplayFast.packedGroup 6 0x1daa471c2110c15232e0aa815f0ec908fe1c584ba847b08f411f45c386c619c22dfc5c306be16fa460c30113ea00c245bc21103f922be026804b04bd228e1d6839501ed105e1d984168e6b12341fa44d589aa228a304c20b0939158e12884330991157e1ca84cc8aa709442a98214815f02bc2af44ed80de13b205ac3bd134902be05a80af0c11124623b8562816b1cd445780b5092122be39a85cd08d6232a3fcc35b0b851cd605786048a4710cc07d80568797148c1e540af815e17fa1c1c37712ed0cb61058926815f02bc1c1832d073218541c987f901261cd21c1c32d08d6088c1c186068ff3088c1c146e5814e1fe2298c531074910661d9841889ef04ec27b43e382760f8a196c32d0abf02bc300432d8dca11ac2f4832d052a157a372c0af0dca25dc1b885f48dcb25dc1ab86e5052e180244dc443110f05d417f47db85120b2239dc46b11991cde0de81a28dc70f44358c027025d149625385248b0b22bc480453f80aa06e43ed43af88d226c2057c0af0446129c29f80c7075d12a64ad84a88a530ddc45d451f8a52147c4cd45758aee0084069454f804e15d4154452b91da07c410a41b781ca235c0db82168987002c0078336875f1ac420f84c307a6009c2c240af8c0a17fc2a785f504460d6c20f80af0a5214ac28f854b13360a4442183af13fe105a057c41f0dc602bc26182910dc91c8614888428dff10c421d46f1883e1dba376c41f07ad15de2bb80d28dcf001c00782a88d8710c41cd46b388e20edc39d467f880e19fa34cc35b142519fe208867e8d071a641b286828d63118c1dd85b68c1b17c430683590bf51a160ee82148c3318644c583690d2d18663488a130d45184623b847b08f21922305c09f03f918262b386048b6b11ec2e6458d86fa0d322c5c3930c0d159e1b485fe892f11a424b455983ba085a2a6c329118102d611183fd016e02d21b5c36b0d0902d611183fd0a9a02d404f41dd83ba077c008455593f6135a2a9c1b9099115360eb824f091615341034525842a23cc23344d78482132a1c3c4d70a4a0e1a2a7c38d044611c425387208a7f107c2d0451388ae0d0447d44c387a215641eb447f87f20fd420dc32705810e1623f82330b190e0e26b85250a26152c1c98385070602bc22484470836130c0b1854e8a77046c09743fd83ae093c10b430f83ae093c10a430d85020c1a146c4210de1024e04983fd051a0e241b783ac851b0c1414684b514050a3604983fd060a0c1c1468281069a0dc41918509051e23744f085530c020c342ff8393061e17bc14a853e8a4306bc21e43fd87fa181228cc48d077e119a225c3930d450ff6049830506460ff436184cd08b211d41168241060e0024006800f060a112c28c838d13e2146e1ab85b28a330c8c02984690176155436485b6889711cc253844b071a088c25d841f0c01112e140828f001a0c8c02980bb0896108410d89d702c6060c1ea89da889711a428d844b0bc10ff6183828f051a0024006800f060a0c8c02a88dd0126162c10f84bf08da16d40b6873107fa0e344f883570a3212463038469081a124228cc6090c2a173c1c988b7061e159c290861087fb0c1402a8307001e0c8c236816d0e6212fc10f828f001a014c46e80bb11ee0ff411686b10a7614643058393126914ee2dd861907fe14ea358c6150a3218422c5c30705020a34007830500a601540498473094e162c4bf83048d5310841e8460f80a6013c084454d91da08521fec5b708b20ff42a688ed037608622dbc8d711c6085a2dac38901fe271a290c54d08b214822d9c4690dd5162e1c4852d06a6030c11184bb084205b435845899066054c3bb458788f21aa22aac9e70435153e11682188a5b014c29645498a6a240229dc46902522332296c04f0205149e01d85b48a430e4c2948589070a241c05786fe8a37107c4cc4519884e282448d88e68a13107c21d44cf88de129c0eb848708cd1306260816c897f107c182830706461bb44cc446d88421bb2225c51b0a0d107621d89a308810cee0eb821c8127024c2fa430f9412246c25f41d1883e2882049c093060a0c8c36184cd08b20904183800f060a0154236830f02da155429681d1096e235c05786e2861f0c8c0e9c4210875024e510852701260c1418388dd051e0c8c4f0842100aa003c0b68421083e12d41d68357061e12dc2674093944212dc210830506460c1c02a800f02da12d429389c5083e1464258828d001a014c04980ff017623dc138844081270eb41ab833b07660024006846d0d66133c19889f70896024c12f847701a6085405781d311f21b8a19dc61308ee107430889f70b9e14242f080ff0bee0cea28cc3ad06ae0c3e30a85bb052e0cc419c85210a8214642a583cb141e0c3a293ca21060e0a3c182832311ba15244f0842100aa003c0b68009083e0a0402784b70a9e2774293853b083a103c2f744cf883a16dc26786108a9f0c1c1478305064623744f08009083e0a0402789dd0619152651084b70842107c2a48a1a8a9b050c1fe45498a92153426785b88a9b133c2c585b28a931b9c309453f865a221a260c3bb13a51076198846d076a109c23e8a09083a153c2c3853f144a130229dc30d0a4e152429d829712b115262928549143d149e30485ed0c220e4c196842711350c3630786150c320c342f9444b8b72133c309441d876a))) (q (q (ReplayFast.packedGroup 6 0x24724b7c46f0c09256e1f6843a91f310bc21e4481891a081a1f1c48107c520a6477853d0879155607380e10aa9067601e819c904f11cc114828a902f06ec0d1481588e61d860ff820301de23e404f46d7848209e2310c0070c410fee215850887db0ca41f6414f88e2158421186d68087010c1fd87608087010c0a9814f102d010e40981591051005600a8042901f246c140806a8cf700941a64657871a0d4a319c67b0cae08d431941b9837205ca0eac481027607520a6c80f103e214c0a68838901f203c0ad8151104d203e40a8155101d24fe1bf84ca926b0dbc47d492d8252184a2d4c5cf025216a229dc0190a7524ae0a4814503ee0482327c0050c9d04d60138011053a04d2327c00d055506d6007800d0c9d047608e81b502850c7e032810a850f0c7c14382c892470a0446444d38842134a477c1bd0291152e21583f2826b009c09a4541804e11fc1f0c13f025d0f261c489b8876711a44e64163876615042a58163079101ee2ac807b002108de1f083dd10cd024e049823690cb21d443283df106922d611688e28a93088c10b453585a6222220cc38d11dd101614f884286cb0d9429a840483d70d6c2a441d583aa08bc0f541638832049c0b181949047107c3bcc29f080108e61f7869c81af035c11c473388461de20f3c0a703cd1bbe11387328dc70064481469988d6143a047c02511d2023a2a9c3bd0581086626481b90aa6086404080ba8cdb04041bf44ed88621bba1f6c1b311b10dfe124824700ad03764b7843a80bf03743c389350f31010e02f8042847f0ee414e83d0834b109c336419b87da119a052c48d07f1018e0cd823f13220a740d2822900c6107c23888b50dc6069420f823f0ede04ac0cd8991054a0a741c680a500c60dfc1a5835e86ff08a406980e102160734220837f033108fe37181a504520294031841f08e2208c34c812d042213b411f803303e513b60d2806304521b8c41186990256066c096838d09d922d611f892d10970c1c0354823904602940d282290336107c031838d053a1de415286e300220224069807b0422212c02a81c703320714220484b93d605140fe4823814a066c106817903e60e34238841f116a06923bcc3bb02560f4a371c19b071a212a33ec12302e50dfe21781728337069420f819b0ede04b41db80a508e21c2c1148033042207cc11f837f0c3221aa0cdc0a5042206941148063083e11c40cd867d104604b401989948dbf01344ea467d9096066e05281a500c60e2c0cd867d025608a420f897f0dbe071c371467d8452208a0cdc1a507160dfc052821100c6107c0cd812d0066110c48a8619106a1de40ab8874833708a40cd8169071625fc371464b8c9619f242bc30500d5208e20f88229097069420f89f29047196c404c3bb022d1f5e00880b70ab11b8e21b843a8dbf06644e481728d33107c0cd819d07aa071c1dd81728cc3208c3cc814f1089196e0cd819d038e05ca28fc51f13bd18361b1867e8b7f129c111823e89cf0394456810a89bf1dac22044dd803200ca1cec4110be5098e20f8262834b069439142639322153c3b741a5814a107c0bdc96511f905e600d803282e30144491416b8ed61ada08bc41f07a5029607f80a508e2107c113838d097603ec07a8037022e24fc2734117883e0724492806b140e10ea052c22700c6107c238817b014a25d425d8117039624ac0cc806b137e270c4f4411786fe05ac4a984f909ce13742df817909c6045c0b8416b873a256a052c0a5083e2802052c41f088619840bd8953018e033407a80bf04ee09c40b58263014905ae2df860d0d32196c26f40a586b205ac1bf80a503c6069208cc46302321b8a0d2c80910961f5c0d288568cc3107c50080ae8cb711a409381c102ca05fa26fc65b0cc10d6600586de82fb009c1e8417b844e018c20f847113120d644ba84bb01f60dfc01b84f909ba137c2df817d02f6139c27181c902dd0d6606680f501f6107c3b789d1134a0d6430689cd0d3219fa4d2c41f133200dc1bf876f0a120f4c1eb8443077623a4138869d0c16029605287fd8ffa1de405387d69333107c4c5c2770885196e1ad865a9313072c0ce46758cea16e24adc61909f1246e184806a8b1b0e342c644ed914216320d2c1a509d9241e0dd814480c7241c031841f1236007c09783bb07a113b610984ec8cd706fc21b464b8cd608bc32542678462099a483c063083e241c1eb493585a21e3248dc0630dd9241e0c584428c6b12343e984668c5318a431a475f84621872344c6890ebe2624407436b86d20daa32dc3650cb523e610188f780fe119a456c04d0096097233ac1650bb5018e010867500c61c8a375c2d705e21dd2308c4690c221baa3e9c1d90fa51dae026804f086d16fe2df860c8d131a243b547d383b6004233ac67503161c8a356c43708811a760de81448b0b11dc2c245eb8b1617aa32cc477115918d632c82350c6919d601086748d1f03bc12e468982b205343b246758452107c23883d308b60ee43e945c38b8619d2341c77d10a6054c41c435f871a22840088089069d0d661ac835f0d05187e1ad861e86b31a3c34e83590d590d7e1af835b0d111dae41389890ed5193e0f082848c5b193c11a862c8c5308cc1188628827b04f407881fc80f3121c479407780ee01e423348f383b607fa473c0e504b9232e465882702ae) (ReplayFast.packedGroup 6 0x1712392c959082f1c9420b479f81e6258c12c479d896210ea3cdc58b0bfd0c6e1c48336856f0c6c15b478d844208522d1c36d07120d522cdc8010f760c2c401450581ce0eb200fc01f02650876282821c833f067c2cd85a28ec70904351c21f04291a1e40d8151105916ee09485ba86c718ec1b186428cdb13241f684ca898b19b4262459f8846167c39984ee86cf0dac34383670d451d5e22c846307e91d2625b86f10312110a3a3c0530205197e3af865e8bdf101c20885ee8b4b03942be459f8b3e0f422cbc5970bf9167e37b812d07ad067e0cf859b8b3e169411a859a8baf021c2eb46918b2a021c2fd459f846208bc2cf462f8c9e0d4a314c2110d21189631286288a630b5c4ea424780a2091a227c44f0a61134e0e584d28a33108428c425189562574182827b0879086612882188447088c3eb453f8842196a0f3c02b03cd091e123853e8b0f11dc2c34519844a262225ec1d90a310c6610f855885bb008c48140df88ae26aa022c0df097a011216ac41f085a0af44a342cf863218bc16e82d5059e1e1218cc3190e8e0ba4170878a8e8f21ec177878086330c6443e453188aa118c22d85308e83022c04480b4837706ec0a44721865e118439083388e7f1084413472b828a24541dd83d28e33073c3914715923e09bc24d4711885626d236bc4210396194c4c446d5890a278c36c876f037a243a2c0c3030b020c02368c13f02490ec61d883e28d9f11c43f744fb88e61caa18cc31911190cee112833a8297052c44f8214830300ec27d81808d63256c221469780d2042a348c201040606ec0fb414b8376052a338c36f117519be23d866988d22532333c21f0dad195615883f48ca704c4099842112d1192e23181db03b213bc421464985120b022f3c2970bcd048e20f81228afb15f42654633845e08d433746318046007c0694579838a19ac10a407580ea02ea298c289058914be28881068a2b0e4c298428f851e0c1a288c4211401084e42d884d0426202a282c98d0429140e210844286d30034004808c86bb0d741b183690d2113a60de8a0686430c8446744c5896e09e21aec6a306ba1a5a214c7fb0faa029c3bb43f18ffa0fc43e380ad0ead0fc605580a90e910f1622b846504010cee0e58278863318bc172878c862f260410042fb853e0d44230884285f3115422b86fc856b05d422142b381e60e7a145c223094e11cc14542b188c611540ff428593020cea0dfc1bf11c109f617d835e8473045448a81310d622642049c115012501261ad8670800718cc3d287b700061d0402486d10d9e055c3d087a7035e15e20fbc121028907d600d803083370c8c0d981a082bf13140f240818102020c0aec3e907e2119a06bc3e7033503564c188ed0439026618b81ab1265016e0d082fe8093016c02487a102ae1eda036c4b50885016e0018740809301243cd804b00a2016c3a08031000e19240a1405b80921e6c02887a700b607d4487404980a203540f180030e82012401687b900b603840738115121a01b43da823907b21eb404c831909d2140c15b40d5809601440a18007022a00c43a0805b82ba1e7a024c7b702ae1e84024805d0f61012607287a90356039c3da84bd063a03843ce80d500a2012402d89710a0a10a41ec81491232078c06b87a282b701a40f4400382b61eb43db89530f3e000c3d8415b82be1edc03287a712a600dc3cf82f902b61e9444a827703ee23ec108415f8f4218c40a887b682bb05743db411180fa23da049c2850e7d004e07289a0800705740ad87410f4a1e9c15887b3021a1eac0ba879f0026057c1f681b304fa192c18986d10d9e09dc4d080e101c61e743cd80710566144400181110f5e024c3d1415f85621ecc08687ab04fa192c3dc815f07b60ad43d2851502ea14bc1e28413091e259c3d342b180ca0ac41ab865305fa00da329c01b1179192e16c82d5059a1d043d9810d0f5519260fa87a68c671edc0afc15f02b61d04318c9530f3d10fe276843e8c5f18bc3c382d9110918be16682d30f2918b63198669045e1922314c6470cf208bc33346258c4a18c411a86548c4b08cc11886248c4f18cc11982310c4d188e314864a8c3f18b411886230466187a316c62d06b618bc11a86528b5f08843a3458f8b1e021c2d746bd8fd20c2c3d744b3839612cc35e846f039608440e5896f0e3204340b386d50e220c2c38a475d864e08e41f7800f059112ce259846f039608440ae871a89671d740e586d5101a1d743b181830966072c3e4830b0e2311bc38846d588de084436a480d83962032388c2110e21203623782110e291f262388473004e0ab23b1c1cb0a851d760e5818b0a8711bc2a1475b864e0b2235ec46f04221af2259c00f001212ca3a3c21b01d60852341c8cb0d05165e04385968c4708c411986228e8b1d1c3a2875102a61f3a3a2c7c902aa1d12021c0430ec620343ad80430ec620343ae475f84661d7a3b1c04302b605740a887628eb705543ad4997932e0e924eac2d9059a1e2201cc0670071274e0338036939b11a4283454b88c2115c2a549c986da26a23e4c15702be1f224bcc46b12f1271e22c846307e5264e16f8992901b055c0af815d10190f163cf83c50f5527164d1843a9387125415649bf884216824dcc4a5097526c61d684b5087526962fa835d0bfd25be239896f132b0d8c2fa49758762)) (q (ReplayFast.packedGroup 6 0xbe2f680290e2204940af802f03420bf211dc44103cb03e447a4137891e0d7433c402f805200bc388848d054e04940af813703ca23040d0c2bd0ff219e209bc28f026e26c20afc0290e221ca209bc42f01f21eca092c48f005e0d7401487110cf1035611286d6805f0354014802f0e22123409283890222141415583a104b610b41f9412580521c441cc40d5824a14d4017836b005e0352092c02f02230d5c06ac0290e220ebc205402f80521c4401780d50b460e6206ac02f00521c44288813101aa0e6406fc10104e2191422040d5924601ac1cc80df08c2272204dc48d03fe08040a0809b00ad00be014848d0a2204c401781110476090c06a828f026e23d422184b5069e005c23286d11141044601780290a2204c41e4848d01aa0a3c182806b01be0d4417e83550f46119425a84430876073c3ae88bf040d037e246829905421f4c37c813f0e6a049410388b113022812017c029091a1184017824301aa0a3c1a784b501bd00be23083c912e604441a8835306ae12d4303843b084a00ba088c46308c200a424682a1016a0a3c06a881b069e081c25a809b01bf23d422140d586ae25cc33c402f8cb20e4c017409789360e0402a842d083900be206869e805300a4215802f085a0e02017c5ed02be00a4215842f085a123406a809701be04fc1f381f901ca11cc12e8057094e119c45082a1005e0bfa06fc0970bda057c2478029085a10bc06a822d08561a9c2128211014a26b423080ef0d7e027c03981a106020d3c033806c812f12342f6815f091e00a4216842f01aa08b421586a7084a084415d875d07ca044445686bf0406037c3e9809703430d5c48085850ade15a432f4111894e075c40a40d5891a17b40af848f005210b432a821103420f9c23980d508ba0ccc1e2839f0221035624685ed02be123c014842d0342084406a875d07ce10ac21282650402117c1888357104d0cae06c8502862311cc17e89f5053218d2132c47303f6035c256880f03e613941a941a1891e084424681fd11e61e7204bc2a1077a0c0a014c15f08e609440148441012e03cc0d889a0812f123c2f6815f042200a4246849b0656025c1f9881b06da0e6204bc5ed02be126c01482bd0fde0e62014c80b091e17b40af89730d4e0844246851b045a16dc2208655038200a41f9881b06ae24042b7850d04ca1e6c2484029891e11042f6815f042216dc0fc813f0282094423982bb07d2057437c83110542068406c8097060604c41a180288b6f12341fa8757077e080c4c080ef0d9211044af80d90b6d146e24785ed12e61a9c108848d06561a4c1f9851b10351a4e24782110656050422083110d251be623988a10c69005e1508303002e0d52349c48d0bda057c247821104a20cac15d83e912e6050422086a708e6068408882010fa60a8428d83028cab25cc3f743bd802e0d421cfc10701c61be4100432b891a1952188c04b13890a3e21682bd06220a3c1f94311885a0af419542b385661034349426584ca197a159c40d1415057e2f6848d091e057c159842d057a1fa41f9837910350ace406815f073e0acc0fc849b06210ace0af848f073e20340a083bd056610ac46c8440877b123424d83bc873f20340af848f073e03cc1cd439f89360e7c07888b6904f19ec2f0858504621034331481b87d20f9c18089f511be11023cec0e311c5092e125879c901b25cc0af848f06ba200e1bc82110f3621ca3cec24d00ad0c6e258844282e312b415d83eb00fe0c6a0afc5ed02e210ac0af875d0f3a0ea418089f503ca00c23cec5ed02e2057c3ae842b0f3a0eac400c80111811e761d6872986ae19e2353c4770cf519e640186fb0cf503560eb80d482bf05c4215842f091e08440af81d703b6239c28b81fc82bf123c1088171085e10b42158425091a07fc10186bf02be08b440083570b0a19ea32fc40d0cf105c621d8421088205c43ce82510cbe05044d045e1881a178233dc40d0d4d197e247821108821e74128848d07ea0ac432f8012877b084410080f107410aae1c48461077a19ec1558728862f075c4db80d5862e03522a9c3f707ea0c942a9401f832a007c0cc480b80aa1076027841c900711a44a545ed881a10442f6467b8cf60d3a400c06900da0eb23fec2dd06a51fe64ca87ef87020f223f4c42d0be70af41fb440b8be6102c30a475f92a20ca44da46f9871a11943e982a10df11a6604482dc8cbf12340d881b30ca919364c082068c7304fc05246338486015a315c6990ac908be117862b045e18cc326422f8cbe08bc3af86388faf075c07880ed01aa081a074c0e9040d1f46235891c8afb0e6c2be462f915202ec03a862e8a4726d42188522883311cc20c47c98e7e02ba3e3c04d11711f063e08871061621823ddc2710cd91d0e3c1879106161d0a365c1b503c21b2a3dcc39709951ede265854d09911ed614887a28a4703d4291455f839e072407c84ed0abe015a345c2410d16135a3d9c10100ad1ec61c588a28f5f108449c468b8d861322340c681052e1a2a3d6c0e10186040a009c27100251cd609f87348223044404f47ab844a1b3a3d4c473071226e2372c6e50fa11e9e21188268f4b08a40ca453587120eb2298c5310f2e14d4447473788c6116422f846507f21cdc4e34531934e14c43c747a3871a0d5237ec45508ae0dc437e47a1877604541e945c58ff2) (ReplayFast.packedGroup 6 0xd8c2e182390cf5070e0118254826f04dc0c080af0046070c12bc42b09361e7c12b81b10881070e09b8181015e0c3401180490b8a070c4e6861f0c0d0c361d78606826f008c014831d026e107c1868180863b129424489390856126c12484b1088223d415e87e90a96205a188c6c10881011618e80448557008c2068624853b0af41cd418184c61bc409385b1083e1644234844303820602147c023081a16f2132c131004610342d4859d00761ef2131c40d0c010976011840d0b9d0956206864684a711ec3204243851e065211cc2330ae508b603181068317062c22041ff9326224c3c082e30f1507ee375877705be218a02dc091000500a620885e88047016c011802903f60a7c20f83fb08761bb411f875b113506fe23c860281e31d6c32884c680ff01fc100408d876e1b6413f847e80b7008c014841f087610c40ff805b011a03c409ec8e5088503c623884a509160f34325846702e20fec26580f100fe25b2078c90d040d02360ff805b004e00a4011841f087610c424586e7025e02342658255065502360ff805b004e008c01486e7025e107c21d8431011a096c195408d8046016c01481ff07f60234373841f070203c4361843a81e300a420f843b091e084409e405b804600a420f843b086205c41fd848b094a11c4247884308c60eec3ed838103f603c40df825500b6110a0dfc1bf108502360b883fb048a08b4046890913320cea116c999067d07fe011817100520fec20f848f022e118c1dd83810dfe03c40df825500ae01a422140f182e2122c38c824512a2015c078820683f7008c01483fb0bdd06fe108833e82e3094c219897a80bf0a7402f408f80aa0b2202fc3b7054a1be2011c029083e05c406e80230052107c02f808f08e2167c0028443039a00c42478511042207cc157852c82e300a420f805f0886023c0e685110b3e10ec325848f05aa08440df809a811f00a420f8965088623f4014841f0046017c21d808f03520ca4193880106ae0d3a077c41f08860014151888704c9023e38c841f0876110c32584710802123437882d5024a0a6c121891b04721b6424081ff02e21ae202fc0230052107c247806300be0e2411f81a50fa6023c39988a10a22110c21d81cd006a08443a381f309f61acc34e841f01b2062407783d2811f008c014841f12ca110c02f88fd083e10ec221838908e20a8404781a90646027436241a9883e03720d2c005054a0aac11f847107a2118422d84550ff9023e20f823f091a264437883b70a81017e247802900c6008c131808f073a19fc23b805f052207ea02fc2630052107c0118443039a09740d4812d087607042478063011e0e7428887330702069419382110c1a00a41e8848f056208b41bd805e84bb008c014841f08761094131848f00c6023c1ce85110e660e041eb88e901ba014c30688b50b0907ee3068310834b107c1e884550dee19ac10888f280bf161437d805f0ade263c0d240ef856203bc12e408f8052107c3808991076e023c046870b0e4600a44c8827f112210b437889530312239424686d900d61acc36781ef03f60eac1f842638052098c306834e8603022432b416d82da06b44e5407389de1bdc1e8402380e600a420f847100460c041c9829f080a08fc230845b08aa1a6432b41f983f22302180c301091e00a4039841f07ae0a7c1ad83991006107c1eb829f0e320de406e843b04070c9c4604023860201cc014841f091e0e4c14f8405047e1bb4230845b08aa0eec101802306a20d5c3038381073e0844158822d13fe16121cfc39300e600a414f840508c2107c2478301047e1bb422d845504061c6445f42038c9611c4101862887270c041ad834e8703051434e852086d71b8c27782fe84cb107c1eb880909dd080e325841f04ca080c136872286b70ce41ad84070d410cfe1dd81450561099e480856f0a1a181c2ef82670bb10cd648085650a3a0cfc19a4355809a01021a7c5870b650ce62038694866b0ebc2fe4311866215b419c4301805201cc20f8401091a1bc44a983b71046192c238848f06020c4410881f30d661d841bc809300ef01dc03f83f08623107c186c2d50e3203d40924301820e00a4039841f05aa192c38c81250486144420f84010e320a8c378812f0f4222fc24042bb891a10bc0a083f48093012433941f98eb610ea046c41f108619941e9407383f217ba011c073011a008c155428f8afe0662132c2651086009c3e9828f040d099620f846304c90976231825c85570f5c1e982a9854a1bda08cc46302310a8626e817907ad0a3e20f87a10d3a11b409742658776081c34e89150879097622a8202823304641e94203840608043d0890683f3123c0148063020e26443788027076e123420f81f9047e11fc09f89530df20c3404e41f993221bc4013848d083e0aa438083750c3209fc36c895309f21acc0fc81ef0676046212dc48b04aa1ee20afc3ff0bc505762938592802b24ec00a83028223101c33b402f881a00ba014c02901bf103420386a4805f101c357402981be00a40af802f01fe024206fc02902be05740d0811101be14d20d0c0df07910576014815f01fe1234014802f02be1c440ae81110a6a0aac1c0842d064a0fca0aec369071211cc1b683c9002e040446d88c9011a1f4c460848100d60cd40ae415f80521c4435385670b65049647a88f900ad)))) (q (q (q (ReplayFast.packedGroup 6 0xc64388828b0cd10c6617d866f0b9d0c461ab87b482bb181c00a83110632250c2b582250842072c0ae431985f61802188c311063a0c6401185bb08d2233218ec2fb0c2a0c66188802307650c4600a83b3091e0c442dd820f103d0c461d982fb0c290956113825485f71bc417d430d91aa26f2180c1d70c9a085a06cc0d90e450bee00a81bf0cd10bce09f820682c711840b1865684f712fc13d42ef81ce1b82176c4710e1a0f4a174c8f312da07f2111c2a30536088a123c24702dd0b8624782e085cf16d433442e1841e1a22058c0b10b2103a607489828567071417f85e8855f10d42f9429d8c6215da0c0c421030103ce244896309920fcc079829c83ab143c27f81d4855700ec2e3425784ae1a02147c48b040225b4265428b88f21a9213ec1c11281099e235897481d70854075825e84cb08ec3a180a70b3503ae10a80eb11ad098e2c1843a84bb01544f74257852a0a4c34d4253873221cc11ec44b0d5500be3f6802f0f3108e616d863703f308e40fc82f305ce0bb43c2423b8d7a1f7a11cc1f904720ba4170879684731e24177888883f307e411c82e305ca1e6211cc79505d622620fdc1fb0ec9086641a80ab0fe507fe0ff83dd07be21a20ffc82f07b620ea0fdc82f05b220ca0fcc88b110a0bc43c3415383f2054c37241f98f9a029c3fa41e589fa02720efc04d00a204120e9c417109107160ff8530838713d427582cd09e506860d081c305e20b8c3b941c38efa0b9443041b983f61df443882d910cd06be02a8936834b21a441d83df10ed0686438877705d6217a05ac73d016a18d20cfc62b092506761da842707c5060606c819d00ad049609285cc82f7005433441638116022437b415d9282058a0a7c1290b59049600a866e822b129439f4111849a1f5a07ec4a70f9103be06683490121037e00d827c81bb014410c40b9835e1caa04bc061029d01262158440805f029c40240298b4a132a00ac029005e00540888262802b01240178015084200a404b86ff04c608fc14f80870592226a04bc0150a2201242108503039a1d1c06e4087853e1bb2024c0150a2200bc21080290ef21ebc2398023091e08340248229071a021c21780b9055609643878096817300bc00a84210516012204bc6cd0842166442780b902aa20aa024c023002a14443d7804904b200bc21080290ef20aac247820d012e0f243cd88588093005411084a7005e108427d852e805f012400a84210052008c2478511041a03bc06f859f0e660014006830701fa015402986ff04be088c017885481fb0124014801501be167c006847101de108424780fd094a0abc195804b06f207e206fc0ef01bd03f609280ef891e008c00a8511041a012401480ef08e2167c16a800d06121c4c157835d01f903be0248087085a10bc07780f7056503be00a80ef0382021c21287af0a22045415585850386135432f4115802a14442478049084203bc25985bf0046021c2168305041a123c07ec37910d503be2818014817304740a181150329021e0e9801480930054024804b009e0caa024c0150092014c2888102809300542108029009224e407e80870b3e001400682c90a22041c1cb803110020bfc1ab8291004603bc48085650a3a266c19c408780920054210893901bd012600a8421005205742cf804903be140c06e815f0de1012600a815d004600a405c859f000a174c2108125132201041488049087610943fc80870b2e0cd2043c585066a067c2eb8087046a172a0aec0150842008c247815d0cf6140c21d81c1084a05ec2e1838506c505ee2c285e1046609720afc0d9030616ba0aec5110029049600a842101b900be203802e809304940e080490c0d0496092842f08810496210867d0e920662024c469024a012430f8506824b174c13340b98b3e00340028733084208940e5846d008206640e281b9024a08f405c831881fb108406c843e805f189c316401788a21cda00ac02f01fa00a400a811101bd005601480fd002a00bc00b815f020d005e1b6838902ba005c45e858082bf00a407e8015005e037c20f840504ae1c6437f8455082a24fa09bc20f0cce1554059402f805e107c221817b002a00bc20f86ff026e03f41ad802301de16ca09bc023091e083c09b415d872a10c418884cc826f04dc2628439047504de0f2844281df11e4129401581fa0054017841f01de04da088c41f071a101414f81a508c20c0437b40ef8876110c07f816a805f03f406f4015805203f409b8015083e10ec06e832701de1c8c20f843b01ba0c9c19183290ed611c40b58801006202741d586c4802b03f4017815d01fa00a4011848f08d20834088867906ae005411c826482bb00a409b867906ae00540af8091081a17dc0ae800282bf0f2435884b702020e241b685050342008c24788c1041e0c9447a8278826f04dc014815f04ae0d5c0c0415f82be03f4017415f826e03f401483af06ae095c06f411182be0442132c265051d095e202829f05f60eec2ab86ec826f04dc0c0c0fd0046184209bc35b01fb00a40118181026e0e3407e848904ae02bc2b1836d1145095e18e825681fb00a40c08137071a0c341e4836d0a0a03f41b688c1057a0e82186c567005204dc411867884ab083c13c4137826e10ac188849a826f060409b802904aa107c16a896501ed09560c081370cf203fc011848f08d2) (ReplayFast.packedGroup 6 0x20aa038c167004901160128167004a011410287ca808b01141438830808b1d9405387f301c6028c022882d00fa145c02c86f30dea0c7403082bd01360fac472844080b30b942f44045804a08143e580ad106a0bd40d3402582ca20b403c802500a601c43b282190dba1efc01280e7106e01c403c87f302ca20b43b28219014e1f2c1a580e5105605dc02c86f30dea20e4022809101960334366407182ca20b403081f4804b01e43f9817702ca20b43df806102ba009441a821901521d943e588b310720b2c17b8071105606c4138825f02061ec434b4071905e016406d8071106e0fb441d81ff013224c415b407180b201140cd8830808b20ec0ff8044804b0594416817700f21fcc3df805900c21bcc37a810d0eca029c3e58025002620ac04a81030d2e1eb405f80cb019a0ea440384bb106e01c418a857b1062209414081ad030a15640b7409582ca20b403c87f3021a1d9405387cb0696009406180ff0129030e0bb80790fe61bcc0308165105a04343b280a70f96004c41587bf00b21bd408280bf01861bbc4038071033e20dc18a857b104a06b40c28362833f016403089bb105e0c4c2bd8825035a0c84418418193820de20aec6f3002607f203cc17702ba01e40cf81fb01c6028c0308839004620c40c081ff07ee1c9c346415d81c6027c002815c80f3067c0bb80e30146018441c8023106206040ff83f70c2e128c3698078833f25ac3e58165105a069c17a82f7033e20d20d3c4fd1061067e0568764830306cc19181e882ef20e40308165105a07d4465416586161efa0aec061006101f603e851680c301843df88311066013c185897d1059053e05687ca827f1e84452410b869e042a060c48506f502ce10780b2807305a40cc4009875a0e2c058813f001200e409385350bf6053c19881be801300e400483ad071614d430985950bf617c41988293029e03042dc812d09ba08e20a7c535075a0e2c3484039807204fc3098535001200e409f85f104ae10942078724827f0eb425a844311f622ec24381a680730eb425a870900120eb425a86f108861bb401c82c305b617c2004c3ad096a110c1d68535071604fc17e88dd029e024405880690606065c01880090aba1a4411d414f864e0bf209fc13f009e080a09fc3ad096a110c1d6838b0a6a02440d98069118209fc17b855d00ae03e4071821107e104e621087a481e312940784133800e1aea095c92d0b7100d61be840506f10006004803500020274004800d001e23744fe81c28003002401a81f3001200d4253800f027e13840008139025500060048035001e04cc09f84e108b6114c25284a7127a2514130809d09b6138c46e8001045e0fe41ef81cb02ca170209fc4ab129e25840a1413988b6114c09c81e507f104ce004803509b104ae30e813b0cb900d625284a7006a013c489885681ef0edc242847f121e01540de82c113c5037e20f82210e66121c1c0830080bf123423884a700be075c36340d588ca115c17940b586ce10141ae4011825a04ac008408b8416121c1084089837a24ac06b81ef002d00f647d84830d59009e00a8125091a00f2010c0270042196a01ec03d033e0c4424b403d81960224045812508e60f0c24780b5068a00f410880d504a212f44fe886c81ab123c1e18125016a0d1401e821108e6022c1c6871d097a1b3409982dd0116037c019403d8112022c23980d5085e10b401e40b5824a0e341e1848f016a0d3422e80f702ba1cfc09840f7871a0d34199845d011611cc108831d027e0d7a05ac089011604942398343016a094425e8741002224bc1a18125016a123c0458251011211cc25e80110e820aec1f982bf01ee163206ac29902b902d62398125011602241a180b50786123c217842d007a035205ac4a701690356108842b085a10bc1c684730786035400782ef02e60e1402588ad030212bc215820108be1b34426881f10a6216c0a785bb02ee08c42d5438581160e34239803103e61b3416ec77d103e056442940d58686022404584730e821f4c0088635027e246c3478a18807b057409882dd05de035448d803d0c650d8e057816e86b71d0432b43518986046a14ec18f05390d3e07280e7138103c614480f086931d140178349015202b43aa81550ea50d260a9876702aa1db2017c02f015202b43ac4193823a14f40c941b7836e260a0abc83f0efe055c43c433f837623bc47f433d890e127a18ec45706390ce6483869d11fd0cd648c8907042901fe03f84668657107c13dc47104f61b12192c48d13221bc4046802707c10aa6227890b07a1058e1548162816702cc13c428f8e0e11243e841d980160764147407980f2182a18ec46108ca1d820dfc3cb037d0c662458318816b075c05a405180a2014c21b4319849e26da16ec2ef05b90bee229844c85df003c4ec42e787860b86288813102b90a662368130837f0a5c19e40b18532049401180b1049e19a424d81be8533049401183b30c0d02c6092802308d219a422385d901620e1a0cfc469033e111448e41db88060ec2009c9250025074e252841883571bf424a409b83b6026a022c1ab0089004e0d8801281bf0a6406f415d82ba00540e9852302490a2e07d84ec83a7074c0ae8519051625443af817105dd0a2e0e981cb0a32065c269811d05c1074e0ae82e7136a109414585b10252074a145c15d05f6)) (q (ReplayFast.packedGroup 6 0xb2c1c1861906ea083c049887481cb153c3304093802a102430b4045883e024c1e8845500ee002403f86ff01ca01142b188fd0885039605787b701ca15f2049c41f07a2115404940e9883e040c1e8845501d1040e00d88df0e4503a6252847107ae0f44230853a80ff122c03f40cf883e1e841fd8380814b00241bc807780ee01fe284843102ca1c8a03bc0770916049422a841f07a61224241848b041a26bc082407780fe0a7c0528455019e107c03b40cf814a1154244800900fe0a7c241847502f617c401a80ce814b107c049c7bb088501fe03f84310126092447a8722812700243db841f00fe264422a8475090610142c1817b0be201dc0048035059d01fe4218455098e13241248009083e2354462407789ba05e41ea40738422008e1db8843091a127401182a302061bc409786f112a607cc011829b05461f4c35983cf020601cc041807704422274281407785360a8c3e9848d08e20edc01181030de2254c0f98891014a050435983cf00e601fc03b842b053e0de40ae88e6804705f42468471076e008c17a84a10de2254c0f9829b05461f4c35980770126007414f89d10022049c16583c307b2078c209854709e216e40aa80e882fb0edc08b818512a6061c0be82fe830f22440c2c8dd10d905f61e7886d064627920b7c00901d900be4d7802e82c30a542f341538936247c0a981f10659054e24189730856154a091c209048a048a099c36f000504a619b847106a20daa091c4830996076419c82e8819324d4045867080d309e42af833b09161224241816f019204141738279072213340d9806908aa10c427689cf0aaa091c013801510ea084c01a8662820b041430b40c98912122c22a8475090605bc301801d020a0b9c064813b0c7a07ac1b2863b080a17a2082c0610c850326030863e814f096c4da89510e6204044de40a1847a1cbc30b409584de041a042c0090bfd0116252838f012900f62fb81290b1d00ee07388c2805f047429e81948007140406488bb120a00bc00181270ab626bc4d980a10c06173409d860104de09dc0b081e70f8a054a001c603120a03240018133028e00f401784d10b9a04ec28c8601008a02143ec881080072414064803d005e134430185cd0c0204ec2018003007601140428123014e1fc201dc905020a05f2001c591000600ec2d881050f9d05862018160805f23ec22a8117117624140c28359014226bc01780c90356107c15a827701220d220c2c02f11f6114c06481ab044a1b3c0bfc009071d02162e686030b6213dc300403d8192241401e8147010a052201ec0c902fe25542bf804d009e00f20bfc8bb02ce09dc0214085800e0d52017c5e90c061024482802d02fe173409d8987010a24140c281470016028401741858ece02a4268875282ff17a4016860308120324482898702fe04cc0a38769027617320bfc02d08121d42064c0c90a02180a091c0ab015a1f0a067c2db121607e2064c3d9120a17344bb8607024620a4067841f0b6203243004123917609bc4bb860711f624142e6813b0246176411a8841107a102420185e90c02002417c89a4824723ec22a8459120a173409d86a30a921ce405b817d0812100c2f486011086048c277417d908a1fdc05480ab0f9e255c3b441779366231a0b7c1bb0a7a09e20b2c8e50cd90006000891a804f159c013816481db122c11083fd049e0c3c4fc80ed061a1322013c995002a19a423c80270c050596004860082bb0eac3d5414f869e0c7a089c1c7086610f2023c04707a104164d7819282070efc31c40f981fe153207bc001109503a6089817e81b71e34068c1830885033e4d7889f09a5032e201873a8193100c39685450339031612781d70a4a22a41fe40398442071c01c40c38a560c0205fc487092902c6280841f13221b5417a827f01ee1dba051c2ab0b4d027e1b886048137076c2a283c68133092c092407d8c2e274403e402982fa0f4a009c1d701d10026009841f08e200241d5844312ca026447e8189051a12ec4dc88e70051026620f800908860eac13d402983a201aa004c41f0d62107c004843a8027004c08b845b083e1c241d58455088611c43628609083e004c384844300d211c408b845b07561b144b285090de200a438f86b6812b08ac423407d941a186a009c72312ce004a014c52d0206096c21b40138a121c8c2388013083e1c8c03e83d3012a1bc422a845b0366107c23888fd0172268414682b101ce00a402840958e46107c13a843b05da01f61d583a70011009e01380b0804b0834012407982561ba2038c12b103d009600e80250c2d016e348805a80df093c0eb821c80c304ec00e405d890a1822023c4550c11011609485b0804b08dc0d2401d9066009400e81670ec90076023805d004a018400e8105075620d435a814e803b011c02e802501ca038c02287f3020e029c15c801d0f95011e030805d00de01140238102808b00940b3804501c61fcc02e876503f6086405387cb01220db42f4404780de017401280f9032e1d940388917008e1f2c00280a7013e1fca038c6f50de60184012805d00de03e40cb818f11a60634344406f804a059c030805d020a038c3f980e5020e00943b280a70f960cec48b405d90621bd401280d10de6033c25d80710eca017406487cb018a201c03780bf008a20bc1898187053a2094344857b0026) (ReplayFast.packedGroup 6 0x540d1404b802a0a22023c0150235010600a84ba80770054233403988d612a2012c1a10bd1008e087899e802b0c6c23789670046005438d402388de11c401184b30255008e25984710262008c13b8542804711c4237813100f10036006848b024900362418604800b090410f803901fe040400284d70992037401d4005807203fc01a80250482029c0808555043e115c22c87630aa201d405d8005001a010418380470d22016c025802300a20ab411d4051894a1eac10782b88097009405140478176002c03a87a9071226a44e484150c5e133421188f0807300d4120821f008e254426b80390aaa0904023821f12a200d405940478482087c023848b062e075c28880c2808f00d4120821f026e03e426480398046095201ac483006a135c00183a9069e1a2a01ac011006a1c5401c81910bd2261c0e28483000611bc2528621054e193c1a081230d9500e62418715124e09bc47f800302460d3c3dd833f06e200e4023895302ee1d1414585f6808f120c3dd834f008d00e6493826f11fe120c38a81230f760cfc1a78039024e011e021806509d900e60018371124e1c54091826f11fe109419f80390c0617342018297013500e62fc85cb0a22100c09d8131102500d64e0826f124d00a60988070804b144402282e0804709dc034401b89960ca4264401180220114004839900361ffc268801b0e460cac011801b00221ffc05880248047008c008801b0e46045c22a80290939008e011801b035600441ac88c70e4624240ba8509064e12b40048003008a04a424c879b0ef5008e00d8723008e107c0048039006a1ffc00880450b9204641508003039211c405883771052008c2f586b902ae0d1c30384c1046a1a8c2ea40478e46006c3ff80350b92072448f814900c2180a01cc00304d609b424e852908aa0bec1a383d0806b00d420f801b0ffe0a840588263037100d600d80110e4600a60e488ea804707cc4a280f68037008c3918011083e006c05c87a1064a100437882a3025d006e0118011083e006c1928401076e00e2012c0450351008e02e801b8e460044284804502d5004600885110012041c012842300360f5c22d87330452025c29f401b8e46073401283b7077204b41e6801b0046277200dc02508b6006c3d383cd0a22002450b8046804b144400481070022108c2888009004a08fc03b87a7060e139c035402588460f4c28882b508e200941058927123e07cc284872312ca01444d040258012108c1e986a9056a14440428471090e285c47d829b0c960d5c39183070382073404e84670216009439085dd04d2142c29b87050bf9009628e85330f360e92011c75b0a11006e004852e80271444008820d024a004c004801b04b2188c11e8858803714440098973014a144410681250e661bc40a381048027004c21186ff01ce0362008c0110226004e00483988023044c11085110846004c1e986a900460094008808d08b21214246801b04fe0b0420d80550882060c075401b841a0fdc216815f09ba1a0a008c0130046009421183d30442144400482a900220494014801b047e00d4068821508b2182201ac20d06ea1864432861680531444008811304ba19ac28440118046004c35481130a22002401480110506133c1164011849a075c21183d3044214440048011006a086c05b8109039a1dac0c58198806b108c06883d28053075c211801301b60f4a012c2210e6600940a381d70669009621180290d52088439980251156047410a868504fe005a012c42300521aa4399805e8047108c00980290d520f4c11084a70e660a6c01280230ab21a142cf81dd01062464359811c8047241c488857100450096012801300121014074402580261aa4012803500730b5424285010dba0fe201ac42304421aa414d80290a22044c0ee859f016e235c0b4873304460b5400480390096093404c820d016a00d412940398a2201cc12f402580261aa414d842300520f4c11080250b3e077405b80d111ad009600986a905361014211802902260884399851100120094031825d115e0b2436d803904be077406780a080c7108c00983d30012144408981d70442018c03d81cd020501ee26f824280c7075c0c184410ed6040a012c6a90536006e211802907a6088434281830e45004e2118463004a1e340688455004a018c2538471076e1184231878d02d2006c0fb80130226021c067807c8037118c1db802500c6144422a83b9094e11c4230878d02d207dc009801b01be1822009c0130249006e28882c50e660024211807b025a0f5c00d82a506ea0b6c2f4407b844201ec103809280c7118c012898308aa044c00480b70b3e058c50a8062804b1444012800912fd009623183b708aa129c23887db004902862bc804b049a02640a580a0804b0edc089822108c615e422a8511084610f40e680b90496026430480248227108c49c842302de044c399814301cb144407240a5935e0292081c2210f8e183c4e78109036e093410b40e988e20e3c1464027802a009c24b4047883e011a067c221094e05fc4df404580fe0fec067804501cb0cb4052c125012708340824045883e01dc0048045090623ec37f871906fe06044b2803b087501160528045083e1bfc1fd80e90b01011603b8093001218641ba8045002a17c2022c04501d2033c03b80e481270fec03f80770012))) (q (q (ReplayFast.packedGroup 6 0x5d41148652805b06ec29e89af012d003e01b80210092261c0078021005a01240378032801f009401081f3005a012401e806f058e003c02a805300961a0a007c1470292003c047401f805e007c01a402f8f0a2224017887a80e301c402d40138026024a000c0010dbd01c6000808a80cf000427340658e3e024a031c93501250176000831e80b714e40494057800223f2028c00112fd012e000805c80930dcc049404791f6024a022c487012500fe2428092806f0004083402d86de024a013c0010bbd009604980270eee1c9c0124027804e00ae3938092804f024c000806512ae00fc4c3895300621f543fd881d000e02a443783730dbe21c40a181510039009600087170056009408386df005a009c428402d8002024c47e805d0e3e038c0668428804b00942688428804f00ac2c48159121e2072012c093004a0dcc459802d0eed0096049886f067a00943ea89490ff602ac4ab8776804b02b40548777007e1fea010c8bb0125005e03c80928023024c05f809306e222ec004c0010415000e23e86028003024c00480810bfe000400183570bea001400886070c020a5c28f40098126000403e80930006000400b809106ee002401680210fc61d344ce87dd00ae1f82010c093005a000c000801701220ddc00480210ea2009c3a74021933a00843f380270fc9008601080670fd5005e0498001000603fc1bb40018a22024c012800306e200dc0bc849904120d0400b8133012a09dc46881df000201140288042808b0d640238134806f024c04480248067242c03a402581261ffc0018371004a22cc019803713a62674003804d009e01141a988a700190116049800306e200944e9806c804b024c0018371008a126401240458126127402284b5131501160498133002e2344049800306e2005c024835306660112024c369008b0c2402c401781ea005a00fc01f00421e2a01dc03b008a009c02b8780807701243c480670f1d00d6447804b0f2d005e049803b0ffe03ec0018371130e126401a805b00c6005c035808308c20fe44f084e900b101ae03f84d880c7024c0018371130e00d427e805980b2018c440801f0f21018e02280270f0501663c9888300b2225a024c059009221fa02dc093007609bc3ff800306e203dc13b809300060dc41c68227130e1ffc00889bf088204c447780428077024c1c68035093a115c1a9800306e222cc0498371004900d6049838d044e00d40e985a11422000c1b887ff130e136403f84fd0dba06bc03540358126000c1a58341071a089c1b8813309561ffc04d8499006a018c21183b7011a01ec2ba80af0076016c03881e080c7024c255838d044e000c1a58371026626fc07e85750c9e03d405e403581260044049800306e21884327809b09321ffc2558341026603f403180348137024c044c00306e2247c485898700eb026c03a808910cd026e03a87748133247c04940978ee220640ac884e8113011443140878a02024a042c0110125002e005826680eb01d401780570eed01d603a877c807b00f43b9804910b900f603380590ee9002607f8085010e144407f8085001217dc014803d026217dc15381611041021e0408096810b04cc049407f89e6015c27a407b890a1b644f183b7002e04fc2558513007501e609980c880eb0124438406f86f6030424e4067859a17a202bc2d70bd1012e16985e880930b642f4404585e217a2017c2df0bd100b601685e88053103c2f4402785c617a2010c2d10bd1007e17585e880370d842f44015800e0082009c0110029003600286ac80170a542f44005800a004c00687ff002205c4025800b125204c400d810680170014009800d0092122c24e800b0ffe0044025814f00860ce408f801500f20aca00dc00500260034245800b084200442528229022a04e403a801e801b006c0028099001a276a00dc00d004e002c210843d084a25e2006c00500fe004a005c005002601fc00580050026122c21086ff02c9002e00580270092027404d80ca8017001400981710ffe23f2002c00508420884024804b01da00bc0724005801a01240058045000a082c24e8029013a100c0134015801e001c4e186208017012c057848b00fe093c4fc897b0222005425b84b90b320214005801b11da01ba00dc1710916093c00d89f90222015c007800700ce25ec02484a506321d6c1598621055a125403d40858916093c0b881d7009205140b68285040d00d60f083c10075004e00980350659004e042801300890216024809d13da028404d8511010a021c0ea80888143009c02480cb0139012602480a1093610ac02580a3048a073c1bf80f3143a0aba051c49b12e624e40d8804b11aa268a050c0a102a6024a050c4890f75012e0258092804f009c3094029804e00a204fc027013d027601386168137009c0954099804e19d204bc0270d21024e01386048113009c2f24087804e176a042c0270ba1020e1ad803a81030dcc001404b92ee0ea402584830996249c137860880971c0c24184cb12ee0dcc2f4804b0102261c0e2408192ee0dcc1b7807c8097120c252841b124e07b4025407d80220a9a020c4210081005600a80c480f700541394079802a03c203bc015011101d600a835080e700543244071802a0202034c01501ad018e00a81b480c300542b0405f802a12f202ec0151341016e00a812080a3) (ReplayFast.packedGroup 4 0x142c5851504fa265a000c0110002007c02280630bfd00061d18037000e01441638987000201ac003800d0e7e015a004c045003d001e0038017001e000400488eb00d9003e0038017000200244758599000e005c000800911d6110c0038017006e004c004808502620004475800f0085004e0b3895700ba0384069400f800e007c0f784ab0012021c00b800111d6014401f8015013e01cc0078341002500560038009002e00044758441000e007c0f784ab07de01a4043808506ae008419782ff05221c1c2fa401380ee1102004c007002e00dc009800900a2005425a80c7027a261200ac017006e004c25380648027001c00b8051000200dc210801300c20c144904013800e00fc0438085002e00dc000805100120014033801304521084221815b10ae010407780150cb6035402f4015802e014418284430002056c4a98264802710841148013101e00540b980610e95005e042803f002e016c4c3802309fa0a9c02c4023807e005c02d8987010a0086153800e803f0024003401d80e2001a007c03b003d001e0158099000e003c00cc0050c0d003e01386030b9a04ec119802d0039001e0078019004200940b3810d000e008c00e87c10d0e054418587bc800f003c00c802f000e051c0a6402f80620134027800c803302140b380190262)) (q (ReplayFast.packedGroup 1 0x2143004001800600a40038005000217e414b801b051d001600180290015000e0018027007216c2001c01d000e0024023801900060d5c01385ff0842) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16588 : (runProg 6 (evenMask 217) (s16588,get4 s16588 0) p16588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4277 u26 26) u43 43) u90 90) u107 107)
  have u67 := (R (R (R (R Z4278 u26 26) u43 43) u90 90) u107 107)
  have u5 := (R (R (R (R Z4279 u26 26) u43 43) u90 90) u107 107)
  have u69 := (R (R (R (R Z4280 u26 26) u43 43) u90 90) u107 107)
  have u12 := (R (R (R (R (R Z4790 u26 26) u43 43) u76 76) u90 90) u107 107)
  have u20 := (R (R (R (R (R Z5079 u26 26) u43 43) u84 84) u90 90) u107 107)
  have u38 := (R (R (R (R (R Z5364 u26 26) u43 43) u90 90) u102 102) u107 107)
  have u45 := (R (R (R (R (R Z5382 u26 26) u43 43) u90 90) u107 107) u109 109)
  have u53 := (R (R (R (R (R Z5386 u26 26) u43 43) u90 90) u107 107) u117 117)
  have u37 := (R u53 (R u45 (R u38 Z1879 38) 45) 53)
  have u46 := (R u62 (R u45 (R u38 Z2356 38) 45) 62)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s16588 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z7266 u37 37),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1390,Z2669,(R (R (R (R Z5384 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u65 Z430 65),(R (R Z7803 u37 37) u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1692 65),(R u57 Z3033 57),Z5670⟩,⟨(R u80 Z804 80),(R (R Z1869 u104 104) u116 116),Z3610,(R Z6456 u28 28)⟩,⟨(R (R Z1102 u30 30) u54 54),(R u45 Z2308 45),Z3879,Z6856⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7544 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1535 126),(R u126 (R u120 Z2813 120) 126),(R (R Z5422 u43 43) u107 107)⟩,⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z1753,(R Z3121 u116 116),(R (R Z5797 u43 43) u107 107)⟩,⟨(R u65 Z853 65),(R u71 Z2018 71),Z3712,Z6576⟩,⟨(R u7 Z1137 7),(R (R Z2453 u107 107) u109 109),Z4966,Z6888⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7603 u116 116),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1583,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z5476 u43 43) u107 107)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z1813 u67 67) u107 107),(R (R Z3233 u61 61) u64 64),Z5996⟩,⟨Z961,Z2164,Z3780,Z6713⟩,⟨Z1182,(R Z2556 u117 117),Z5253,(R (R Z6999 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z7746 u28 28) u116 116),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,Z1605,(R u121 Z2961 121),Z5544⟩,⟨(R u80 (R u71 Z733 71) 80),Z1829,Z3388,(R Z6272 u37 37)⟩,⟨(R (R u20 Z994 20) u28 28),(R u12 Z2257 12),Z3854,(R Z6804 u116 116)⟩,⟨(R Z1282 u90 90),Z2632,(R (R Z5346 u26 26) u90 90),(R Z7147 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7358 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1427,(R u20 Z2676 20),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z473,(R (R Z7810 u104 104) u116 116),Z473,Z473⟩,(R u65 Z1700 65),(R u121 Z3055 121),Z5692⟩,⟨(R u80 Z808 80),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3616,Z6492⟩,⟨Z1113,(R u126 Z2386 126),Z3883,(R Z6861 u116 116)⟩⟩,⟨⟨⟨Z87,(R Z7586 u116 116),Z87,Z87⟩,(R u126 Z1546 126),(R Z2850 u56 56),Z5429⟩,⟨(R u12 Z550 12),(R Z1760 u102 102),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5810 u43 43) u107 107)⟩,⟨(R u20 Z877 20),(R u71 Z2023 71),Z3737,Z6600⟩,⟨(R u7 Z1146 7),(R u80 Z2487 80),(R (R Z5193 u26 26) u90 90),Z6892⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7631,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1589,(R u57 Z2945 57),Z5502⟩,⟨(R u80 Z689 80),(R (R Z1817 u67 67) u107 107),(R Z3259 u128 128),(R Z6012 u104 104)⟩,⟨(R (R Z968 u67 67) u84 84),Z2175,Z3799,(R Z6738 u28 28)⟩,⟨(R u120 Z1217 120),(R Z2582 u54 54),(R (R Z5315 u26 26) u90 90),Z7096⟩⟩,⟨⟨⟨(R u80 (R u71 Z368 71) 80),(R Z7753 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u62 (R u57 Z2966 57) 62),Z5580⟩,⟨(R u71 Z742 71),Z1833,Z3430,(R Z6362 u28 28)⟩,⟨Z1051,(R u12 Z2261 12),Z3861,(R Z6816 u116 116)⟩,⟨Z1360,Z2655,(R (R (R (R Z5354 u26 26) u43 43) u90 90) u107 107),(R (R Z7158 u37 37) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7497,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u20 Z2686 20),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7828 u116 116),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1712,(R Z3092 u64 64),(R (R Z5754 u43 43) u107 107)⟩,⟨(R u1 Z817 1),Z1977,Z3644,(R Z6538 u28 28)⟩,⟨Z1121,Z2401,(R (R (R (R Z4943 u26 26) u43 43) u90 90) u107 107),(R (R Z6869 u37 37) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z7591 u28 28) u37 37),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1557,(R u120 Z2859 120),Z5437⟩,⟨(R u45 Z609 45),Z1765,(R u126 Z3204 126),(R Z5930 u37 37)⟩,⟨(R (R Z912 u84 84) u90 90),(R u57 (R u45 Z2089 45) 57),Z3758,Z6652⟩,⟨(R u71 Z1163 71),(R u57 Z2509 57),(R (R (R (R Z5199 u26 26) u43 43) u90 90) u107 107),(R Z6896 u104 104)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z7692 u28 28) u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1594,(R u121 Z2953 121),(R (R Z5512 u43 43) u107 107)⟩,⟨(R u80 Z693 80),Z1821,Z3326,Z6032⟩,⟨(R u20 Z974 20),Z2186,Z3806,(R Z6746 u116 116)⟩,⟨(R Z1229 u84 84),(R Z2607 u116 116),(R (R Z5325 u26 26) u90 90),Z7124⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u80 Z1640 80),(R u126 (R u121 Z2996 121) 126),(R (R Z5608 u43 43) u107 107)⟩,⟨(R u71 Z749 71),Z1837,Z3498,Z6408⟩,⟨(R (R Z1074 u69 69) u117 117),Z2282,Z3866,(R Z6839 u28 28)⟩,⟨Z1372,Z2659,(R (R Z5361 u26 26) u90 90),Z7211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7522 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1497,(R (R (R u53 Z2741 53) u54 54) u61 61),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z7844 u104 104) u116 116),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,Z1740,Z3107,Z5773⟩,⟨(R u65 Z845 65),(R u7 Z1995 7),Z3675,(R Z6554 u28 28)⟩,⟨Z1126,(R (R Z2448 u107 107) u109 109),Z4952,(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z7595 u28 28) u116 116),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,Z1579,(R u120 Z2908 120),Z5453⟩,⟨Z637,(R (R Z1791 u3 3) u43 43),(R u126 Z3209 126),Z5984⟩,⟨Z917,(R Z2157 u46 46),Z3763,(R (R Z6668 u37 37) u116 116)⟩,⟨(R u71 Z1171 71),(R u121 Z2541 121),(R (R Z5206 u26 26) u90 90),Z6900⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7738 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1601,(R u121 Z2957 121),Z5519⟩,⟨(R u7 Z720 7),Z1825,Z3341,(R Z6148 u37 37)⟩,⟨(R u20 Z982 20),Z2253,Z3830,(R Z6762 u116 116)⟩,⟨(R u121 Z1276 121),Z2613,(R (R (R (R Z5331 u26 26) u43 43) u90 90) u107 107),(R Z7134 u28 28)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z7794 u116 116),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1654 u128 128),(R u57 Z3020 57),Z5642⟩,⟨(R u80 Z794 80),Z1853,Z3519,Z6424⟩,⟨Z1079,(R (R Z2291 u76 76) u107 107),Z3875,(R Z6844 u28 28)⟩,⟨Z1378,(R Z2663 u116 116),(R (R Z5377 u26 26) u90 90),Z7244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z7278 u37 37) u104 104),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1391,(R u20 Z2670 20),(R (R (R (R Z5385 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u65 Z431 65),(R (R Z7806 u37 37) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1694 65),(R u121 Z3045 121),Z5671⟩,⟨(R u80 (R Z805 u76 76) 80),(R (R Z1870 u104 104) u116 116),Z3611,Z6460⟩,⟨Z1103,(R (R (R u45 (R Z2316 u37 37) 45) u46 46) u61 61),Z3880,(R Z6857 u37 37)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7562 u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1536 126),(R u126 Z2816 126),Z5424⟩,⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z1754,(R (R Z3123 u116 116) u128 128),(R (R Z5800 u43 43) u107 107)⟩,⟨(R u65 Z856 65),(R u71 Z2019 71),Z3713,(R Z6580 u37 37)⟩,⟨(R u7 Z1141 7),Z2454,Z4978,Z6889⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z7615,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1585,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z5479 u43 43) u107 107)⟩,⟨(R u80 Z679 80),(R Z1814 u67 67),(R (R Z3234 u61 61) u64 64),Z6000⟩,⟨(R (R Z964 u67 67) u84 84),Z2166,Z3782,(R Z6725 u37 37)⟩,⟨(R u20 Z1193 20),Z2560,(R (R Z5268 u43 43) u107 107),Z7039⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7749 u28 28) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1606,(R u121 Z2962 121),(R (R Z5553 u43 43) u107 107)⟩,⟨(R u80 (R u71 Z736 71) 80),Z1830,Z3390,(R Z6288 u116 116)⟩,⟨Z1023,(R u12 Z2258 12),Z3858,Z6807⟩,⟨Z1341,Z2635,(R (R Z5347 u26 26) u90 90),(R Z7150 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7360 u28 28) u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),Z2680,(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z484,(R Z7813 u116 116),Z484,Z484⟩,(R u65 Z1701 65),(R u121 Z3057 121),Z5696⟩,⟨(R u80 (R Z809 u76 76) 80),(R u38 Z1937 38),Z3618,Z6500⟩,⟨Z1114,(R u126 Z2390 126),Z3885,(R Z6864 u104 104)⟩⟩,⟨⟨⟨Z141,(R Z7588 u28 28),Z141,Z141⟩,(R Z1547 u90 90),(R u120 Z2856 120),Z5431⟩,⟨(R u12 Z555 12),(R Z1761 u102 102),(R u126 Z3197 126),(R (R Z5816 u43 43) u107 107)⟩,⟨Z897,(R Z2024 u104 104),Z3738,(R Z6632 u37 37)⟩,⟨(R u7 Z1149 7),(R u80 Z2493 80),(R (R Z5194 u26 26) u90 90),Z6893⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7648 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1590,(R (R u57 Z2948 57) u61 61),Z5508⟩,⟨(R u80 Z690 80),Z1818,(R Z3260 u128 128),Z6016⟩,⟨(R Z969 u67 67),Z2177,Z3801,Z6739⟩,⟨(R u120 Z1223 120),(R Z2585 u54 54),(R (R Z5317 u26 26) u90 90),(R Z7097 u28 28)⟩⟩,⟨⟨⟨Z387,(R (R Z7755 u28 28) u37 37),Z387,Z387⟩,Z1634,(R u62 (R u57 Z2970 57) 62),Z5586⟩,⟨(R u71 Z745 71),Z1834,Z3443,(R Z6364 u28 28)⟩,⟨(R Z1070 u69 69),(R u12 Z2262 12),Z3862,(R Z6829 u28 28)⟩,⟨(R Z1363 u28 28),Z2656,(R (R Z5356 u26 26) u90 90),(R (R Z7165 u104 104) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z7499 u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1461,(R Z2687 u56 56),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7830 u116 116),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u38 Z1723 38),(R (R Z3093 u28 28) u64 64),(R (R Z5755 u43 43) u107 107)⟩,⟨(R u1 Z823 1),(R u7 Z1984 7),Z3645,(R (R Z6548 u28 28) u37 37)⟩,⟨Z1123,(R u45 Z2404 45),(R (R Z4946 u26 26) u90 90),(R (R Z6872 u37 37) u116 116)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z7592 u28 28) u104 104),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1560,(R u120 Z2860 120),Z5438⟩,⟨(R Z620 u5 5),(R (R Z1787 u3 3) u43 43),(R u126 Z3206 126),Z5956⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 Z2117 121),Z3759,(R (R Z6656 u37 37) u104 104)⟩,⟨(R u71 Z1165 71),(R u57 (R u53 Z2512 53) 57),(R (R Z5201 u26 26) u90 90),Z6897⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z7695 u28 28) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1597,(R u121 Z2954 121),Z5514⟩,⟨Z703,Z1822,Z3328,Z6052⟩,⟨(R u20 Z976 20),Z2187,Z3823,Z6751⟩,⟨Z1235,(R Z2608 u116 116),(R (R Z5326 u26 26) u90 90),(R Z7126 u116 116)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z7763 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1643,(R u126 (R u121 Z2997 121) 126),(R (R Z5618 u43 43) u107 107)⟩,⟨(R u71 Z751 71),Z1838,Z3501,(R Z6410 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),Z2285,Z3868,(R Z6840 u28 28)⟩,⟨Z1373,(R Z2660 u116 116),(R (R Z5362 u26 26) u90 90),(R Z7217 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7523 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1498,(R (R (R u53 (R Z2744 u37 37) 53) u54 54) u61 61),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨Z531,(R Z7847 u104 104),Z531,Z531⟩,Z1741,(R (R Z3118 u116 116) u128 128),Z5777⟩,⟨(R u65 Z847 65),(R u7 Z1996 7),Z3677,(R (R Z6562 u28 28) u116 116)⟩,⟨Z1127,(R (R Z2449 u107 107) u109 109),Z4953,Z6884⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7596 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1580,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z5464 u43 43) u107 107)⟩,⟨(R (R Z647 u69 69) u109 109),Z1794,(R (R u126 Z3210 126) u128 128),Z5988⟩,⟨(R u20 Z926 20),(R Z2159 u46 46),Z3775,(R Z6672 u37 37)⟩,⟨(R u71 Z1172 71),(R u121 Z2542 121),(R (R Z5207 u26 26) u90 90),(R Z6911 u37 37)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z7739 u28 28) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1602,(R u121 Z2958 121),Z5522⟩,⟨(R u7 Z722 7),Z1826,Z3384,(R Z6212 u37 37)⟩,⟨(R u20 Z983 20),Z2254,Z3833,Z6793⟩,⟨(R u121 Z1277 121),Z2619,(R (R Z5338 u26 26) u90 90),Z7141⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z7798 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1659,(R u57 Z3022 57),Z5646⟩,⟨(R u80 Z798 80),Z1859,Z3531,(R Z6428 u37 37)⟩,⟨Z1082,(R (R Z2292 u76 76) u107 107),Z3876,(R Z6845 u28 28)⟩,⟨Z1381,(R Z2664 u116 116),(R (R Z5380 u26 26) u90 90),(R (R Z7252 u28 28) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7288 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1392,Z2674,(R (R (R (R Z5388 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨Z440,(R Z7808 u104 104),Z440,Z440⟩,(R u65 Z1695 65),(R u121 Z3046 121),(R (R Z5673 u43 43) u107 107)⟩,⟨(R u80 (R Z806 u76 76) 80),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),Z3613,Z6468⟩,⟨Z1106,(R (R (R u45 (R Z2319 u37 37) 45) u46 46) u61 61),Z3881,(R Z6858 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7568 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u126 Z1541 126),Z2825,Z5425⟩,⟨(R (R Z545 u67 67) u107 107),Z1758,(R u126 (R u121 Z3151 121) 126),(R (R Z5802 u43 43) u107 107)⟩,⟨Z859,(R u71 Z2021 71),Z3733,Z6592⟩,⟨(R u7 Z1143 7),(R (R (R Z2477 u16 16) u46 46) u64 64),Z4990,Z6890⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7628 u116 116),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1586,(R u57 Z2939 57),(R (R Z5480 u43 43) u107 107)⟩,⟨(R u80 Z680 80),(R (R Z1815 u67 67) u107 107),Z3257,Z6004⟩,⟨(R (R Z966 u67 67) u84 84),Z2171,Z3784,Z6735⟩,⟨(R Z1206 u56 56),Z2576,(R (R Z5278 u43 43) u107 107),Z7040⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),(R Z7750 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2963 121),(R (R Z5558 u43 43) u107 107)⟩,⟨(R u80 (R u71 Z739 71) 80),Z1831,Z3425,Z6352⟩,⟨(R u53 Z1032 53),Z2259,Z3859,(R Z6808 u28 28)⟩,⟨Z1353,Z2651,(R (R Z5350 u26 26) u90 90),(R Z7153 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7490,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1442 u84 84) u90 90),(R u20 Z2681 20),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7823 u104 104),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u65 Z1703 65),(R u121 Z3059 121),Z5700⟩,⟨(R u80 (R Z810 u76 76) 80),(R (R (R u38 (R Z1945 u37 37) 38) u46 46) u54 54),Z3619,(R Z6512 u37 37)⟩,⟨Z1118,(R u126 Z2393 126),Z3886,Z6865⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z7589 u28 28),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,Z1553,(R u120 Z2857 120),Z5433⟩,⟨(R u12 Z561 12),(R Z1763 u102 102),(R u126 Z3198 126),Z5852⟩,⟨Z909,(R u38 Z2041 38),Z3739,(R Z6636 u104 104)⟩,⟨(R u71 Z1158 71),(R (R Z2501 u104 104) u128 128),(R (R Z5195 u26 26) u90 90),Z6894⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z7650 u28 28) u116 116),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1591,(R u121 Z2949 121),Z5509⟩,⟨(R u80 Z691 80),Z1819,(R Z3261 u128 128),(R Z6024 u116 116)⟩,⟨(R u20 Z971 20),Z2183,Z3803,Z6740⟩,⟨(R u120 Z1224 120),Z2596,(R (R (R (R Z5318 u26 26) u43 43) u90 90) u107 107),Z7103⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z7757 u28 28) u37 37) u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1637,(R u62 (R u57 Z2971 57) 62),Z5593⟩,⟨(R u71 Z746 71),Z1835,Z3447,(R Z6380 u37 37)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2279,Z3863,Z6835⟩,⟨Z1368,Z2657,(R (R Z5357 u26 26) u90 90),(R Z7168 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7512 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1495,(R u53 Z2732 53),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z7831,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u38 Z1724 38),(R (R Z3094 u28 28) u64 64),(R (R Z5756 u43 43) u107 107)⟩,⟨(R u65 Z840 65),(R u7 Z1986 7),Z3649,(R (R Z6550 u28 28) u104 104)⟩,⟨Z1124,Z2435,(R (R Z4950 u26 26) u90 90),(R Z6874 u104 104)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z7593 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1566,Z2868,Z5441⟩,⟨Z628,(R Z1788 u3 3),(R u126 Z3207 126),Z5976⟩,⟨(R Z915 u90 90),(R u121 Z2119 121),Z3760,(R Z6661 u37 37)⟩,⟨(R u71 Z1167 71),(R u57 (R u53 Z2518 53) 57),(R (R Z5202 u26 26) u90 90),Z6898⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7735 u28 28) u37 37),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1598,(R u121 Z2955 121),Z5515⟩,⟨Z705,Z1823,Z3333,(R Z6062 u28 28)⟩,⟨(R u20 Z977 20),Z2188,Z3824,Z6753⟩,⟨(R u57 Z1248 57),Z2611,(R (R Z5328 u26 26) u90 90),(R (R Z7132 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z7764 u28 28) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u80 Z1646 80),Z3018,(R (R Z5623 u43 43) u107 107)⟩,⟨(R u80 Z787 80),Z1846,Z3505,(R Z6412 u28 28)⟩,⟨Z1076,(R Z2289 u107 107),Z3873,(R Z6841 u28 28)⟩,⟨Z1375,(R Z2661 u116 116),(R (R (R (R Z5373 u26 26) u43 43) u90 90) u107 107),Z7223⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7526 u28 28) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1499,(R (R u53 (R Z2745 u37 37) 53) u61 61),Z5419⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7852 u116 116),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1746,(R (R Z3119 u116 116) u128 128),Z5788⟩,⟨(R u65 Z849 65),(R u7 Z1997 7),Z3708,(R (R Z6564 u28 28) u116 116)⟩,⟨Z1128,(R (R Z2450 u107 107) u109 109),Z4960,Z6885⟩⟩,⟨⟨⟨Z287,Z7601,Z287,Z287⟩,Z1581,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5474 u43 43) u107 107)⟩,⟨(R (R Z651 u69 69) u109 109),Z1797,Z3231,(R Z5990 u28 28)⟩,⟨(R Z943 u3 3),(R Z2161 u46 46),Z3776,(R Z6704 u116 116)⟩,⟨(R u71 Z1174 71),(R u121 Z2547 121),Z5216,(R Z6949 u28 28)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z7741 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1603,(R u121 Z2959 121),Z5527⟩,⟨(R u7 Z723 7),Z1827,Z3385,Z6244⟩,⟨(R u20 Z986 20),(R u12 Z2255 12),Z3835,Z6795⟩,⟨(R u121 Z1279 121),Z2620,(R (R Z5342 u26 26) u90 90),Z7145⟩⟩,⟨⟨⟨(R u65 Z427 65),Z7799,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1663 1),(R u57 Z3029 57),Z5652⟩,⟨(R u80 Z799 80),(R (R Z1865 u104 104) u116 116),Z3550,Z6440⟩,⟨Z1088,(R (R Z2293 u76 76) u107 107),Z3877,(R (R Z6846 u28 28) u116 116)⟩,⟨Z1388,Z2665,(R (R Z5381 u26 26) u90 90),(R Z7253 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7322 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1393,(R u20 Z2675 20),(R (R (R (R Z5389 u26 26) u43 43) u90 90) u107 107)⟩,⟨⟨(R u12 Z453 12),(R Z7809 u104 104),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u65 Z1698 65),(R u121 Z3048 121),(R (R Z5678 u43 43) u107 107)⟩,⟨(R u80 (R Z807 u76 76) 80),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),Z3615,(R Z6472 u37 37)⟩,⟨Z1112,(R (R (R u45 (R Z2320 u37 37) 45) u46 46) u61 61),Z3882,Z6859⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7578 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u126 Z1542 126),(R u53 Z2836 53),Z5426⟩,⟨(R u12 Z548 12),(R Z1759 u102 102),(R u126 (R u121 Z3157 121) 126),(R (R Z5806 u43 43) u107 107)⟩,⟨Z864,(R u71 Z2022 71),Z3735,(R Z6596 u116 116)⟩,⟨(R u7 Z1145 7),(R u80 Z2484 80),(R (R Z5027 u43 43) u107 107),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7630 u116 116),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1588,(R u57 Z2940 57),Z5498⟩,⟨(R u80 Z682 80),(R (R Z1816 u67 67) u107 107),(R Z3258 u128 128),(R Z6008 u37 37)⟩,⟨(R (R Z967 u67 67) u84 84),Z2173,Z3793,Z6737⟩,⟨(R u120 Z1212 120),(R Z2581 u54 54),(R (R Z5283 u43 43) u107 107),(R Z7043 u28 28)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z7752 u28 28) u116 116),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u121 Z2964 121),Z5576⟩,⟨(R u80 (R u71 Z740 71) 80),Z1832,Z3428,Z6360⟩,⟨(R Z1044 u5 5),(R u12 Z2260 12),Z3860,Z6814⟩,⟨Z1358,Z2652,(R (R Z5353 u26 26) u90 90),(R Z7156 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z7491 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u20 Z2682 20),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R Z488 u76 76),(R (R Z7825 u104 104) u116 116),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u65 Z1704 65),Z3071,Z5707⟩,⟨Z811,(R (R (R u38 (R Z1949 u37 37) 38) u46 46) u54 54),Z3620,(R Z6536 u28 28)⟩,⟨Z1119,(R (R Z2396 u102 102) u109 109),(R (R Z4921 u26 26) u90 90),(R Z6867 u116 116)⟩⟩,⟨⟨⟨Z180,(R Z7590 u28 28),Z180,Z180⟩,Z1554,(R u120 Z2858 120),Z5436⟩,⟨Z599,(R Z1764 u102 102),(R u126 Z3199 126),Z5856⟩,⟨(R (R Z911 u84 84) u90 90),Z2083,Z3756,Z6644⟩,⟨(R u71 Z1161 71),Z2507,(R (R Z5198 u26 26) u90 90),(R Z6895 u37 37)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7688 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1592,(R u121 Z2951 121),Z5511⟩,⟨(R u80 Z692 80),Z1820,Z3319,Z6030⟩,⟨(R u20 Z973 20),Z2185,Z3805,(R Z6743 u104 104)⟩,⟨(R u120 Z1228 120),Z2605,(R (R Z5321 u26 26) u90 90),(R Z7105 u116 116)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z7759 u28 28) u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u80 Z1638 80),(R u126 (R u121 Z2992 121) 126),Z5597⟩,⟨(R u71 Z748 71),Z1836,Z3454,Z6404⟩,⟨(R (R Z1073 u69 69) u117 117),Z2280,Z3864,(R Z6837 u116 116)⟩,⟨Z1369,Z2658,(R (R Z5358 u26 26) u90 90),Z7202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7520 u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1496,(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨Z493,(R (R (R Z7835 u37 37) u104 104) u116 116),Z493,Z493⟩,(R u38 Z1729 38),(R (R Z3097 u28 28) u64 64),(R (R Z5759 u43 43) u107 107)⟩,⟨(R u65 Z843 65),(R u7 Z1987 7),Z3651,(R (R Z6552 u28 28) u104 104)⟩,⟨Z1125,Z2437,(R (R Z4951 u26 26) u90 90),(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z7594 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1574,(R Z2877 u117 117),Z5442⟩,⟨Z631,(R (R Z1790 u3 3) u43 43),(R u126 Z3208 126),Z5980⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2131 u107 107) u109 109),Z3762,(R Z6664 u37 37)⟩,⟨(R u71 Z1169 71),(R u121 Z2535 121),(R (R Z5203 u26 26) u90 90),(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7737 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1600,(R u121 Z2956 121),Z5516⟩,⟨(R u7 Z719 7),Z1824,Z3337,(R Z6080 u37 37)⟩,⟨(R u20 Z980 20),Z2242,Z3825,(R Z6754 u28 28)⟩,⟨(R u121 Z1274 121),(R Z2612 u116 116),(R (R Z5330 u26 26) u90 90),(R Z7133 u28 28)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z7768 u28 28) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u80 Z1649 80),(R u57 Z3019 57),Z5638⟩,⟨(R u80 Z788 80),Z1848,Z3509,Z6416⟩,⟨Z1077,(R (R Z2290 u76 76) u107 107),Z3874,(R (R Z6843 u28 28) u104 104)⟩,⟨Z1376,(R Z2662 u116 116),(R (R Z5376 u26 26) u90 90),(R Z7225 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7529 u28 28) u116 116),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u126 Z1530 126),(R u126 (R u120 Z2809 120) 126),Z5421⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1752,(R Z3120 u128 128),(R (R Z5796 u43 43) u107 107)⟩,⟨(R u65 Z851 65),(R u71 Z2016 71),Z3710,Z6572⟩,⟨(R u7 Z1132 7),(R Z2452 u107 107),Z4965,Z6887⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7602,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1582,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z5475 u43 43) u107 107)⟩,⟨Z652,Z1803,(R (R Z3232 u61 61) u64 64),(R Z5992 u28 28)⟩,⟨Z958,(R Z2162 u46 46),Z3778,Z6708⟩,⟨(R u71 Z1175 71),(R u121 Z2548 121),(R (R Z5249 u43 43) u107 107),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z7743 u28 28) u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1604,(R u121 Z2960 121),Z5531⟩,⟨(R u7 Z725 7),Z1828,Z3386,Z6268⟩,⟨(R u20 Z989 20),Z2256,Z3837,(R Z6796 u28 28)⟩,⟨(R u121 Z1280 121),Z2623,(R (R (R (R Z5343 u26 26) u43 43) u90 90) u107 107),(R Z7146 u37 37)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z7801 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1689 65),(R u57 Z3031 57),Z5667⟩,⟨(R u80 Z800 80),(R (R Z1867 u104 104) u116 116),Z3574,Z6452⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z2294 u76 76),Z3878,Z6853⟩,⟨Z1389,Z2668,(R (R (R (R Z5383 u26 26) u43 43) u90 90) u107 107),(R Z7254 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16588 ok16588)
