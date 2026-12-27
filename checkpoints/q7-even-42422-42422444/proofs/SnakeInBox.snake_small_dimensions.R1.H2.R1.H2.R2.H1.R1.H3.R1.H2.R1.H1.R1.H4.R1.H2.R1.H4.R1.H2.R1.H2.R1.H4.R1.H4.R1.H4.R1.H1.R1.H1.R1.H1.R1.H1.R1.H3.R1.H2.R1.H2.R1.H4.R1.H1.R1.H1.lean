import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s35718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 7453376426261984362564) (lf 57349)) (node (lf 29140078370853) (lf 123151745204264) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398212746) (lf 8486511185782886891584) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1941681) (lf 7305577260705321746440) (lf 1941681) (lf 1941681))) (node (node (lf 9740205152083120300038) (lf 105557411659787) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130303739125925) (lf 1144008871808237612) (lf 130303739125925) (lf 130303739125925)) (node (lf 1098999269653364884) (lf 126458467762266) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 666609712812425228) (lf 1810621) (lf 1810621))) (node (node (lf 11879456905) (lf 981901273039798283) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 5771804724) (lf 34638307680295) (lf 34638307680295)) (node (lf 69825498701911) (lf 9372063002007264231514) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 6494001592850987663380) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 1053952271081603126) (lf 5570617411) (lf 5570617411)) (node (lf 16577847527) (lf 134705073340448) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 936857579513495584) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 1035937872303685672) (lf 56628003282983) (lf 56628003282983)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 2023669) (lf 747672307484590088) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 442379) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 109962706092076) (lf 4228259887) (lf 4228259887)) (node (lf 8120885321) (lf 136355146301546) (lf 8120885321) (lf 8120885321)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 1035951068926492768) (lf 12013723795) (lf 12013723795)) (node (lf 12819194011) (lf 109957874253876) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621479630) (lf 9371999958209550696550) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3408169) (lf 6493992586751244533782) (lf 3408169) (lf 3408169))) (node (node (lf 846763051944411276) (lf 981870486714236956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 116561655931074) (lf 1144030862041055286) (lf 116561655931074) (lf 116561655931074)) (node (lf 61030076604459) (lf 1103478676869480486) (lf 61030076604459) (lf 61030076604459)) (node (lf 3293521) (lf 936849888569327652) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409359877) (lf 85768618082315) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1144030862041055272) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206735) (lf 8265123239698251857992) (lf 15101206735) (lf 15101206735)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 105559827677195) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 139649520484396) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825607806998102042) (lf 1053958868151599188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 7231871351402665394188) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 774704901304713244) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956063) (lf 1035944469373550644) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101313244) (lf 1103466580496564236) (lf 15101313244) (lf 15101313244)) (node (lf 3178801) (lf 747682203089240090) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 9371999917527620468764) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 128649974808630) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742765) (lf 1103496269726875696) (lf 7315742765) (lf 7315742765)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 119856096297000) (lf 11074183301) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 128649974808616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 119860995244116) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161204) (lf 1071957875511640072) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695919) (lf 14630469639) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 981879283478380588) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321755) (lf 136347495727190) (lf 6510321755) (lf 6510321755)) (node (lf 3227925) (lf 6125012668180596998164) (lf 3227925) (lf 3227925))) (node (node (lf 12349259924) (lf 900805692213346332) (lf 12349259924) (lf 12349259924)) (node (lf 175926223028256) (lf 136347495727156) (lf 175926223028256) (lf 175926223028256)) (node (lf 59930162274341) (lf 1103489670777962516) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162431) (lf 891802890870751264) (lf 3162431) (lf 3162431))) (node (node (lf 2617548835) (lf 105557411659816) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 119859653066816) (lf 14027399367) (lf 14027399367)) (node (lf 17114718443) (lf 1103503968455868496) (lf 17114718443) (lf 17114718443)) (node (lf 3391851) (lf 7305793455477668479024) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548869) (lf 3187075) (lf 7674755369545411149892) (lf 548869)) (node (lf 55528894341157) (lf 900825483422728232) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 1116998268758032448) (lf 5436465227) (lf 5436465227)) (node (lf 1007733) (lf 6051207670890045292552) (lf 1007733) (lf 1007733))) (node (node (lf 106507) (lf 116553870114827) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 954857684640120876) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151127) (lf 15033204832) (lf 5839151127) (lf 5839151127)) (node (lf 14093884496544902529118) (lf 6493920523659648335884) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1204243) (lf 123151745466379) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 139646432886836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 1144037459110953056) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178785) (lf 7674593213570546450452) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 8633977032190565351452) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 14630469686) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 134702523777060) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 7231871364596804927524) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 85771235328007) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 14630469672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 8265096218100487585864) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 909801896485847048) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 119852807667723) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 900814490185564204) (lf 7449468971) (lf 7449468971)) (node (lf 8120967241) (lf 116554944135252) (lf 8120967241) (lf 8120967241)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391))) (node (node (lf 1220629) (lf 774704900767809564) (lf 1220629) (lf 1220629)) (node (lf 104466222497946) (lf 14227767348) (lf 104466222497946) (lf 104466222497946)) (node (lf 1144037465621381278) (lf 134699301470216) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 7674584207470803320854) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 1144000075715493916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 116561454579844) (lf 126450683002934) (lf 116561454579844) (lf 116561454579844)) (node (lf 109412288167125515646877738) (lf 882796794684669990) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490133) (lf 8191210142822503530532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483134469) (lf 94567328481320) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 126450683002920) (lf 1400875) (lf 1400875)) (node (lf 15101206673) (lf 9150566955237920948296) (lf 15101206673) (lf 15101206673)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187975) (lf 13422878792) (lf 1187975) (lf 1187975)) (node (lf 35737416622125) (lf 8486457131592242069548) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510733439131) (lf 9150639019429028773972) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856606773254) (lf 85765531271196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732696719070564040734) (lf 123151745466420) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 909811792090497050) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 864785690750451752) (lf 12819095703) (lf 12819095703)) (node (lf 4899528773) (lf 1144040757645852726) (lf 4899528773) (lf 4899528773)) (node (lf 1941677) (lf 134703463465030) (lf 1941677) (lf 1941677)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 6711214091) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1144042956669141032) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 128657088397396) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 7305793433487435923464) (lf 1007723) (lf 1007723))) (node (node (lf 2214731789) (lf 15033171979) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8486511174787770613804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321693) (lf 1144042956669141078) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 7674539170375017906196) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 981870486713974812) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 900825483422728246) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 1103472078725873686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 101166210138144) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 5771788328) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 128655746220096) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718415) (lf 630578716770140168) (lf 17114718415) (lf 17114718415)) (node (lf 3162479) (lf 936853188446388286) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 8191291226307494019142) (lf 286731)) (node (lf 94569074278532) (lf 1035933474257109032) (lf 94569074278532) (lf 94569074278532)) (node (lf 5302214727) (lf 9372062987713613070400) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7231799291609604079624) (lf 974899) (lf 974899))) (node (node (lf 1155211) (lf 119856096297012) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 94564711317548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232641470487) (lf 139653010145376) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388927) (lf 7305577262904345001996) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1812127763) (lf 139646433148939) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 105559827677236) (lf 16711688377) (lf 16711688377)) (node (lf 105785658223678075989245982) (lf 9150639026026098540640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326241) (lf 7674728321559367811092) (lf 3326241) (lf 3326241))) (node (node (lf 10478164982626875817996) (lf 123155772080156) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 15704342582) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 882795695173042212) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 7305676355290286866468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335435) (lf 85765396856843) (lf 1335435) (lf 1335435)) (node (lf 95668720124038) (lf 15704342568) (lf 95668720124038) (lf 95668720124038)) (node (lf 1712209) (lf 9371900862525073948744) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 6493992579054663139336) (lf 1859763) (lf 1859763))) (node (node (lf 774704907479523466) (lf 6711328779) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 52233044189267) (lf 8265123246295321624660) (lf 52233044189267) (lf 52233044189267)) (node (lf 3350935) (lf 101164465258508) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122309) (lf 85767678656540) (lf 46732801122309) (lf 46732801122309)) (node (lf 1548461) (lf 819252) (lf 1548461) (lf 1548461)) (node (lf 6510338129) (lf 1103478674856214536) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 7674593214670058078230) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 1008892085149630492) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1008926169741606966) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 1103503965637296166) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277145) (lf 7674737337554715590692) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 105557411561483) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 119853479051304) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107603027) (lf 1035937872303915080) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 828759097586614280) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302667) (lf 981894679258415176) (lf 1302667) (lf 1302667)) (node (lf 35737416605713) (lf 981879282807259180) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245001371) (lf 119853479051350) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 7453340366678639755276) (lf 3162383) (lf 3162383))) (node (node (lf 10671546515) (lf 85767678754844) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117039) (lf 1008926169741606964) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 1103496267310956556) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 828753601236353050) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293663) (lf 94563771711528) (lf 53330676293663) (lf 53330676293663)) (node (lf 4899528713) (lf 109964048269376) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324303) (lf 134706147819630) (lf 69826438324303) (lf 69826438324303)) (node (lf 3457381) (lf 7305793449980110340134) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122439) (lf 139646432772107) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292772) (lf 900814488306352172) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5704818709) (lf 15033172054) (lf 5704818709) (lf 5704818709)) (node (lf 958557) (lf 7453376393276635529224) (lf 958557) (lf 958557))) (node (node (lf 3288473609) (lf 15704342539) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 1116987273641754668) (lf 3691405331) (lf 3691405331)) (node (lf 14832853149) (lf 8634085152666482901082) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 882786895388737556) (lf 3162395) (lf 3162395))) (node (node (lf 10671595675) (lf 1053928081825644572) (lf 10671595675) (lf 10671595675)) (node (lf 106115624304816) (lf 1116998268757737526) (lf 106115624304816) (lf 106115624304816)) (node (lf 61029808136231) (lf 1103503964563554326) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 936845484885409824) (lf 3473729) (lf 3473729))) (node (node (lf 12013854883) (lf 126450682724392) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 9150539929242110165056) (lf 1663051) (lf 1663051)) (node (lf 140203773452495) (lf 7231754255613330292744) (lf 140203773452495) (lf 140203773452495)) (node (lf 3342703) (lf 1071964475802632260) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 954873077803057192) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731143) (lf 123158724870216) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 6051225685288554807304) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 139646432870411) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 864785692227010604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167561) (lf 17046683748) (lf 5839167561) (lf 5839167561)) (node (lf 140204243271870) (lf 8781316788803793485836) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403094675) (lf 1144034160575987723) (lf 10403094675) (lf 10403094675)) (node (lf 12685041819) (lf 954873077803057204) (lf 12685041819) (lf 12685041819)) (node (lf 140202833862863) (lf 1144040757645852772) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 738672804677025814) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186381) (lf 136349911810076) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 1008922871206674486) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711999689) (lf 1103496268921569316) (lf 16711999689) (lf 16711999689)) (node (lf 3178833) (lf 7674638258362913259556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597603) (lf 954848888546885643) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 1035937872303800392) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958565) (lf 7674584199774221926408) (lf 958565) (lf 958565))) (node (node (lf 253963) (lf 954868679756480523) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 11543543852) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961290) (lf 1008922871475208276) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 936825693675978764) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670547) (lf 1035913683047612444) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992669) (lf 17046683700) (lf 12684992669) (lf 12684992669)) (node (lf 6510223393) (lf 1103496267042521096) (lf 6510223393) (lf 6510223393)) (node (lf 3440941) (lf 7305793441184017317910) (lf 3440941) (lf 3440941))) (node (node (lf 4228112411) (lf 1116978477548732444) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 123152013983798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1062978719843958954) (lf 1103489672254357546) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3473755) (lf 828755801064947750) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221568645) (lf 327691) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 123152013983784) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586627) (lf 8634112164368642523208) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 855785093397463048) (lf 17114800375) (lf 17114800375))) (node (node (lf 1433735) (lf 1053952273296474184) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1053936877918928940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253801626) (lf 1053965465221333078) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293455) (lf 8191264172823892541452) (lf 3293455) (lf 3293455))) (node (node (lf 12416376969) (lf 1035913683047710748) (lf 12416376969) (lf 12416376969)) (node (lf 1144019871287591070) (lf 123152013983796) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15504007363) (lf 1103472078591655956) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7674728324857902694426) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 1053936877918584872) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436416009) (lf 8486403099391829803072) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538449985582) (lf 1103512763743715396) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3424615) (lf 7305793452179133595690) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 94564711235591) (lf 1122313) (lf 1122313)) (node (lf 103915728511147) (lf 981879282806980652) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330785941) (lf 16643981398) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007261) (lf 8191291192222633558024) (lf 2007261) (lf 2007261))) (node (node (lf 5436219409) (lf 16644137080) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 9150638997438796218412) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008927827197329564) (lf 1117012562409193562) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3293467) (lf 6493992585651732906004) (lf 3293467) (lf 3293467))) (node (node (lf 14698127515) (lf 864776896133988380) (lf 14698127515) (lf 14698127515)) (node (lf 4765294659) (lf 981894675969933366) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 91267719807008) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3178821) (lf 999903577189629984) (lf 3178821) (lf 3178821))) (node (node (lf 8338730055520019054755) (lf 442408) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 981890278594658368) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958097) (lf 6051198663690790535176) (lf 1958097) (lf 1958097)) (node (lf 3424627) (lf 7305793463174249873470) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 7674737355146901635140) (lf 90117)) (node (lf 55528357437477) (lf 6711328808) (lf 55528357437477) (lf 55528357437477)) (node (lf 1053962173196812426) (lf 8634085138372831739968) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906513073) (lf 7674512142180183867400) (lf 15906513073) (lf 15906513073))) (node (node (lf 13490069641) (lf 105562444922932) (lf 13490069641) (lf 13490069641)) (node (lf 103915460059277) (lf 864785690750533676) (lf 103915460059277) (lf 103915460059277)) (node (lf 1098995421161226388) (lf 128657491050586) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 134156258083004) (lf 6051198665889813790732) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 14026940553) (lf 116554944118795) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 119852807667764) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001951) (lf 1035951066443448416) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473693) (lf 828753600833699860) (lf 3473693) (lf 3473693))) (node (node (lf 18143888236565) (lf 8043681221830785957916) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1144024264971190326) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 1103473179177041956) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 999907975236206624) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 1053952271081603112) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040730831) (lf 139651399532616) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 765686706262507528) (lf 2007267) (lf 2007267))) (node (node (lf 9887652997286160605194) (lf 116553870131211) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 6510256201) (lf 139653681234026) (lf 6510256201) (lf 6510256201)) (node (lf 3227907) (lf 828747003226963980) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 12013887643) (lf 1035937872303685684) (lf 12013887643) (lf 12013887643)) (node (lf 1008928926708908190) (lf 9372063010803357253738) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424553) (lf 828752501456273430) (lf 3424553) (lf 3424553))) (node (node (lf 990878240020267148) (lf 1008892084881113116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954873085387358340) (lf 119852807929910) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176133265261609034) (lf 134702523793446) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342673) (lf 999900283352629284) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483101701) (lf 1053928081825431563) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 119852807929896) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 15101206729) (lf 981894676641169480) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543))) (node (node (lf 647215) (lf 105562445217856) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 954857684774584364) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350227) (lf 1117009263874310228) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326217) (lf 7674593209172499939340) (lf 3326217) (lf 3326217))) (node (node (lf 954848892909928580) (lf 94568469331996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823216672815) (lf 1117009263874179124) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709958095056) (lf 134699569905676) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211569) (lf 101165404782618) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 9372062967922403770396) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177349128326) (lf 136347495727158) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315693613) (lf 1103503966308384816) (lf 7315693613) (lf 7315693613)) (node (lf 3342687) (lf 882806693175001126) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 123154362794024) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 136347495727144) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 16712130745) (lf 7231979435594699227144) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842271574581133446) (lf 14630469643) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 8486484153190006341676) (lf 12953460909) (lf 12953460909)) (node (lf 6241869909) (lf 139646433263702) (lf 6241869909) (lf 6241869909)) (node (lf 3277077) (lf 828747003763834900) (lf 3277077) (lf 3277077))) (node (node (lf 101165137297544) (lf 10469425180) (lf 101165137297544) (lf 101165137297544)) (node (lf 1441187619047604256) (lf 139646433263668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134604257418382426180) (lf 1103496267847827476) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244351) (lf 909817289648668704) (lf 3244351) (lf 3244351))) (node (node (lf 2885984291) (lf 109955995041832) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614601) (lf 123158187999296) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943823) (lf 1103512764549021776) (lf 16040943823) (lf 16040943823)) (node (lf 3441003) (lf 7674737344151785357360) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 8191291225207982391364) (lf 155655)) (node (lf 55528894275589) (lf 12885426216) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436465223) (lf 1144019866924908608) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 6124994647185017716744) (lf 958563) (lf 958563))) (node (node (lf 221195) (lf 5771788299) (lf 221195) (lf 221195)) (node (lf 103915460010125) (lf 94563771793452) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054855) (lf 126458870415456) (lf 6376054855) (lf 6376054855)) (node (lf 14093884496544902529086) (lf 828743704692031500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 900825483422728244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418639) (lf 8634112177562782056544) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211553) (lf 7305703368091958116372) (lf 3211553) (lf 3211553))) (node (node (lf 51129505521685) (lf 116558702215196) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 15033172022) (lf 13624729795) (lf 13624729795)) (node (lf 15503777959) (lf 101166076616740) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 7305658340891777351716) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 9060024331) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 15033172008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 954873078876897352) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 936823494652723208) (lf 2023635) (lf 2023635))) (node (node (lf 6346382602072256233604) (lf 119856096297014) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 8486403088396713525292) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054145634376) (lf 1053958868151484500) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3293443) (lf 7674539165976971395084) (lf 3293443) (lf 3293443))) (node (node (lf 29139004465171) (lf 85765396955164) (lf 29139004465171) (lf 29139004465171)) (node (lf 103366039781530) (lf 704564) (lf 103366039781530) (lf 103366039781530)) (node (lf 1144036915530023070) (lf 1103472077786349576) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195179) (lf 6494001593950499291158) (lf 3195179) (lf 3195179))) (node (node (lf 990895282651824268) (lf 981870487385358364) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 116561655931012) (lf 128649974693942) (lf 116561655931012) (lf 116561655931012)) (node (lf 109412288176132714901618730) (lf 891803993939427366) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539285) (lf 7305793448880598712356) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 3489988619) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 128649974693928) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322158224) (lf 1008916274405441608) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 6494019600652427411464) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 109960223178824) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 8634031084182186917932) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510733373595) (lf 9371999948313946046548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7453277316283856453644) (lf 3260685) (lf 3260685))) (node (node (lf 10256777031044682629126) (lf 864776894657495068) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575599) (lf 6711590964) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 134702523580428) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 936833390257373210) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 900814488306286632) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1117021358502264886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 134703731900490) (lf 1957999) (lf 1957999)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461)))) (node (node (node (lf 188423) (lf 126450682626055) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1144050653250650152) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 136353669906516) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 7674728314962298044424) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 15033524320) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 8634085127377715462188) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 1144050653250650198) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 738671705165398036) (lf 3277079) (lf 3277079))) (node (node (lf 10404098780955983101962) (lf 1008892084880850972) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171377) (lf 12885426230) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382180388) (lf 134702523662358) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 882796790993436704) (lf 3375425) (lf 3375425))) (node (node (lf 12013838499) (lf 119852807651368) (lf 12013838499) (lf 12013838499)) (node (lf 13490495625) (lf 136352327729216) (lf 13490495625) (lf 13490495625)) (node (lf 17114718383) (lf 6051162634893771505672) (lf 17114718383) (lf 17114718383)) (node (lf 3244399) (lf 891820490707484740) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 548875) (lf 3441021) (lf 8781650087062056714310) (lf 548875)) (node (lf 11544076450) (lf 1053947873035026472) (lf 11544076450) (lf 11544076450)) (node (lf 6375989323) (lf 116561655005256) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 7305586267904576503816) (lf 1007715) (lf 1007715))) (node (node (lf 1269899) (lf 6711312395) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 1035922479140749356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 47834326425623) (lf 15435874404) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310257855) (lf 7453151215494289850380) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5570224147) (lf 1008926169741606923) (lf 5570224147) (lf 5570224147)) (node (lf 16644571321) (lf 1116998268757737524) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195727) (lf 9371999954911015813216) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173))) (node (node (lf 10478164980977407000588) (lf 10469802012) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 16643981366) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 1103490771363348516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244363) (lf 828759099465662500) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 85765531074571) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 981894675970048072) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 828752500516749320) (lf 1728691) (lf 1728691))) (node (node (lf 139275) (lf 126453166161974) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 11543429164) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 981901273710936148) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 882782497342226444) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 981870486713860124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548445) (lf 15435874356) (lf 1548445) (lf 1548445)) (node (lf 6510338081) (lf 134702523547656) (lf 6510338081) (lf 6510338081)) (node (lf 3326251) (lf 7674638250666331865110) (lf 3326251) (lf 3326251))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 119853479051318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071986469458690250) (lf 1071947979034574886) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3359067) (lf 8191246171619522560036) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 105562444922920) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 1035947767908483112) (lf 11745468587) (lf 11745468587)) (node (lf 5704933443) (lf 1053952271081832520) (lf 5704933443) (lf 5704933443)) (node (lf 7986798679) (lf 7231916385199915925512) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 1008900880974135340) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410684874907) (lf 1053962166686400598) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 7305793435686459179020) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 981870486713958428) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117023) (lf 119853479051316) (lf 140200686117023) (lf 140200686117023)) (node (lf 6913024067) (lf 1103503963892465676) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 7453250302382673575962) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 981879282806915112) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416069) (lf 900825484362317888) (lf 5436416069) (lf 5436416069)) (node (lf 69826438291535) (lf 1103490773510832196) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539301) (lf 7674728331454972461094) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1237127) (lf 94561490010123) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 11543150636) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 819286) (lf 51132995510293) (lf 51132995510293)) (node (lf 893021) (lf 7674737322161552801800) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 16643981319) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 1144008871808630828) (lf 1466531) (lf 1466531)) (node (lf 15101305045) (lf 9150593986731289870426) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 891794094777696276) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 1116978477548355612) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 1144019866924613686) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 1103472078994309146) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506497) (lf 108863999754272) (lf 3506497) (lf 3506497))) (node (node (lf 15235080355) (lf 136347495333928) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 1008911876090413120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9372022478413690945710) (lf 7305541231908302716936) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3482023) (lf 936857586492899398) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11544076420) (lf 981894675969933352) (lf 11544076420) (lf 11544076420)) (node (lf 7449862223) (lf 13422592072) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 6125012661583527231496) (lf 811059) (lf 811059))) (node (node (lf 24740957921293) (lf 105557411676171) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 864785693166534700) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 128658296356966) (lf 8120885333) (lf 8120885333)) (node (lf 140204243140798) (lf 7674521151578461880332) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013707411) (lf 123152013983751) (lf 12013707411) (lf 12013707411)) (node (lf 12684976283) (lf 109956934729780) (lf 12684976283) (lf 12684976283)) (node (lf 140202833862815) (lf 1117021358502264932) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 747680004065984534) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230797) (lf 139648446742556) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953868501719538221060) (lf 116554944118838) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2040009) (lf 936838890701586468) (lf 2040009) (lf 2040009)) (node (lf 3211601) (lf 855785095276511268) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7158066364012550996100) (lf 85767678558219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 116554944118824) (lf 26940786663461) (lf 26940786663461)) (node (lf 1513262256791027728) (lf 1053952271081717832) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958549) (lf 8191093033839028895752) (lf 958549) (lf 958549))) (node (node (lf 385035) (lf 105558888153099) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 126455380754476) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961242) (lf 8634085149367948017748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 828752500785184780) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 1053928081825529884) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 116554004594740) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600452128) (lf 1103503963624030216) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 7674728322658879438870) (lf 3457325) (lf 3457325))) (node (node (lf 6375596059) (lf 1144000075715608604) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 1035951066443415606) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071985919098699946) (lf 1103496269324222506) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3490139) (lf 828759099599880230) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000375941) (lf 116553870016523) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 1035951066443415592) (lf 15772000427) (lf 15772000427)) (node (lf 102157552558725185994768402) (lf 9150639012831959007304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 14227767307) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681310224) (lf 1116987273641639980) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990912328639266970) (lf 1117015860944044118) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326223) (lf 8781559983183671934988) (lf 3326223) (lf 3326223))) (node (node (lf 12416360585) (lf 1053928081825628188) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 1035951066443415604) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 738671711003901972) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 747687700647411744) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919820304) (lf 1116987273641295912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614661) (lf 8633977051981774651456) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 1103496271203270726) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3457383) (lf 891813893100847152) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740061023700435124228) (lf 94564711235595) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 1008900880973856812) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 17046683734) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 8781587002582412951560) (lf 2007229) (lf 2007229))) (node (node (lf 9731940489) (lf 17046683659) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 9371999926323713490988) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 9150621008329054142554) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 828752501322055700) (lf 3326235) (lf 3326235))) (node (node (lf 14698143899) (lf 8265006121918684200988) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 1008916274136809526) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 16443179040) (lf 16040911075) (lf 16040911075)) (node (lf 3195205) (lf 891820483057057824) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 116553870131240) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8486484164185122619456) (lf 129207314768067) (lf 129207314768067)) (node (lf 1958065) (lf 6124985639985762959368) (lf 1958065) (lf 1958065)) (node (lf 3252619) (lf 7674728344649111994430) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 8191246189211708604484) (lf 155653)) (node (lf 55528894308389) (lf 126450682740776) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 1035933474257403968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1712305) (lf 5682272789415183171592) (lf 1712305) (lf 1712305))) (node (node (lf 900799099506311300) (lf 109960491499572) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 900814488306368556) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002017000365523092) (lf 136354072559706) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089087) (lf 6124985642184786214924) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 1144030862041055243) (lf 14027202705) (lf 14027202705)) (node (lf 65425170161703) (lf 6711328820) (lf 65425170161703) (lf 65425170161703)) (node (lf 69825498701903) (lf 1053965465221365856) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 8265042150715703230492) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 14227767350) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 1103475378200330276) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 999913472794427424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 14227767336) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198023) (lf 954873077937373256) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 882780298318970888) (lf 2007251) (lf 2007251))) (node (node (lf 95117487743109) (lf 9060401206) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 900814489246040108) (lf 3154468903) (lf 3154468903)) (node (lf 8120967253) (lf 139654620758136) (lf 8120967253) (lf 8120967253)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 1144037459110920203) (lf 12013756563) (lf 12013756563)) (node (lf 104466222563498) (lf 1053952271081603124) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144037465621479582) (lf 1103463281693196296) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3457321) (lf 7010501420816051503126) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873428) (lf 85768618557468) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 109964384813188) (lf 123151745466422) (lf 109964384813188) (lf 109964384813188)) (node (lf 109412288176133265261609002) (lf 855775196920397862) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3277139) (lf 1071957877390688292) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 1144000075715018763) (lf 4630585349) (lf 4630585349)) (node (lf 1333088032240467976) (lf 123151745466408) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 123709085524113) (lf 8486484168583169130568) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523817079) (lf 7231871349203642138632) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1144019866924613643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 8265096202707324796972) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610379350219) (lf 1144030862041186388) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 7453250294686092181516) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 774704904525938716) (lf 1237015) (lf 1237015)) (node (lf 11732417495893667069982) (lf 1144030862041055284) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101313232) (lf 1103472078054785036) (lf 15101313232) (lf 15101313232)) (node (lf 3244337) (lf 882790193923620890) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 94561490010152) (lf 12819095707) (lf 12819095707)) (node (lf 1646665) (lf 139646433263670) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 134702926594110) (lf 1941739) (lf 1941739)) (node (lf 3440993) (lf 891813892429758502) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 123151745089547) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 139646433263656) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 14227898452) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 7305766411889671651336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1187857) (lf 14630871130) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 9150566939844758159404) (lf 11879686289) (lf 11879686289)) (node (lf 6241869853) (lf 1053968763756265558) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 7231817312605183361044) (lf 3162391) (lf 3162391))) (node (node (lf 12349259912) (lf 954848888547098652) (lf 12349259912) (lf 12349259912)) (node (lf 175926222913568) (lf 1144040757645852724) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418382426148) (lf 1103503964429336596) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 936838887815544864) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 426024) (lf 2886000675) (lf 2886000675)) (node (lf 13490512009) (lf 12885721152) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791)) (node (lf 3457387) (lf 882809992917844030) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548871) (lf 3375485) (lf 8781587035567761784900) (lf 548871)) (node (lf 88253503491431971867082756) (lf 1008911876090232872) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6376005711) (lf 9371981922920320254016) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 6493929528659879837704) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 9328836660) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 981879282806997036) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376054807) (lf 128657893703776) (lf 6376054807) (lf 6376054807)) (node (lf 14093884496544902398014) (lf 7010429357724455305228) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1812111379) (lf 128649974693899) (lf 1812111379) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 12885426228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 105784551419033653416149022) (lf 9150621011627589025888) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 7674638249566820237332) (lf 3244321) (lf 3244321))) (node (node (lf 10477894764999764770828) (lf 10469687324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 819254) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 1103486373316771876) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 7674593222366639472676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 85764591550471) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 819240) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 8634031099575349706824) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6125057697579801018376) (lf 2023603) (lf 2023603))) (node (node (lf 702640716170477700) (lf 123154362794038) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468967) (lf 8633977040986658373676) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956272712) (lf 1117009263874195540) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3318163) (lf 738667307118886924) (lf 3318163) (lf 3318163))) (node (node (lf 46732801122323) (lf 900805692213231644) (lf 46732801122323) (lf 46732801122323)) (node (lf 104465551409306) (lf 14630469684) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 738665113934135304) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 828753600967917590) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 8486484144393913319452) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 136347495612470) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 1103496269055787046) (lf 131407411962059) (lf 131407411962059)) (node (lf 3178841) (lf 7674728330355460833316) (lf 3178841) (lf 3178841)))) (node (node (node (lf 2483200005) (lf 9328558120) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 136347495612456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 8634085142770878251080) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7231889363602151653384) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 981894675969933319) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 9372062998708729348180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 7674638245168773726220) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044239291965446) (lf 900805692213329948) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575583) (lf 126450683002932) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 1103489670241091596) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 6125057707475405668378) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 11543085096) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 1144042956669141046) (lf 5436416071) (lf 5436416071)) (node (lf 69826438324327) (lf 134704134553680) (lf 69826438324327) (lf 69826438324327)) (node (lf 3391845) (lf 1071957877524906022) (lf 3391845) (lf 3391845)))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 59926672416805) (lf 94561624293420) (lf 59926672416805) (lf 59926672416805)) (node (lf 6241820741) (lf 139652204838996) (lf 6241820741) (lf 6241820741)) (node (lf 1007725) (lf 8191237149027105013768) (lf 1007725) (lf 1007725))) (node (node (lf 5435957261) (lf 819211) (lf 5435957261) (lf 5435957261)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1008926170010091610) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 747678904554356756) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 85768618295324) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194305118384) (lf 981890277923356726) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 1103489670912180246) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 891803990382395424) (lf 3408193) (lf 3408193))) (node (node (lf 15235063971) (lf 123151745187880) (lf 15235063971) (lf 15235063971)) (node (lf 14027399305) (lf 954868679890862144) (lf 14027399305) (lf 14027399305)) (node (lf 140203773485263) (lf 6272523563778688778248) (lf 140203773485263) (lf 140203773485263)) (node (lf 3285391) (lf 936856486981271620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286739) (lf 3473789) (lf 8191291228506517274698) (lf 286739)) (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449731147) (lf 13422477384) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 7674521149379438624776) (lf 1007699) (lf 1007699))) (node (node (lf 1400971) (lf 9328951348) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 1116987273641377836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232641372183) (lf 15704342628) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 7674512144379207122956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3422773267) (lf 1053962166686400523) (lf 3422773267) (lf 3422773267)) (node (lf 12819341483) (lf 1144019866924613684) (lf 12819341483) (lf 12819341483)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309861) (lf 8191291198819703324692) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 8338874188302428700867) (lf 17046683702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 891802894427799588) (lf 2040039) (lf 2040039)) (node (lf 3293515) (lf 7231916400593078714404) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 126455045701766) (lf 17046683688) (lf 126455045701766) (lf 126455045701766)) (node (lf 1513254010252492816) (lf 1008916274136924232) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1108019663920054450) (lf 7231862342004387381256) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 253969) (lf 139646432886795) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 119858310889516) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 8634058127770183745620) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 891789696731185164) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 1008892084880736284) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 15704342580) (lf 12953559213) (lf 12953559213)) (node (lf 53332689952801) (lf 1103489669972656136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 891813891356016662) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 1035913683048103964) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 1035947767908483126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071986469458690218) (lf 1103478677137915946) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3391835) (lf 8781541981979301953572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 109960223064104) (lf 10000343173) (lf 10000343173)) (node (lf 129204361732267) (lf 1117012562409111592) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107619411) (lf 1117002666804543560) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 7305703361494888349704) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 109960491728968) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 94564711579692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999920078253867210) (lf 1117012562409111638) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 10134659209) (lf 1008892084880834588) (lf 10134659209) (lf 10134659209)) (node (lf 17114325167) (lf 1035947767908483124) (lf 17114325167) (lf 17114325167)) (node (lf 6913024035) (lf 1103512759985618956) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 7453277323980437848090) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293649) (lf 1008900880973791272) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 8043681241621995257920) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 1103492972534120516) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359079) (lf 7674737338654227218470) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1368199) (lf 94561624227851) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 954857684640104492) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726246480931749908) (lf 15435874390) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 8191246156226359771144) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 3288604689) (lf 16644104312) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 8634112148975479734316) (lf 1466515) (lf 1466515)) (node (lf 15101304989) (lf 1035947767908565082) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 936830091722489876) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 7379562406379015110684) (lf 10537361555) (lf 10537361555)) (node (lf 106115490054320) (lf 13422362678) (lf 106115490054320) (lf 106115490054320)) (node (lf 13208400242012121219110) (lf 134702523695130) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522881) (lf 114361557975072) (lf 3522881) (lf 3522881))) (node (node (lf 12013887651) (lf 139646432870440) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 105559827857472) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1958125) (lf 5682263782215928414216) (lf 1958125) (lf 1958125)) (node (lf 3359091) (lf 999907981276201030) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 1008916274136809512) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448523) (lf 126457259802696) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 6493947543058389352456) (lf 679987) (lf 679987))) (node (node (lf 80999653353768227677749252) (lf 109960223064118) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8486367059599694495788) (lf 3288719403) (lf 3288719403)) (node (lf 6510272585) (lf 136354877866086) (lf 6510272585) (lf 6510272585)) (node (lf 140203706269886) (lf 6051225687487578062860) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161191059) (lf 123152013983755) (lf 14161191059) (lf 14161191059)) (node (lf 12819259563) (lf 981894675969933364) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612367) (lf 1144042956669141092) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309863) (lf 936831191234117654) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 954848889621086236) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940559313576148996) (lf 1035944469373550646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16644882632) (lf 1103503965503078436) (lf 16644882632) (lf 16644882632)) (node (lf 3244369) (lf 882806693040783396) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1089541) (lf 981870486713761803) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 1035944469373550632) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085573321) (lf 1117002666804428872) (lf 123709085573321) (lf 123709085573321)) (node (lf 958517) (lf 8781388844198808289288) (lf 958517) (lf 958517))) (node (node (lf 647179) (lf 981890277923356683) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 128654404042796) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357895706) (lf 9150593983432754987092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 7305649320498383061004) (lf 3227913) (lf 3227913))) (node (node (lf 14295474325) (lf 1116978477548240924) (lf 14295474325) (lf 14295474325)) (node (lf 35738356211743) (lf 1008922871206674484) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025212113) (lf 666609718516678668) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506477) (lf 7674737329858134196246) (lf 3506477) (lf 3506477))) (node (node (lf 4228112407) (lf 9371981903129110954012) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 1117015860944044086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 134702523875376) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 7231916401692590342182) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074117765) (lf 9060401192) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 1117015860944044072) (lf 15772016811) (lf 15772016811)) (node (lf 14698586323) (lf 9371999941716876279880) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 891813890416492552) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433759) (lf 1106006) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1144008871808516140) (lf 11879702701) (lf 11879702701)) (node (lf 999919527894007962) (lf 126450683117654) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178773) (lf 7674521155976508391444) (lf 3178773) (lf 3178773))) (node (node (lf 101165137297544) (lf 1116978477548339228) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356162593) (lf 1117015860944044084) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 1103478675661520916) (lf 15772442787) (lf 15772442787)) (node (lf 3473719) (lf 792723697592205344) (lf 3473719) (lf 3473719))) (node (node (lf 10625756967207516225552) (lf 1144008871808172072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13490512069) (lf 116561118134336) (lf 13490512069) (lf 13490512069)) (node (lf 110621361574202983892762670) (lf 1103503967784779846) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3539303) (lf 936849889374634032) (lf 3539303) (lf 3539303)))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 94564711301164) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510330671253) (lf 123159932829786) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 5534689831825006821388) (lf 1941725) (lf 1941725))) (node (node (lf 11879456909) (lf 116557292945492) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 442420) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690034775) (lf 9150639022727563657306) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 7305649324896429572116) (lf 3375389) (lf 3375389))) (node (node (lf 14698111123) (lf 864776897073512476) (lf 14698111123) (lf 14698111123)) (node (lf 5570601027) (lf 109957874253878) (lf 5570601027) (lf 5570601027)) (node (lf 15504007367) (lf 134703328296992) (lf 15504007367) (lf 15504007367)) (node (lf 3227973) (lf 936856480001851424) (lf 3227973) (lf 3227973))) (node (node (lf 29139809902627) (lf 5771804712) (lf 29139809902627) (lf 29139809902627)) (node (lf 981897982089117834) (lf 8634058116775067467840) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040730801) (lf 6493920521460625080328) (lf 16040730801) (lf 16040730801)) (node (lf 3375481) (lf 7674737351848366751806) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 8781541999571487998020) (lf 286725)) (node (lf 29140078338053) (lf 128649974431784) (lf 29140078338053) (lf 29140078338053)) (node (lf 1695823) (lf 1053947873035321408) (lf 1695823) (lf 1695823)) (node (lf 130857723101360) (lf 675614713043927048) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1138699) (lf 425995) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 11543167020) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653250196) (lf 139652607492186) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826438225983) (lf 6272559594774731063308) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 936845489248239752) (lf 123154362794070) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437260579116744491030) (lf 136347495350324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451415) (lf 1117015860944076896) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522845) (lf 7305658332095684329492) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 900805694092541980) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 704566) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 1103478676735262756) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 828753601907441700) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 704552) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 8043735289215570313288) (lf 14966972619) (lf 14966972619)) (node (lf 2007219) (lf 891787497707929608) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 5771804683) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 8265042159511796252716) (lf 4228243499) (lf 4228243499)) (node (lf 8120868937) (lf 1008922871206690900) (lf 8120868937) (lf 8120868937)) (node (lf 3260675) (lf 7305604284502109274124) (lf 3260675) (lf 3260675))) (node (node (lf 14161240211) (lf 136348770959460) (lf 14161240211) (lf 14161240211)) (node (lf 104466222563482) (lf 1144024264971190324) (lf 104466222563482) (lf 104466222563482)) (node (lf 9371954918371161129118) (lf 1103464381204840456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522857) (lf 7305649325995941199894) (lf 3522857) (lf 3522857))) (node (node (lf 990895282651873420) (lf 1053928081825906716) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 954873085387358340) (lf 6711590966) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176133265261412394) (lf 1103489671985922086) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391829) (lf 7305766427282834440228) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 94560953106443) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732491784) (lf 6711590952) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027399313) (lf 8634058121173113978952) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 13422362631) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 954857685714108460) (lf 1450033) (lf 1450033)) (node (lf 122610379350171) (lf 9371981933915436531796) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 828759097855049740) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 8633850931400998748188) (lf 47832447049751) (lf 47832447049751)) (node (lf 11732696719620923834398) (lf 119852807929908) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101296848) (lf 1103475376589717516) (lf 15101296848) (lf 15101296848)) (node (lf 3260721) (lf 891797393312579610) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 94561624227880) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453701) (lf 1053968763756265526) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726061) (lf 134703329247300) (lf 15906726061) (lf 15906726061)) (node (lf 3490145) (lf 909828290939273254) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 6711214087) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1117021358502264872) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 126458065109076) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1040507) (lf 7674701293364533772296) (lf 1040507) (lf 1040507))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 1008900881242652716) (lf 12953460881) (lf 12953460881)) (node (lf 6510321749) (lf 1117021358502264918) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7305604288900155785236) (lf 3211543) (lf 3211543))) (node (node (lf 12349243528) (lf 85767678771228) (lf 12349243528) (lf 12349243528)) (node (lf 106115691421881) (lf 1144050653250650164) (lf 106115691421881) (lf 106115691421881)) (node (lf 13134604253569890156580) (lf 134700240994326) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309887) (lf 999889283538255904) (lf 3309887) (lf 3309887))) (node (node (lf 11208532131) (lf 116553870114856) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 126456722931776) (lf 14027399365) (lf 14027399365)) (node (lf 17114718439) (lf 5682227753418909384712) (lf 17114718439) (lf 17114718439)) (node (lf 3506539) (lf 891817192172601406) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 8781650085962545086532) (lf 155659)) (node (lf 88255274378863047984037892) (lf 105559827677224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449747535) (lf 9150639008433912496192) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 119852807651339) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 1008900880973873196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839052823) (lf 136354475212896) (lf 5839052823) (lf 5839052823)) (node (lf 140204310388959) (lf 7231790286609372577804) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5570207763) (lf 136348502523990) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 981890277923356724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105785658228184424395685918) (lf 9371981940512506298464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 10478164982626875818004) (lf 119857237147676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 15435874358) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 1103489671851704356) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 8191102056431446442020) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204363) (lf 85764591550475) (lf 1204363) (lf 1204363)) (node (lf 127005338427555) (lf 15435874344) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040845519) (lf 9150539933640156676168) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6272631650169745866760) (lf 1859795) (lf 1859795))) (node (node (lf 774698310208405636) (lf 123151745204235) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600047) (lf 9150485875051465343020) (lf 7449600047) (lf 7449600047)) (node (lf 1794139) (lf 1144030862041071700) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 747674506507845644) (lf 3326211) (lf 3326211))) (node (node (lf 46732801187861) (lf 10469310492) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581245) (lf 15033172020) (lf 1581245) (lf 1581245)) (node (lf 53332690051105) (lf 1103473177297993736) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260715) (lf 7231871356900223533078) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 9150566931048665137180) (lf 2214846491) (lf 2214846491)) (node (lf 43435608825923) (lf 139646433148982) (lf 43435608825923) (lf 43435608825923)) (node (lf 131407411962027) (lf 936839990213214246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3227993) (lf 8191237164420267802660) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 3624206347) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783114616842) (lf 1008926169741606952) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5839167571) (lf 9150593976835685220424) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 7305676339897124077576) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 981894675969933323) (lf 1695889) (lf 1695889)) (node (lf 26941055115281) (lf 9371900847131911159852) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610245066907) (lf 1008926169741606998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 936849886958714892) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 10469408796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114341567) (lf 139646433148980) (lf 17114341567) (lf 17114341567)) (node (lf 6778806339) (lf 1103492968776024076) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 6493992588950267789338) (lf 3424565) (lf 3424565))) (node (node (lf 35736342749213) (lf 954857684640038952) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120453641) (lf 1144050653250650166) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 134705074077790) (lf 61030076833839) (lf 61030076833839)) (node (lf 3424613) (lf 7674701309857208188966) (lf 3424613) (lf 3424613)))) (node (node (node (lf 581639) (lf 128652189450280) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 864785690750517292) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6241820693) (lf 14630469718) (lf 6241820693) (lf 6241820693)) (node (lf 1007709) (lf 8781532959386884407304) (lf 1007709) (lf 1007709))) (node (node (lf 2214731785) (lf 15435874315) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 1053936877919043628) (lf 3557187603) (lf 3557187603)) (node (lf 14832853205) (lf 8486511200076538052698) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 101165002129428) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033136959498) (lf 1035913683047727132) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115624304824) (lf 1008911876090232886) (lf 106115624304824) (lf 106115624304824)) (node (lf 61029808365607) (lf 1103490770423824406) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 936839987327189024) (lf 3440961) (lf 3440961))) (node (node (lf 11476983971) (lf 6711312424) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 954868680830386240) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485231) (lf 6493884492663606050824) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309935) (lf 999906881764573252) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 8781650092559614853200) (lf 548883)) (node (lf 11074289796) (lf 13422362664) (lf 11074289796) (lf 11074289796)) (node (lf 6375989319) (lf 119860189937736) (lf 6375989319) (lf 6375989319)) (node (lf 1007667) (lf 693629111553441800) (lf 1007667) (lf 1007667))) (node (node (lf 1663115) (lf 136348770959412) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 1144008871808253996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510272597) (lf 16643981412) (lf 6510272597) (lf 6510272597)) (node (lf 140204243271902) (lf 8191020978444014092300) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 10134659219) (lf 10134659219)) (node (lf 12819341467) (lf 13422362676) (lf 12819341467) (lf 12819341467)) (node (lf 123710025195679) (lf 1117019159478976612) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 8781587009179482718228) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 128653330300956) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 116554004594742) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 1103492970386636836) (lf 1892553) (lf 1892553)) (node (lf 3342667) (lf 7305703376888051138596) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 1597587) (lf 1597587)) (node (lf 126455515504774) (lf 116554004594728) (lf 126455515504774) (lf 126455515504774)) (node (lf 1513262256791076880) (lf 109957874368584) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 991349) (lf 7305649318299359805448) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 123156845821996) (lf 16040468655) (lf 16040468655)) (node (lf 50033349713947) (lf 9150566961834990714964) (lf 50033349713947) (lf 50033349713947)) (node (lf 3383707) (lf 909804095509102604) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 85768618180636) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 16643981364) (lf 12953559197) (lf 12953559197)) (node (lf 6510321697) (lf 1103490769484300296) (lf 6510321697) (lf 6510321697)) (node (lf 3391789) (lf 936849887629803542) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 1053928081826021404) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 1117012562409111606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458493610) (lf 134702523826218) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3440987) (lf 8191291207615796346916) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074084997) (lf 109960491499560) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 1144034160575987752) (lf 11611234467) (lf 11611234467)) (node (lf 5839151171) (lf 1144024264971419720) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 7674638242969750470664) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 1035937874518523976) (lf 1302663) (lf 1302663)) (node (lf 11215841098488869093392) (lf 1035922479141011500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999920078253867162) (lf 123152013983830) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260687) (lf 7674755338759085572108) (lf 3260687) (lf 3260687))) (node (node (lf 12416376981) (lf 85768618278940) (lf 12416376981) (lf 12416376981)) (node (lf 17114325151) (lf 1117012562409111604) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 134700106776596) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7453340374375221149722) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 1035922479140667432) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899512329) (lf 900825485301841984) (lf 4899512329) (lf 4899512329)) (node (lf 13503516619794991923246) (lf 1103496271069052996) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3408231) (lf 8191291208715307974694) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 11543085067) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 94563771777068) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510330785989) (lf 15704342614) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007277) (lf 8781541966586139164680) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 16643981323) (lf 5436088337) (lf 5436088337)) (node (lf 29140480991253) (lf 9371981911925203976236) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832803997) (lf 1053962166686482522) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 6125057704176870785044) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 105563585773596) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 109956934729782) (lf 1597507) (lf 1597507)) (node (lf 13208400238163494748198) (lf 134701180551200) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3547567) (lf 936853181466918944) (lf 3547567) (lf 3547567))) (node (node (lf 15235113123) (lf 109955995058216) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 1053947873035206720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960177) (lf 666607513789169672) (lf 16040960177) (lf 16040960177)) (node (lf 3391859) (lf 999913478834339920) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 109957874253864) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448519) (lf 128656283091016) (lf 14027448519) (lf 14027448519)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887580933094851559428) (lf 109960491499574) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 8120967255) (lf 139653412798566) (lf 8120967255) (lf 8120967255)) (node (lf 3187075) (lf 6125012663782550487052) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 1035951068658057312) (lf 10403111059) (lf 10403111059)) (node (lf 12819259547) (lf 1008916274136809524) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612319) (lf 9150639029324633423974) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326247) (lf 6125057705276382412822) (lf 3326247) (lf 3326247))) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 1117009263874179126) (lf 117111478853827) (lf 117111478853827)) (node (lf 1925227) (lf 1103512761596231716) (lf 1925227) (lf 1925227)) (node (lf 3260753) (lf 891813892295540772) (lf 3260753) (lf 3260753)))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448521) (lf 1144024264971305032) (lf 14027448521) (lf 14027448521)) (node (lf 2040053) (lf 6272640657369000624136) (lf 2040053) (lf 2040053))) (node (node (lf 385031) (lf 1008911876090232843) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 136350985551916) (lf 12819226791) (lf 12819226791)) (node (lf 104576584816600607743361050) (lf 1035944469373681748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260681) (lf 828753600296828940) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 1144000075715117084) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 116554944118836) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958095056) (lf 1103463281961631756) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 738675003700281370) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 9150638988642703196188) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 126450683117622) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742821) (lf 1103489672657010736) (lf 7315742821) (lf 7315742821)) (node (lf 3277151) (lf 7305703377987562766374) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 119852807553035) (lf 13221601413) (lf 13221601413)) (node (lf 15771984035) (lf 126450683117608) (lf 15771984035) (lf 15771984035)) (node (lf 14295916739) (lf 14227783764) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 704523) (lf 1695903) (lf 1695903)) (node (lf 12953460911) (lf 8265123224305089069100) (lf 12953460911) (lf 12953460911)) (node (lf 1810525) (lf 128649974808662) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 6051225691885624573972) (lf 3195157) (lf 3195157))) (node (node (lf 10067542152) (lf 1144000075715215388) (lf 10067542152) (lf 10067542152)) (node (lf 175926223028272) (lf 126450683117620) (lf 175926223028272) (lf 175926223028272)) (node (lf 1053968771877191842) (lf 134702523645972) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3522871) (lf 101166075904032) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 3624304680) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 12885606464) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943847) (lf 1103496271471706186) (lf 16040943847) (lf 16040943847)) (node (lf 3359083) (lf 1071957878195994672) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760605864921497911300) (lf 3624304651) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 1116987273641361452) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364932) (lf 14630551642) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 5682263784414951669772) (lf 1941693) (lf 1941693))) (node (node (lf 14026940557) (lf 116554004594699) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 116553870131252) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825498701915) (lf 9371999951612480929882) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 7674584206371291693076) (lf 3391773) (lf 3391773))) (node (node (lf 8043492070650799079562) (lf 9150449837458353291292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 1035937872303685686) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 134704133701664) (lf 15504007335) (lf 15504007335)) (node (lf 3260741) (lf 999906875724562464) (lf 3260741) (lf 3260741))) (node (node (lf 55528894275619) (lf 119852807667752) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053955576127045770) (lf 1008911876358930496) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941713) (lf 7231790284410349322248) (lf 1941713) (lf 1941713)) (node (lf 3408249) (lf 8191291221909447508030) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p35718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc3c24401812e10028adc07507c2456a8aac37f22a94616082917ea3071e6421c51818f0a1e464058790a2ff025415880e2a2fb01a406286d110121ae403f8007043545ee17280e2a2f301941d250fb8d0e14423c3c0c521f6052a36ac0c50da21b5440487fb0d721e1c03e80090765101604b8404a083410421c517780ea0acc071517587aa10ca8acc06922b125d61ae8974a2e71084295471d86061c728b8c42f0a5545be1819118a2db195c8154401883a10028b5c03f014145a62b885da8db3031436c91678f821fbc2ed5163881201a41bf9162a2cb01a48b1c3cf0769458606290b30da145768ae80c4a2bf025c2148400a2bb1b5488d807ea2b7162c1e05159801201f236dc6db0189455e034814aa2ab16841fb503f8a6a40fa8a9d11b0f391a9603486a4a2a31b44062421b843608aa3fbc8110fee187a8a7c52d08714536034823d008601ea8a5c2e306e1452688d8744a20703bc11f829f0e39438e1ae82daa1b314d421c471d80d2438c3e0871d0452005400390d8a1c701a436086ed22051d963f68764a1bb031486e81dc8d43006c06290e30d411cc63e087308efb1fec3be514783d20a523c6c7690f191ac635880c48da71b4c06250e5818a43940b5503f818a10e481f86d0a28b03f41745143a23a075a8a0c06901ce027403e913fa2361b2289ec111029144ee270845509fa12ea861c0752185092e046824aa25318dc89450a1859a0d92391d0a10e4544e6374870ca26f1e8c3b486ce877701dc20f8383077544d639887c10d9944ce07e828705d1444604880fd050e4442898c8010edd08c61598230a25f1984896c6750ffe2044407512b8ea21c963f98724a1870acc86151298c8a1982893c81f0f6b20443da480190062002892c6d9018942de22185468f4f20443d3468d8c9e1404346481b903a206c85b46df8dbe202c35d51238846038a890c42f0a4d447e126872b818a438c395472990121ca238cc7fb0e314476386911b8ff61af288cc06b018a43ec0a7511781f2031288ac097080142d631e82f9216a1982057c091015d1b1e40586c6a193432416b502b8c3e19d481587f48d6f1adc34651138c6e1adc85b50cf8aca187c86787caa2230174055510790161caa87cc06d220d1c5e0d78185018a027c358c6d110121b12356c78d018a1ac436d469f8e2e1c7434f86ad0d721e2c87c510f8daa0312352c0c50da21b5434f86a50d721e1c87cd0f900fd44361bc80c5076a1b54885c7fb0f0d442638e87c10f15441e0f2822aa20b0dfc24a83b8a20701ec0028148a203015c82450ff812e107407150fda1f60312354c6a901891ba63fd86e8a1f71ba43fd86d48d531aa436b47498d5a1d2287cc009076943de40486e4a1eb165c04250f380d6010c07790f180f6431e06290c70d7143be15f90ed80ea08c237bc7ed0ded1bae1ed83a48d531aa43758148815b024405650d5a1aa1c5a875c1b7029143a640487168de7202c37950e790121e0a872c6f321c7202c36950e18d3e437e38481d8a1bb431c38450db81960ba238dc6eb0fda1c6a86cc14900f6435e37290d590121ae2869c70b21a3202c36f50cf903a1fd2828c09720a14336356871ca197207c3f0c8110fc1086e38e80c50d5a1b62109c2130046086a864c0c50e82431e40486d0a18b01d415f90c383ce08c2860c07707060efa85fc0250072084281cc05920711ade40d86b7101b203433a50258c8a40923afc5e70d311ad635a875ea17b07c40f98634a177196485cc63f0622199285bc645214942d63ff874d90221d32359c8010d661dbc1af50b38d3e1e6421a50b181c214a2857d055007542b60f4805d042942ae328868c8ed71dac3abc81d0ead42a62e28682a14f074c1b050a58cce1a32851c49f15a91d3e3a7836121431acc3b7509f903620743a5509d85f6415e33a90570e9d426e176909984460c223fcc7f90c3d1ece3d9881d0df9425e32c8698a12b19f42a35093903a1eca848c7b3103a1ff2847c6b30eb60c2a846c61f0f6e200c3fc508b864e0ca41798260a113200c3a7508786e2421617382df01c5420e2fa8682a10300d401b855ea0ff07dc15e8260a0fb0cdc341507b8572098283cc651067e0c2283bc021006e0e8a83ac1eb03d20caa839c327065602540f482bb04c141c61a78326a07b0e2c81e506f812e10941c58404a0db0cc4195506b8196033c29150698856419e0e585228ec30a8416c83470e8220243b05065866a1a0a831c077077541863f686eaa0bf0ef42c3c57d0b0e18d282ec1cb02a5416e06a80db0075416633a87cf20af200c409505583d607b431a505380ee10941dd5051884e1012827c6590a41413621780e2a097102421b504980e20fb404250478c7e1964332504580e20404042504380e20fac04250418f0640fe4048798a07b025c21283fca07714f43415035812e0e1481a4525883e01dc1ed83830779148629280df0a4140e6038810307d2021281bc071083e0f8c1de5035883a0ff2819c41f07c60eea818c67506be203c408876ca05f12e4816c6750f6640ae40e880ca05318dc3308565204f1ffc3e6c8110f9910f621e844501c54096330868b0ffa408e40e881aa043049c0bf501f88be118401d423983de0ae411c501d89c219ac27e84550971406e80d8b7709522e9280dc49f09422dea80cc2230485) (ReplayFast.packedGroup 6 0x492e02f80ae8bef17dc34151b78aba46da924c4af0a45491e21085288b1f00dc08d811d078616362c6858f0c694916342852aa487157c31a524189ee1a0a91fc38f071a18d2872c08d054e4392395c08d054e1caa91ed0d5045548ee88283a2a473107c1de5237891a052a91ac5e90d2d48ce0f0914d21aa08a2918c40d0f9148be82b82fca45b01cc0e480e286d70dac341522b807e0f5490c522987b201f4913c6c30f4610e2912c6010d05488e3b5835ea443016c057521f8bda1a5a86fd0f721bd48762e2921b8bc216da90cd1ed00f9485e3018682a42b0384225521380b602b2908c34d01c5483e15a81cd232948360e6904ca4170de41d952098bc6038a903c11702a5448e0e48073224548162b683bca40700dc831520183b2027c8ffc6c70e1547f621583c2a09b0b0c82651fb88560f028fcc6e10d9147de2e285b8a3eb0e0c8f9c42b20c547c6816901ca3df00fc03d511381ea06240239112a3db1aec363809e88771e8c21d504982064122889c267222547ae2279196a3d30f8483151e7883e418a8f2c2f923c71d343b6835ea3c314e40ec51df87ba418a8eec5830785476e0a590610d4d476620f844a851b17fc341419d833a1a0a145c28d05161a0a8ebc0ff033e02b28eac38320c5474e01c83a4a3a318fc34151cf80a603ec82451cd892a053a8e5c7c921bd47262388132a38f1b8c35351c587060f0a8e1c1e50e5209428e0c56d078546fe02e80aca333446c03f51978c3e1d2a8bac41f078545ae02980ac8527171c148428f852619fc14751658d2a0b0c1ac5157a0b215a28aac0ff0159454607f80aea2830e0c1d351358b8e0a52889c09d226a0932884c6750eea0d82882c389070e18d2881c40f086943ee18490f58eae1d2a879d10907691ac604486b0843701b410d46b78cce1ada82fc07720bd1ab620886ac8d3f01bc34f50e3836243ca86cc0f322e942ae20690d8a0bb0a848715025811e455240ec41b21f520662099104902f199c889481581124502409c6672049204603890f4901701dc8cc480980ee465a401c1b122ad1fee0d891028ff3102c8b247f5811245aa3f9c06104211fc633390aa8fdf01cc82e407f80d201fa03dc06900f501f6034807c810301a404045ab8cd216aa2d3c6690b4d16a633485a88b4b19a42d245a38cd2168a260c66b098112f633584bc897319ac25c45678c72159a2b4c6390ad105ae045816a845301b411440a181120282126c08d049905b6045816c82df022c0b743b580de0ed204ec08901390fd604783f4876701bc1d943b980de0ee21dbc06f076d08b6036822c845701b4115414f80d6053a0a5c06b02950536035814c829301ac0a443f3811e0fca04fc089013d028e04480a285fb18f417e42fb8c7a0bea17fc63d05fd11d631d847485f318f417c4251811a09421fbc08f07ed198631b86608d13199c34444bf8cd612fa25dc66b09751a2e333868a849f0234127456b8c7215aa2b1c6390ac5159631c85648fdb200c3fc47d990061f623adc8030eb51f3e40187ce8fd320443fa473790221cda37fc8110dfd1a8e3fd86a28f5f1fec3d746e18ff61b823e4c80922a11e3e40487e88eef20243c747758eee1dd23aac7770ea91cfe3bb873e8e4f1ddc39347078eee1c1a3e3c7c90f8d1eee3e487ba8f531f243d447058f921c123f2c7f30fc91f6e3f987da8fa31fcc3e8461f903a187a3efc81d0fbd1f5640e87d48ed31da43f847c38ed21f0a3d1c7690f451e063b487808f831f043f747158f821c5222dc7ed08b51efe3f687be8f631fb43d8470f8fda1c3a3bdc80b0ef51c4e40587128ceb206433a480f902e19d23fac80f0ce91e9640a86748d5f204c33a461f8fea187a22dc7a508b5006e357801a8d571aac00d46a78d4e006a351c6a30035450e0778069228546f60dc82a7068943ae088806b21d546e60d791b8a2b7107c8ad423180ea08c289dc66b22751a36333868ca0ff025483f507b812a41ea819c07720650ff604b83fc87ff025c1ff4403812e100a11ac075046908ce03a8232846f01d411b4261812a0982240c64109010ef603b83bc82a701cc0a940ab812202aa058c0910161121e320848689071904241447f8c8211fa242c6410909021603880848ccb18fc3325021812640820bfc09302fd0efe03b83be878301dc1e050538716414a8ddc057208944060819100847301d411c51238586448a8a1d14300f546e6045810d030605aa8dbc55b007546d63a8873b8fe61cea35ec6bd0ff61d1487151b3847e438a0d1c335052106860d18681034146c615080f506ba0b528d7c23b05ad44f60dc806d060644f28d6c35d05b146ae3cc8436a22f0a8416c43c380ee0f0a3b1c6e90ec543862f0869c8ecf1f043b347978ed21e5a378c8090de11b4607a808f222e14e487086d08dcb1b944049182a35300dc1d451a78126071c8ca51a58a7210ca8d1c119007546861029028a31b01d48c6519f80720ea2859c0cb019e14aa3c1d0b30f051cae3958250a33b0af42f944b780e2015c04244b3896e12cc81546d78842181a062c6d70189445e20491168e2f03a438b519b8056008c8ccc3e50109465e082841f01c5465608291938842038a358c6b101411b8e3f686e2a323098c16b518f86ba075a8c6c5850465462e0469118a313439c35c46ad80d2023c3569162a30f)) (q (ReplayFast.packedGroup 6 0x3ad2753c18903063a9a97cc6450d11479618182ab21f9243e42a84a9093a243a6fbc0db005a47926fac37f07e50d9e0db92f881b3036406b836706b137a63a682f89bcf379c6fb8de5030a37d26f3cde71bd2061c70b4de78312060c6f352598412170c2b551f9813e47e409951e58b8a0ffa7c5c019000e49827b6c3332745234e2e19330913b0cd4171837490ab21542cd889c914b0bb48f2489d91a6229403b8071005a007444e83cd07b20f4c1d28e689e3f123c78f4f3186f24962469c59b11a53c6e7c582411f7d234e452890b00ee01d446985391eda01d403988cb091e3c6a485c07700ea01c41e683d91c8d229642a88a501b603242cd844b00ee01d403980711c923cc44858fd4a72b4e544698499120d4e5624b84a3119522b68cb82f890ab218c42a849d10b922969ca8595115a127445253958b2a166c9ca491fa64a0be246bd14905ad22b64568223123d227644e859511ad21562cd885492170f4424788ca914b242c452822310b94eae116871b029d4ea619f87f1274f0d7c9d2c775104d4e8e278817903494e8619d9096a73f09dc174539d869e4e6e1978370a73313c43415397847e08f47c95395913a235e11188d6a72708fc7ed539181b60324225538f89960ff29c6c67b2629456635f8789079e45641d9434583660d129c5c29f04351a7e34f822aa71318bc31981f8a70f0cc4193538586f20f241d95383934a127c4d8538183c24dfe156822aa6fb13dc23f537b886646668cc879ca6f3416c1de5377885a0ef29bac58b25fd4dce06780cd0d2a17ca9b8c38507f94dbe85e90ec8f2b0fd42eb87c10f294db625a816ea6d706dc088814ea6d301ac0df9124a6cf0e4c31a536589a240f29b1c2a504594d860918152a6bf03ec04242cf80de15c404785a103ca0b3c115935ba6b61c7a167c2cf26bb0934399935b8ed2175a167c2cf263b4c742eb5359885216b41c983fea6af1e943f285a2a6ab00b400e90b707494d4e03a82330062038a9a8c7b303214d3e1978682a69b179c32e8696a6974c9417d53498c360bf29a3c399268b15342b1534389ea150a9a0c67f06e1488633f867d034e48840d252afa1121f3c95782fa8973138427f84b8a35300848d442758b86080c1668274a67f0cfc1b0533d9f723f1c2d08fcca6771abc84482f8a47b48f403f533989f614ea99bc097012a18a48fb53358caa1544815533386761d7e32e875ea663080c2b5532f8a9618e4815532d812e024c27884d8a437171490d4eef8b961a2a771ceef1dc60614745532b8122007c04a803126294ca60488095261e0a3a993c565264b1f443a85313866a024404a82e326254c8e17682faa6430cdc986531f825206a298ec7c122494c6e77581851d054aee95d8674a63315342b25317812e024c27793168f571d543d5531788ba136a108c01f006208422bdc57b0c694c5610b8296a627172414a5311852e4c3e00f8031042d4a2694485a4a437025c04a921aa11f423c41053058eaa4c1289fc03f00fa44fc3fa530d8122024c27a81a69d5706240c18eaaa6171fb441053098d020dd2983c5e10c0d4c16403866083ef0acc97f41f583ea07dc31a53038c6a07dc1955301811a0a7489252ff83ce08ca97ed151067202b28c0c41106fe0ee48c083f6a5f710541bf857107714be60888786a5ef023c20987c8a5eb03ac07a8de8a5e714cc29c8e789eff14c429c8f7ea5e3193434552ef885a0f02976c5c50b65206e40d87fca04f409c33052eb8a9a15a2974d2df01c6024c1955257a4ae0eca893d12709750c3e1fe85ba860f0c1c308830ea5cf00fc04f52e5896a0fca971c5a107e94b86088816aa393013c8e445d98b42176296fc0950576038a36fc3d708e21b7c03e52dd8216044473f46df8dbe04ca96dc5c9015d4b663b683608f0f01ac3c352d780ca085a96ac29d03c6099412652d381c2033c119802301094b460e1811f02a54af621292bca1fb06c487e814ca59f42243b752cda59a0dd295cc4f325714b369078546a597152c2b252c98faa1f2a867c54b219d4b1e27a8540a58b13cc34152c389e611fa960c2bb06b14afe22e847ea57b0e2c1de52bb8e0e064a95cc5470a820dd4907836ea56f18fc1d5c3390b921a0a1d0c3a1004a0eaa95ac2ed0eaa0be2959c4ef08ba1202958c5bf24ed4abe30d85628983141c26052ad88ba12122d3c80d0fbe169a955c2ed067e0c2a954c7a50fca16a2953c7df0e694a9612d906ca547189c34152a189e24a7294fc39708fd4a760bc84d6a53713fc25e527389d249ca94cc45d09a945ee16e917aa52f0cc4341526b89c649aa94ac5eb0bd24a4e07184490a854a462f580e2a51f44c41b0528d827a1202945c12f03254a263f287a4a50f0cec1b0528584b616d2941c25b06494a061a7927aa4ff0b8c303527d867649ee2f08698a4f307a41305277811e023493652758d260c9a939c08b011249c60e98190a4df108422480e2a4db15342d4526b88a212fa934c06d0f16442c866910f002208aa933c0210421499602f80aca4c7018410b5261876a462403f525f831202721a2c2a106ba0d1292ec5570b65496e27a81aaa4b301141e583b524af462403e525587a20f5c7f05253804202b2928c0930a321454071802902fd133e2679020a3ff02748ff81d8a49f0404821c05920854936076804b0141) (q (ReplayFast.packedGroup 6 0x4392395c1b90e554f4e07993d29c0303a4700538d8cee4e328acc0f322b1506607781d886930a9c1a45251838e49422c7c42d0b1d444e14e91128d5b03cc356504d812241329dfc5c7277d241e0248906921701b4485536d83764db29a3c5bf268d4b6e07f92daa82f03b404f525f808e497a260c45509814a6e270929aa45703b4915424b854e092a855c0f72155417607a905ca04b1044812481d8382207240cc06f1031205601f8814902718dc409540789e2501a9f8c4ef27e150560f88234a79f01949e753c988124f229e1c1c72785504e0e39390a77303f49dc5001808e4002975c5bf25d54bd607892f4a8230cfc3f85165839a459297ec0ff25f9503e080880a8feb039c3fa5071865e41c29afc05326bd133e0e384cea3af016c8eb507f8b5e41faa06d3ff281a02ba94ed11507fe0e4494e540d8046009413080e107fd502e33e86970d3a18ac19084d6a81315c434f540782f21362a02c67f0cfa500e0bc940189ae18cc19553ff819a033c130803907fd49de93b8886a7fb10bc9fdc2bd01c54fe633387a4a7ef18b419253f5841209ca9f9c8010cc14fc60bc93caa54f079c876527791da17242de8089011a21dc2e2820911e209cc9539276a7df18ac33253ed8f9e15929f5c2030b864b2a9f4c2b3046d4f9e10185c3048a4b2c3e68720a7cb00d401082168dab1b54001801324ad4f8e0f38234a7c3435c03e51b1a40e059a058c0ff01613e2e13291b08d3f3e2c34f53df885e073434a8526a6c707949b153dd80c2050a9edc4f309014f660828544a0e70cac13b9072a7af2c84615812f130d4f561cc8a16a09b01c407d904ca7a70f648d253d183c20aac114516b81f645aa9e7c277279b07a410a53cb88ba135a9e4c37b07e54f161ac832f065543e62c19376a0f707bc83d4f1b9e3608fc87c53c3884e13442934941a7864f144a0820512894f16100820312ad4f0e4948937041224aa1d5c4f507554f060e48358a77f096c14853b984f64ede02f80aaa0570bb4815537f8ae24dfa9dac6b900f54ece1e38e789c03011c700538b83c24e2a431c1d910c61c429cad0cd04554e46268817ea6ab06c407a87869e8f092c39893008e2b176c1b48f46841f1c5410752f3837e48ce24a814aa44b3cf481a52018c5e16d28e1c1bd266143e611e8f96a0030624074809e9e8f1a141ac4f3da5660e8a75ac6e10de938060c4920080cf019c09493b29bff011c0748eb49217022414f80eb0db51fee18187fa920f09ac05048fd8a1a1f0c37748638f4610da42ec33302fd032607780c88fe71d5417f40678fe60f14016801d00ce13d427983a3005200740a1807700e2217470083d71e1d21761e883c91bfd019e8e18066819304447a340678fe6019c27d88630a8a217406483c500ee01cc9ca83d707b2400c79e847d091a23f242ec4fb0a8a0f14038939507a20f3424583c911fa11f473547f380ce1fcc87c885d120e13ec03883cd091614fc800490780ee01c427d80731ce6384c298848d0a7e241a42ec07700e60f4448583d91e7a3f8c246885ca3ff03c411f829f0f921e1c35c800500f5217611f885ca1f343e48e1c3c5272143e60338e2589f615023f9c7f30c0a218e03b886307a20f64789486380ee01c49da8e008fe7019c27d807100563894302853f0fe6218c064848b079a400648385331c55218e1e8807712164ee411e885d093a218a712c3c500ee48949e293c90c0a0f446ed83d51ba5032627d807700e601c471392f31c261234483406780ce0f44064492383ca086a06bc5c304120bfc992856a81934ecc4918067078a01dc06483d707b2035c801490f854a43e23f9c2850fe5032603980710192059206cc23d2465032603383d712464ecc487853d1c4a4d5407885f90a7a036c03b807500e600b47bd8f391fa2374c80387fb060608fc14f80c9051a3fe476980d9007e145418a807b07fa3f6435c90010b42470a712c60500ee4d5492a490f878a01dc1eb93c12009019e49193b3078a01dc0388067121e39cc1e980d71cd1243e03883c5079a0f2406b8e6a9037206c89440d7a77e151a033c92327664f0c48783c50a7a01dc038806701ae4f240648df3079237c206bc02d003a0e92033c3c500ee01d4038802d003a019c72383c9074a3912033c3c5005a00741d2807700e218142fc806701ae39a42b88e6e81af01dc03883c901ae3952033c07700e218142fc80671c23394c1e48e5480cf0264044807700e601c4033829f25ea035c7348e111c4a39bc24781b108321e1c9d880170771035e038809925ea01dc039802b0792012c7098e270362035c8ff826304d61fcc71b40d781ae01dc0388029003a06040c281431c3e133c96140c9819200749db53c980ee01c469b83c91a694e2e11d938aa78f4c1499153c5805a007432083a6a7870f1403b80711cea0f2473693c18a824efe016801d08fa0e8a8d5c7c923554eee30882fa9247243c42a93bb12454ef63a69322a7771284483490b80ee01d44858fd4a7730f647d853b7a5fa0a327a3c1851e8d4ed61e68e02a76701c4039815ea7631e248859061221e003c0a5490f8a5a243a9d7c7510e4a09129d6c54d0b7e159238bc08b0e2d4e8e2a58562a6630aac38e51f98e9a0bfa7a3c089007e027c36486c522361ba43e4807b043e052275ac18923f13a9e7538f47030e) (ReplayFast.packedGroup 6 0x50ac097863b28a632525e6cafb28822f32a29cabd245f328c5c882090cce0bb4917543584920fc4a1a54418412525aa1ac669025e18eca0e89a7286950ae64a85c31579269e2e08ab88b4f232c83d8249297e0fc4a29942b134e18ec65094ef283a4aa42d389b90a9215442e584f102f2510468b5315866605e40d349a7a856092498a94c1134d4c562788179262953061f882490c7652f6a0e8992a883164c31584d6a857232ca20945304920fc4a5d942b1941514e9ff945307fe00e41c8826105620af4303859b089613b48e8831b09ad514e070944d85d25122a15c18104920fc4a29944d09da50aaa26c24907e252f48e8831b09ae51341c89292a97b18eca0e8c96a8a714b4124944d87e218eca0e94cca8830fc412484a5030218eca60944109da52f2a20c4a7093618ec12483f129965074a15853f088630daa15d4f128554c5631d83f109ae0e44a5e9293a9fe0ffa465c8cb09be0cc4a209315289a514c1aa929328db51b44c594c589d2318aa36c4e709d6264298ad4410662232c26f91d107e251b4a7c931518d231ac5ee898b066219cc2748c6318da5384313832518ca0cec2a691290ffe201c3f087750b460d7c2e582c70c0e0a4414a8449237d51b6a2088cb07e2092419884df23a24c546348c6b18da3194a36926ca62b0cc426f91d109d6266424d898c91970cc404b9441298a232c8e884cb06520cac179931529f6516c1ff802d004a45ec10b8290a9f753eca7c8358a62b032c06f83ff004a02b498a48cb91960cc4a2094c529f654149fb83572526540463554e585da5392a83c1d3221154164658c6911962ca4635863d0cd231b463285bf2859540663194f7893e317a95dd32505f94a4e04b84ed28b20ffc016929291975314a7b92bb119553fe20e853e9197510419894fb29fe13b4a7094010c4e05ec19288cb194153fea3d8d10a57753dca2092bb298e2642a5bc5bf17c94aee334833128825314a7d809729fe13b4a7094010c4e05a40bd83252a0a232ca7792bb01320a54a5b95009197126c253853f083a110c22488cb25d1541659b849b094e14fc2218b1aaa0716fc59855018a8610748bd54ffa9ee323ca7ec49b18e153ee06680e105ba0ffc14a8025015953e6171944905220a541ff805d0072085aa7bc4a529eb125c63c54f3867e51d21b1c7070eea074c198906d064a05a419d927106c602641638294a9e316fc64454ef8b7e325aa76c5bf132553ae5988b3329d317349ab54e78c8e19829e3c647278d53960fd82f8a9c7129464854e189da4a5aa24c41d2891537e59b94dd894a2cbaa6dc2052595269624d89a4a9b30d3ca26869b0996535e3169070a9ab0fc4a5d54d3883a0ffa30ac7530eaa1ea433a861508e95346a0f8474a99f129464454c584920fc4a628c65284e31a2a62c24906620fc4a6291d109da5334a138c77092e3232a66cc89092e31caa62d4c10c7a09241f894c5284e3284a65d4bd2993126c25384ed0a7e110c61d54c5a9820fc4a6294c789da1502a62c63d049252f4a48d4911a0d530e68d849b19bd53061f88249297752ec59a54bf871610941ff54bd894a126c66c941d19ad52eea138b30a88313c40bc9440a7ef4fdc34d54b98b964d5aa5bc01d00564c52a5ac6690a9a16fca59d0590ac94d5e334854d0b7e4d5aa58ccf1093e334aa57c097203e11fc2408385027200eaa56c641252d51962e69464a8a3527ca2854ab81be0d625fec7ff0f6a2ff28d1c09708fe12041c291a297fb2ff480e8bf6a953140466854a7893e338aa52c38508fd528e19a91d0a9431f8c3e79344a93f18dc31c8b60a93b12a42508cd8a937040c0425499889e1fb2a4bc2ed05f9036e01680daa92b127c654549384925072936c5bf24d9524624b8ce0a91f194419f868aa91b192c330548b872e4d1206dc0db080952263dd88250d11521e8bd8606a90b19a42a886470fee51c2a41d02d24d550dea1b8820a903126c2538c3aa8ff12942538c4ca8fb1294a3dc49b19b151e61769197264550e632685cd0b5651e43f2833b287151e622886690aa219342d587e30fce1fb43dd82eb28d249aaa3bc1c3023e05faa3ac74f264551ce333942c934f126c4d354718ffe1982a37cd2319fa199ca33546d8c8a4fce9f987e2a8d71fa435787ff21124eee9dd8660a8d305a49c35467a05a517aa32c5070762404aa31c74b05f1309624f84a9184951868fc87fea8bf114425c509188a212e43229090a8bb141c9d4545b8cb248d2a2cd44b2469515e0e99455a6464b3c1b2545386ae5132898c36522621982a28d41d16b22d8424f8b4aa89f009410b5091a1221982a26c69b2897188434154498852181aa23d1b102c951161708298a66b0bb499a5443876215ca2d5c5510b9a16aaa20c4d70c4a4a5aa1fc4a3092e30eaa1ec75505f550ee3f2943990461a2aa1bc801225150d633a92a90eaa186c17d543385da1fb43f154318c6e18ec5a1542fa1124c8aa16c7e90ffe44a2a15c6690c7a507435792a9197226c4844861b025e0bea87ec06b21f94aa633492a8a853191481454278c725072a12c1d3031d508e25184971635508632c869a987b128c25284971879360629885391b01507633485bf2839507e30e82faa83b153495452bb8c7604bc95d45a78cd2169aa0dc0f326f51e5620a8794859f0a7416750e58372)))) (q (q (ReplayFast.packedGroup 6 0x60488a841d085249fc201803701be0384198898d04922a7c27594270c7631fc25394391836165c6494a9fa84e3262541c16905d60caa4c6c17f12e1262e9f68b5528be2d6a4b8c35906510c5e4b88c69062e172454f89711316263418b897118ca2a0c10485bd170a0bb46fb9435298937de334863d2675356e3f187cf25952a0e2e48ab0931b2ca44b8c3170cfa19dc4b88a83131a51f4650498d862e25c494e867d0cee2a0c4c693571ab626649a68df70b7a025ca00854d04123ea294ec67d280a4a74214940a9f5326547d48962a803500c4c94d5b8b922afc6fb8097283a19a46fb8097269a17242de894315762a1ca008d5b09ce2adaa0ec5c9128a500ea0094cea6af19f433b8a83269a0fc49ab54018cfa2a64a02929528154d5e59b8b31129e169ca0287ff0492532298acdf70b9219fc04b869d27ee10a42f593ff01c52a0e32c942128b61a5c1ff93590722135c18f8634931b13ac334831712e218ec2e4867f0cfa16f41f8898d025e203c357870521122a0ca609314955f0bb45c94a83825e13ac9a6863b280650749ab82490b9650049fb869702d20d3c32c8a83284a4c8c5578a8f28a7110c2a2498d89d619a49a6863b0b7a1fa43ff85a7131925c618b85c9153e25c44cb85c90b7a13ac31d8c95166a04bca2954358cfa15024b8d51912e20c5c2e48a9f286a0fc4a7094cd132608244cd8645132615342de9028a9c3264c2de899529f61f8c3e793eb125d53362ca8998a86b25c4a8c83170cfa16f4a669435041204bc27586690c761fcaa1ac4eb0cd218ec1f887a50fca4fb4a1a94e0a99b172409784eb0c765332a8cc3170b922a7c4b885bd128604bc27586690c761abc8449323150d545e10289dcaa2b279410194b492e30c5c2e48a9f16620fc44a784eb12e1544e2e48a72a9d714043444a9f8cfa26dca024a9d8cfa53aa54cc17b06ae135c315869a950704bc334863b153e2a745418a992646192c2a891eb85da47aa557d51309361264557551395b6129c55255118a96191c814550f85da195430f550b84460ec47df54d9894a2d6aa64c7e124d9510e2a885cd28855256a4a8cb8a9734c9417f5459893e2cea82bc49b094e30d2792cbbd2a122bb2235c54d0cd218ec17686512a0a1d443a587d10c3e11ac97548cb8b86415a338c63f269d168e32c8696862f232c18b86711e4a31a44d383f128b231942a68ab1170a168c6355459934e4d34632854d1562319c5c2942d84123ea632a90289e4b19c45944d5b8caa18e4897467191960c5c6ad86711e4a265c1f88d5b269a3ea44d389930a9a250c4b189990b47082417686590b460be27d4c9931f5250b432389949f53269c334863b0d5e4224a8589429e4b253c6adc4f10666516494e4671862e3c9446586711f5204bc275863b192a50ac0c08b91157a4c8c104940d0eaa0ffc33a8039006e009410c81431ab551f6a64947c9f53232c18b867107e23ea4a5c45a38b461d42a5cc9a70cd204bc275863b0cea1d54a1993570b961a5c32c9323172550ce0979314a8074c8c5485315a6462e327d4c9a70cd204bc275863b0cea1d549918a8729823e9e24d8ba68ce319c459a4f25865e5362338d34d07e219c4275863b1319168e3f286970b96168a4c6cb3716621964a5c86968ce3269c33484eb0c761fa43ff85a7a9ce2cca18bd3151196169c3388c6d16522ac463484df297e3194104898d18d618fc8e8934f17ba50341ff8039004a0e4410c84d718be0c5c5c292d1067e3c947d484951f4d263663282090a9a19cca144671a80613ac4a7940309d6266c4cb84df0cde19cc33883f113261534a8789990c7e47449a7940d07fe0e441c984d7131a0c64227864f0c6a196c4b1943329f5543e27589930c8a50b62758943041215343399028a62b4c54a168c68aa1b18f4a39542da62a232ca168b2918da18f41f889a70cd21e943f293ed18ce1654635542da85a31b2a20c209296950b64d386690c6e50b298ac5a728064c54a208996a9f7266c9f68994a883232c2d39403262a253ca0194fb2881542e4c989632a130824a82c2ed05f153ee31d866929da1abc3e786750eaa264ca7cc209298211c497554419286500e278833328054c56465931528822cd29b3c39126cd48be31d8abd285648bc64a47f38fe619d2a6ac669157e329464e85c10f4a1f949f65315a62a232ca6a54eb888614faa70cc970b2a324aa66c669134e19d43aa94cca9ab18ec33489a70cea1d540979323150e53045c654358c7619d43aa812f286a0bfc25382090a7e110c60d54cd9932530610482fea86b04bc25282ff041232224d3c5bf134d503607080cf28994fb62a885cd0b454d1e2e08a7292e3540c3348970a62b19a4a818b3107e225c631d8b3929d61abc3e78597128f4d1c58b45a791960fc412485a7128e25c24dbd40d262925c63398c6915622ca4632854d24da08249f687e2928f169c26f84eb128e265c4adc33302f2135c3128682928f0fc412488cb281a169c26f84eb12b649b43f1940d09be13ac4a39315211213ac4a1820908de0bfa4add3151325251e98a894e8b4f169c634824907e2509c63245a7919609241f8863b0b4e50d4a6694c12856256c4e08947136e199c1048971256b4ad433a54c1a98253362788179269e532e31284d6a983509c4c9543591960924a6a94352883) (ReplayFast.packedGroup 6 0x4baaa7ed4c309d22adc10492b32a1a04a4a5c5425862e117427784d727e2468ca375383862e4fc4a56845d09de135c8d194250c6e269c33486af0f9e54349c15425a95a53f418b866908ba13bc26b89a7234650945f286370d5e1f3c23f8397179a4baaa12c9a70c6e0c5c33486af101e1f3c38294252a1b269c277845d291611faa12cc8908ba13bc26b8169284953f6a7e831727e2253aa7ed4ad062e117427784d7268e18dc0b486692346203c3828b2f284a2c328d1d4ff07fe00e40168025234553ee1cb8129090953ce99382fea95b172418b84ef295953864cc94df89d2323aa66d4ef0cd218f44078705284b52eca1254c981ea4e2aa61cc8909d2264aa60cbe309d225daa5ec54d234224baa5dc1290901521664884e91335520e0e9933ea8df2cbc274894ea8cf13bc22e940b80ca018424245a78c7a4ad218bc5a7062e31a2a02c33f2061432e2e693ed21964bc2672cce518c14cd62df8c64a4ff4224a824faf8b9249fa67fd449181f0b1c359c6b30cc10c5e6079335062e3ebc2d38cfea7ef172c163860699ff1004a648cfea7e719142df93f327d94cd62d38c64a4db0cfc452515f8b7e409c9a24faf862e169c6078faf18c9424622a8cac9f5f31846728cff8c7a52d41028a2499cb13846314c0f8b4e2ca24a3d3ed219651722d3c947062e3ebc2d34c0384120b344524bfd8c8e19246724bf78b861fa22d3c94719fe169c18b9115246a18b4310864308521a7419d8bf7080600e4070826107e22ff433f832b02d2328433087ff0f6a49ac6414bfd928e33fc2d38317222a48d431686210c8610a434e833b281a2fde88a80df080600dc1f885c9252e512426f82c717fa416412494bb2986300c607849b17ed300e1af876f100219845e58a67040a22925fec2c72122303c6018bfd0cc142461af876d0ede1ed440086611a22339c80e8cfca0b31a0427a817f06552a7e2278cd48b4f0c5c54f85a69f5f516c88a4cff862e0d3c8af869c979b082410289c895f70cbc1a7869d27ee10a42f58afb0809169e4a3831707e2445420180e1246a516c01c862d0b4e16f433f85c904c20cac0b48bcd17eb1294a7e4bcd9a3a19a431d94831909169e18b8947269a4454a2d92350c5a1884214869d069e169c2018039004a0fc4a248bf51799322e0cd829697eb48d4310862d019e03841748d1d0c760cc494b84f9042e322ca498296979b0d3ca2d934d058e19a45e68bf499170cc40cd827b06552fd631d8d1d067640c45ff849717e92f3631d94ef18fe324c5c6845105da52122d3c403004a00e488a80e11a3a19a431d83f12a06169c130880f0f76503433f832b02d249ac59645a787e21724198929709f2085c5e685a70fc649b4124829703360caa2d3c8010b4e2cda5e6cb59094a2d82541c4e318fd262e82c9344928f0c5c4a39115083a19f42a18947062e16f41f8898b1946199c68e863b191a519c641498b862e251c2019115179a16542e480e10072098433f85bd07e233fc4c58d1d1f5e2a0c3348d1d0c76519c6454faf8c76533267fc5bd167219a42ca8d1d0c76321c2288b95266a327a5e6c317128e34742de83f119fe328ca029091191925c68768592928f0c5c4b88401128e2f34a054971862e251c4b8906f222a100c067841d007200941c282170b3602146518c83166a3254a2f8faf0a0e13fc66c4faf9f5e402c8028e6d040a0f3c511545f8732307a4b8cbcd128e25c418b840128174d0c4cb540599fa129467850918c764244a374971862e251c1f88ca3190632348488ca0928f53045e6831707e225c44a38401280a0cbc9a191150806269c07080390b2a09844a0940b0a9a15943e587df29f5502e4dd89ab150626d24a3c63b07e2445420189a71a3a0384a0680390b2a0cbc130859b128e502ca208ac1156a2a0c55d540b865e262c64c4a8388a219a431d85510b9a19349f68a830fc6207c3f6940b0d1525c6a60863f179a18ec18b83f106624a5c26f91150806038406f841d085200dc93f897109ea263412494bc92e318fc94b84df06620fc488a80e101be1074214927f0b2a25c44c5863b299a537ca2f94e91915537e2df86690c7640b2a66d4e91901262e63f8c89192613fc3268a83103e51724b8c971190d251ea818b391662262c3e589469317424c3ef898aa993137c29f54c589c62cb2a60ccff062e2a7e88a841d0a8925c6a6086690c762a7c40782490f7649ac0b48970a98316fc64c547d8b82203a541c55108a219a431d87b50fc21fdc9358a830b5551762e6864d0d1150e624d8ad2a86b141c66b541d840640a2a00d441158133fe18b8cff2802537aa05c33b05d60c92a00c3f11a3a500464794ef0cd218eca338c84a8033474252922fa9e254326fbc4e309ce2d4268ec4e309ce31f267fd4e319492f36a008df7245d2bee01c8260919733fc68e8afb179a19ac465522f966a04bc275922ea80b503488a540383a653caa00c317222a1074214927f1bee4d5e6519449058e2e445f48c8328ba31da541c24915054ceea5a820513b616544eb529d894a2ee26fbc181062e445420180e101be107401c803702fe37dc130940d065e0cac313934f0a8a13e26fbc317080600dc88a8429083a037c07084eb03020fc4198927f131a0924a138df71f52165454f863b18fe50e46494fa9a84e325a6fbc3f109d6)) (q (ReplayFast.packedGroup 6 0x424c80e8ce917fa13fc35b501796b6100c01c911501c209841c28391006e037c18b951d02fe52ea809c4e11905403e09e848696b70c5c2779293062e2d6c8074569a53e15a2807c0db191a32847d4c49f18ed30262e4929696a34c94965494783a60b34a2a47e38b8626ca06dc31701b613cc29f841d08020ffc22e83852585036e06d8317181241bc88a8403019e00e401283850b2a41ec33e868109be13dc0568217083a10a42cd945b07e23ea42df901316a22cb44a387e296a30fc480786392882197c1f88b512675404e31c8b3928822b04807c2970492509a7d4d12f1f523c9464985cd201e404c80b83c7183544be6718c57093a342283dcc09062e100c1c894a4928f13fc4a38b329f53312c66b8d0328ca33b2792c4ff2951356e2708c7e98130c5c06d8b5b8b3652b23f1cb1f16b61f8c5a44b518c7253a254ec33f0d19205e104820513a9036e18b8a9d01b6150e27984010a7d036e06d8b37153a100c88a8817246a10a434e834f0c5a4d3406d8bc3072200e418b864107e22d4427b83330d0616f42e4897902d218f433486af101a422484985430a9a3c946ad84bf203a18746048ada9ab72b94a848bb68a8733e42a18d0696a318f42019115178600dc06f83f102fe2d44836824929de356a5a8c385072200e41f8897916a253bc3408485025218f433486af288242249918a94902f036c59b8a9d08060e141c8831726fa205a6add4272552154468b4bc3990a13846474817953a4454214841d17863ebc1988403006e037c07080db07e2205c4c682491f513386844934897872a7418b951d1785302610493ec97872a7406d8403006e445406f817f102e00e41c9842920de0fc4a53832f12f618f4a6a4b518c7a19a44dc8af11a0e302468b8bc30b82074c2a887e90d5e4aa43b6908906ca0994a8249b38412169a4d7c209040a276a4aac50709fe336a40bc81719e613944d9481789c213a44d74543a03a338206dca9d062e036c88a8543246a18b432191a3080644541c2839126fa00dc06f83f112aa05fc40b906d0492514240bc6370cd24d1c8974543953a100c1c28391222a107406d831716a2150c9be911501c2100c01c8429083a3ebca81832f072600dc06f906f012e0fc44aa817f211625ec19d8d5b20f6432c5ad8b5509fe205a83dd4fd1501356e5b190cb16bd2d4654e9115062e468c06d8a9d08060e141c8831716a2356c9be854d0b7e0cc42018037222a037c070863707e22554a7f4d5b81b62cc25a8ca9d08060e141c8803700724454070831704c24df406f80cf01c251324bdc9790c5a164c4b8907b057e0ca24bcc32b064e0aec130495592f225542728b5092f31384274895281b72a7418b8979222a10742148faf0a862bec06d454389e6150a06dc4030072009406d94af222a10742148faf080600e40708261072600dc06f832f20de0fc40bf832b0c5a25c44bd841d08523ebc4d386370cd20fc46ad9441280252d49f9820513ad356e31b86af100244a433086471a3125ee4d394c3290a15349178d5a92f32a7406d8317226244542018039004a0e441c29513234648d4214869d0676190ca57951f12f6127c4bc551f99fe19f423f54af89ee52baa89ca9d22620c5ca89951d880613dc01c80db004a52baa89c403070a0e4401b911501be038431b8669062e0fc4a538331131a0924a8994ed2552183ca8ac637225d544e26f847eaa1b08244e954fb89c224caa49d4fb065150b62548c36a26318dc54e83f1030244c42df854d222a100c07080df2a1a00dc0bf942d066253fc91a862d292641b2a7fc98d29f70924954542d953a53ea917c4e509d22b7c5d8942d19dd44c654e8317222a10a4a7d85c9234644c491a869d2892190c19d82c70d662f928d1c4f329fd44c6a8685c928920b1c8d18645245e2f940e99130aa1b137c27284e929fe31f2a7dc403006e060488a80df02fe0e141c8803901c20c5c13094bba94e48d4316832b0d0211faa53c403007244540708261006e037c067944d931a19fca2653158c620c928d1d4a71a112a7698a8b370c7a4c5418b845d09de468c320934f0b9216f43348a9d192e1534a5d86af152a0bb44ed820527d952ee18b91a3262a13bc320934f0b7a325c54e82090a9a18f4277845d0cd21abc55793eda1121f3c17e94fb0ad12a7632084ef269e4fc454e94e08fc7193c2a685cd27da0ec43f187d90ae54c56a5d91a3262a0c5c32084ef2a264d3a98ad315166218dca8a54fd8c6e52d410189f4a977468c98a83170c8213bc9a785c90b7a117433494bb171a18dca208a86a97718dc357908929764c8aa12c1290325500631b9400a62b0c5c27793f10c824d3c98a946f153b2a74a565315862e509498a54cd870a52f603183a4a62b533418b845d09de135c0bd8641269e4c542de93f12986521432294bc9ab726544a182091ab5533618b84ef0c824d3c2e493f1284a53f2a56c4ef08ba11fc1c283a500c64acaa12c4ef2527117423f838525254c561a793149ab7356c9f653838c8e327a8d1c31708ba13bc26b93f1270650948d194e0a84b0c5c9f8938313324e0c5f5831708ba13bc26b91a327062cdc647845d09de135c0b494cca70752b418b93f127065434a12551b8942335aa8cc20114b1543622e84ef09ae468ca7e94c309de117423f92b3072e04a44a094b9a972) (q (ReplayFast.packedGroup 6 0x17d4565847315da51ec33485bf197a344410494389a2311b423794b8997b18e4357849b21122b4ca848ba495db37dc59744738bea34445768cdb16ba08245de844f0a9a16fc334863905da195c239902a959732ec65e8ac5167a329c565854d041219248144df7934e37dc25285f5194217d46fb8b3709ce18e4334854d0d5e42248cb820915b6526454a51978bea54145c94df78bea53dc6354acb8b8616fc5654d5b849209c2667cbcb152a2eb4a038bb68f571eac23a4c0387323062592c7d30e4e40622facb2519122c942fa8c8c95bf03143df850c915b0bb445644738a9a19a431c844f0c3e1f2c3a592eb08e60bf24dbc64f08aa141c89390a48beb17d459289b715be15343348639165e2e2c10482ed2a0a1d2c63e8c0318e12b7e2a685bf0cd218e453d8adf151e2b4c17684550cae187c3e592869963195c8cb9504973350846ad8522936f2c94334854d0bea26dc31c85bf19622e642cd95130f4a0e643e892eb093208245a44cb194f62b7c5478ad309c61144a9686ae973318e46fb84e30412333c5d895050cae47aa4dbc63919622cf46538b99136e115432b82ed232d300e22a86570c3d26de5629509173117d60bc83330bea47c491045f5936e2c94a9884f10c7e0ccc34185f5212e0cec5158ab717c6300c5c55531964a2cbaa8bc2092a2d4fb617686392a5a11349f6550d840a5432139c20905da09ca85cc4f7217154be27e8c7aaa5b0bb432b87eca9330bb432b9498a44318fc1998179268e18cc1939221065542e685c862b2519545ea8b8a80aa570c441b75525841209caa1dd411213f427ca825319a87616962a685a4989f081498c49b789e205e419993470c6625e41958023136e313c29480cf015e069a981d30312f126de2788179136e13629a3c4f102f20ccc95084db189e4d1a4c5c66913154c66a8293252631548e48f9318aa4319ac3348cf6aa3f0af484b551da05a44eaa45c2230ae9501e89d87bb280d356e84b842f28412ff62138522964b522c64a948b164a166c5fe84df1ab654846324bfd8cd22cc431e89a717f9522e592859b29161384a91948b09be2c942cd89a70a9a5494a8e81792a3e269c5c28ab12a530bb41049527a64e0be2a8ec4e119ca48bc55a82ed0412547417c552589be13842cd8b2d2a4252baa8ec7510fa24a1aa45cb250b36269ca45951d2a4731a464184f72a4305e4a8fc45d295a136aa8ec6390cd62cd43579089157a54245c8548b964a269c33486390d5e42243e7928716522e14a2fd50915614a1ea45900e9b2313ec9439420964b166c5928c95164a269c6c8542baa0a080450f4d918cd2139c31d8b3117fb2e3455c942b0d5d2c9623483a109ce18ec4d3951d28be2c9424c8c76964b2ab45928bfd0412084c6c8551d89ce128ca89c6692a252ff65c08aad17fa2c92a89c63b0d5e42245508b752a122c5aa5ac399162d50ae516908916b545b6176845522d9269e4d3942aa8fb18e4a5a54078cd251f2910c4f102f20d349a79221019e4ffc2949406a9ff037c22554fd8cba1a629d0c5cb274153d62139114a9d343443c254d7a12612ea0d4c05f03514b0619592c1064d535601a803908cd0b2616882c9018952ee16693a8a95f139c59454a9819e14a28f8c34f23e1348e33386691a45529e21383fea94b19a43f4548585da427268ed4f5191d339668e8ce48747008c01c83a2a8cb17a4291545b9906170455a48c980ce2322a2ac66b0cd232d2a28c2ed0c960c22678c2cd06bd313e0688cf0804f024c013931e984b313c61e8c2528a1415e95a8324989f515482b8c4ea8ab329c65e84a11851313e627849919b55146656849d185d51363229382a883127c58d540d96ae500624f8b46a7e744549d3c4270852168a9abc64b0c922c029a3c4270a514cee2708b2ca63f0c9c194809525693ffe049809506513de698f8fff0a723de298fc5330a623dda95ac2f305ea00ea8f8c329064e025431691f0a13b18f484e52a9a9ae44ba94fc34f06dd4a4e335866919f948be2708b88a3e30d3c845832923470af434c51318c92192c5d2507f864a41fc31a50d38266434c0ec512f869e1a6a83dc38507fd405ea0f84baa01f13dc8075011827a06aa689c2eb05f133fe10082f899e303740e6908a99b3523c19f93a697d307ec85a4afb8c7a2bea139c63d0d5e1e94844873b05fa09cc04c931e96b70804a824afb8fd21db41b24aeb89d2265a4bdd129119740a43ff861b1bd1150e308891e84330c5c5ad854301b62cd45ad91150852107406d82190b923ebc4658ca128b64d5a465cb5b222a10a420e82191f5e172406d8c8d119648d434e8643067633fc5f448cb81b62d6c64180db19462d6c88a8429083a036c7d78be909fe206c19f8b908807402c80883cb1cf1086631e8b5b0806009401c906f01b60c5c1f88219285625ec4658afb15d6404c641866b23e231da575ccf11a222bac6828d130b2a166c1048cd91a16313428383b11f65232ea15863d222a323480988cb28b633f457c8d1b179619ac5fec2092569232e88a840307223234809942b01c218f41c280df012e0fc4a06867d0cfe0d64242908b025205a44658c832536199c816497b81b62d6c201942b007244540708393006e10a406f906f062e025c1f89017065e2bec64690132a3a05fc845897b0676320c31e866b101a) (ReplayFast.packedGroup 6 0x565629981b52831564e08f94128dbf010436f51cd837e4732ac8c3790792563e238839aab1b03fc20e80ad004a0ff2ac5c5e10b694f2e27793caab1313c48e853bd8b924192950c0f100fd23762ab928490ab237442a48f5a77a207a42ac85511e949d6316862b02f24a841999274ab0f05e4ac2c333064d43ce20c81e121e5239e2d883fe91bb239c24f88dcab0730241395581825e4c8a1a3c765068d55fe07781d7223a01f2abed48f296241e2abdce410ae23972abcd2c90aed55de2df87cd0fc24b2cabac5a503f60924148528386624a0aab9d28504b64c52942c5c7250955c62c894f2869306e41a455558b8a55522d2c5bf0b494d162df9344a09b073482653bf86624efa483c0eb120d497e074925e82ef13c40bb52bf89de4afaa4fc63d293d40ae31e902a896719ac25951e580da4792064c06b01911aa603586a8a76301ac9d850f38ae243cc9bf5257836254e28acc3d5008a01f2401d159079e41844018017000a495aab7c057215d2fde31c8bf6aadb196434b82c3284117d634c82bd0bea0ca4092817ea51f4a3c33052918bd24a42ab5c519246951fe1a9835101c54a7e197929e997751fc61684a9197555a627f87f0a88b029ca2255678126025c26d4027866603440698359004d559607d80aea6774cec59755638de61aeaab0cc1309ce3062aafcfc1047a3962aaec03b02ea4c7aaadc5e50b695316a628b28aab304f4959555786665072aaac5df0b69554e3438f9aaaa3024c04a832aaa9f31ac2738c8eaa9b550c3034ff19fca3fbc3438ff0aa7b025ca9e554b839a0c9aaa4c4e717b950de06380d305d105de0bb9436aa8f14a426c554381c2550aa7fc0cb29fd55161668246a1b7037486d5543819e0ba2a0bc04b282d550606680e129ad54fe2fd85b4a4cf00d4933553d870a00eaa9dc14b001e1f22a9cc10b029554de1718298aa6b16841264cf387220ff266ac95519aa1404679474f8e9e0be294ac6330c624a52a18c63d286154ce0ca8166aa630b0c2f9552d88560ef2955c6512555547624a8366a93303f4a8e4cb789e211940bb8cb720b7529c26d4cb789e2526426b83ff02ee416a54fcad9153e32da87ad50521ea4aaa0b9c17309ad4e5e020807c8f2b16843ca4e519ca238cc9cb8f86848708041215525824618d2a8ed4b90c0d544e02f9150a9f3072c0b254b9819a033c2f94e51a9723942a7bc421089553ce1608232a3ff01b48ff54d78896181aa5cc24104763902a11d4231676127458c4a438a0213fc5214e519f764e5c72846d580de1b52a58c75b1041528627a91d0a1231914848549989e2135284fd09f291d52061119078a8b707943954d0d94ba088c686543788ca135a9c1c66122524e0aa0ec4f50d054be6a1b92f8a4231ca438442e186964842016c339014e0b8414a401d803a00b4038807707520fbaa06c20929e52a8e55184a709362a92551cac309422a8a655d481185a128465553f185ee11d29f6c45109c620329a3d2d102bd036ea7a80da92f708244bd5303819a032c1ac52eb851a151a94ac39525694a36220844925d149fe2718c68a443138c5c451eb856a0d62665c6670cd2332a8d1c33f06bd465e410948ea24f11042a3480da9ae2032848c64f0ca22eb2344c64f0a0e1154893868899fb0ccc1ab8171064d2abe31c8aae999f0e646104cb186aa17ac34c4bcb8a321a725abc399182d2be627a92950d2d2b6622890908beb0d548d1832484e709cc2fa8c8895a3139c632456985da15a22fac5f504e62a5624f8c728beb09cc2fa8c9688e71d54403948c84e709cc31984730c3b13dc94645698c3a1202139c2730ad2323230ec1292139150e2a185648ad32a5430e82730b7e15342b48ad30c9246844ea45698c3a2a542a6866908e609cc27b91310ad22e2a54ac2730bea323a4d9c5bf0cd218e435790890f9e53e230ecb2f04e72a54139849f15a21874270866b15b2170c4d98baa952b09cc24f8ad10c3a1384335847309ee2acc2df863904121abc84487cf05fe4bac0948a9495db1e8c3884ae58a9a16fca0e4ad184e62b2e24f8b2a923f140440d48ad893e129456145698412170c31c88ad089a082417682f90ea21f442b4461d959611cc139930328b62b443378ab5287213dc104813d29621534572844d0c3a12141cb891f25d52b9631c88ad17112b46572849f15a12b9624f94b1174619a44d94acb88e617d4981940c955f08241768cb0952b0e5c243427395ca17d49108a9502d209ca54ac4e10cd612bc8f58639155e2a541048adb08aa2b2a557d1eb0c3215345768ce6952b138433584af23d618e4357927f199d09ce2fa8ae524421384335919709ee47ac31c833306560924139854d155e082454a916d15b509ce8f58af904e62f2a557d22109c219ac8cb84f70bea47ac31c86af21122abca828a94955f0ccc557952495cb465c2fa91eb26064a4c5728cfd19aa2d5c1048bb70a9a13dc31c93ed17861aba981c17906660c9c320845d27e24d1c3499302a8f716f49a754398c92192c5d15407894a31b2235c46b0b4d4a1e17686510fd948862fa8b36a3d7170c2df8af888e711cc644919708e61294632519788e617d466185f529213d1e89b84329bef03e421a4d11a942169265ec29d1e8d2bb6949863915961534a8e8cfc95971abc407952d0f7644ec5db44739bee))))) (q (q (q (ReplayFast.packedGroup 6 0x54631f82e30626054408b8ca7197301e40b24151994e01e4014802f05ca0b741718cb92c42038c0a8815eac4318fc320843f0882309265cc6790a8e32e2914c0f324513d0e6c48d9396ba32b265cd3e50c7e32b45ae83131b11329e9f28021006a19e417282dd2cb602141e286050bf6503c2cb924f046632e4b328155023e42dc6bd8f431b9a36246af853916ba329a65cd3e50cf2056485b8cad16ba35a42478d9296bb18fc320962116ba125c24f8b4296bb588431f8b5d1971588631f96211972126c683820514b9588631f8641092e127cb1056659b12371c6e88d6b1b92368c1bc848f0ae243cc5a6820519b9598e247848b1ae135be6b78ddd9bba32b2b30c42d0785597e2478c74acbb126c61b565b85c6596631f83131a652d7624d8b5cacaf446c03e4435a26e10d2b2ac3a11bad4e3601c80252719580602f9600aca719041d047f58fea35322ecc2a90bb159463c393b12c9f005c1d9564da7d256fc582564ba0da071419256498c6216bc9e24eeb8a4e3bac071564793c22f345075645884253fc29455f98202551e02c8084aa0f1314aee53bb89d6319a98dc4f5216d44fe09793ba91d704bcafc48e591d613844724ee79dce5042775c0d501a2025c04995469dbf13a4a834eafa6363b7a756cead1e7e061c7754ea788aa12ea751c0e7227d37be0c38eae9bdb3a9c7514deb812202546f696451bd609946f7564584ce09a471856438b920cc414a56418a5258fe27684daac7b025c04a91f6ac7706140ec56398066007c1d25187a2160ed2717c095012638ba725c09501260cc41944e2f865e0ca240cc819230e4db26f6cded1c5e09ac72553afa75e0bf2a30d461225158de2e491d0989f16fc627543da68a457c3e98611287958d6198827b056a0cac0e280e2ac6719ccaf55013a0263232b18c25b06624efcb17c29705df03f4056412b85de04ac17d562d89d21fa2b15c3cf1b2558a6313867b2aa137a66f4861b0acd589e078807c9b8303cc0788dc0ac4b36643028d86ac4718fc3208c24ac43330c1028a3e927f26ec102893eac3f192c982950494f727b45ac820314f5546640b951915cd5876102893c995b32b431f961d094a31e2b0eccad18e219e431f8c79094e42dc60a56158c360be2656c641172e190459d863f0c8232b432586610ffe1d34b0a9504ac37151c612561980ae085c0f482130cf619dc9af91bb0529585e87387acac2b19045129607040a32a265cc641197228e41028b3ca33f01948cf8216a3134624acd512da25a539aafac5c32be9584e1eb83d91bad58463639000ac1f30a409789849b0336046bf85330a723782b06c1bd2a71582e0799158aab7188c33b955a931716fc4c55609839a1502b03c6411651347e33b86230b6a18fc6dc8da71baa374c6ec85a10ae2347ab02c4490a8d580e02c9140ac0319048a055ff874234d2afec679088a151aac8c04f2b21559e33c862501aa559c2914ca78c82268c5a4812f194d3776247848d1bb9522e32a948aa25744ac12155fb8232504aafcc4eb213957de320833924810e461c884cd080957d61048542abe7164caf8d0bd21dd57be12b906cabdb38e41e88fb0a3a7008c8e955eb840a150aaf4c42f084e4972aa5c1c72a95384e034806b00de384a703c1b7035e381aae9c06901e20a74062402b807200c401580230666415a16ad5d304820b524bdc6450b8625eaaf3c64109de1a0aaf2c5a3241e425a869c10b0362434aab2c4ed09ea05faaaac67d0d020a52a04c0532ac93bce031847e960b155caaa4a6d9de629b458253a58e8a0b5a242c4f709093d162ef925c9e8719ec33c81a49de706245824e9f8312060c74f4ef188325022776c41f07813b9e9d2933e9d6718ec27587e89d4b3a940c381831d653a9675281891e893a8e7518e9096c32d847424ee5a3ce3b8601280849d633b940c28ef09d473bcc0c28ee696c33b840c28eec960b3ac40c18ea294db061c7a149db94c627cc10489da924f08041018b60912f225c58282011521225e102820314d921f6493887d0412225aae9c0432ba5578e021807c813b00fc04e55e18222052aaefd05524c557762139370a31b07bc8c655db8a1a0424aecc4af02fd575e1c483a485ab452416a50dd85424372aeac57f0c69574e120807aaba3123c25555cf87b60eeaae6c03f00f92dde325864916ed572e279854102be1204ae4c1cb26c141ee20e907aab8f13cc2a355c580425712750c08d01163a82ae2c03707494aee95d9258ab871e0436751e181ee4782ae0d3e502a556fe0f782b921d9345e6818cbf094a345aadec42507160f0aaddd269076a00660098019043546961e691a4ab730e14a5355b788361772adac06b00da0c320d1c5c9034556ce37486a308ae54e2ad8c4ed0a2a135a465c2c1046d150e465860f0a85232e465866091af03c446b807eab5f102421a43938c5e135c26d8393294d4c2e98590a4ab5b109c1fe5449a892178c2d955ab8fb6208aabac54d0fa21f94aba8564a2970cd48a550f58ca243d2ad4c4b51ea1423e328908f0fe14576034915cab4f42f411a4849812a02441478848ab4b162c8e255a3808204340c180ef02da558c03e55a1882e4e12acfc40b091e4e128c9c10300e207348c9559d812a0ae4071559b88220dfc1d9559987b647d2acbc10d035e05b290cc3d72431) (ReplayFast.packedGroup 6 0x14a2b2bc039019e0f0ab2ac4090816592e74995bd1d21438e04681b1054a08f48719331081a103c7458e8d1d2e3a64b20c36922c958ae0da8e80a07f103481f562187c23a52b00c1cd0d2a16c4b20852aabbb040c25b8e832b8308ecab8c6051d1154ee3ce87990dd254eaa9ac01f012e031c749808507da3a541f285cf1d2152fe038810101c54e360d982a10f914d7604682a7221d4c46204840f1d223a4c74c85832b79461614f82a51d124614743523da47e40ca8d2c3e123cd352e1c590328b9f0f342e7923d1d11173e2e781b1035e352c73e45cf81ee0dfc20485cf076a442c3ce95ae8b9f03dc1bf806f0812023c8d2879b0f321e443e483f50b9e4b3e2fd8e98a49b1e64855523da47a06c467f8e7ca47b4634037808f081203dc3e491af8f32466e07b820ca31b0a6c14e829f05463a1c742918d1d314666744824101f20a8c11c82d7229b099474345038a0610e28a1c3691d1544ce0a98e7ca207103c74c50eba336033c1f2803920c5439683180cf01094356079807e9aeb03e421c478f84ca46ba399cd631d0a079c07c878f0f321fac8858419079e10e428185d98ada08d2281c3cf08321fe48b183b71aea3a4c2818d971d2d0b662d0829d011a4b541328733220e1da43a186d30bb20d0416c4f4385524d721c8c42707213b8e8758e7e924702344914ea39d0e378e1908e7e9bbf08ec11f8e831bca375e6b191011d29358e1568571083203e4740820d079a1e743d0910b0f820ed41db85d706ee0dfc2458d629ba303e4156823f1b970f3c7784dbb8b3e175a6dcc29f00da086c89290c903be07943e082631d0e175c18a83210b3e0c744bc4db7838206e474b84d11cfd36b67408107036648347464d9f8006004491e4d9da0a63a4a38ec71d1cf9365e2058d9d0fd6442c1da83791b2e3a3a6cec2a301f2102c2eb85db0b3e1a146ce83b522161e7421c852d278636326cec377294d365eaee84d11b1b39fc6bfc1b71a9a39f26bac013054603e4205806f22c135ce1ae8e8c9ac7167c74994a71d2d35867458d5182b20f446f24d4d9d0206bc6a5d2d11cfd33fe0ac8e8a8b0315c41bc8419077115ee2c0857a994f0f7487c4bf199e24b3c67f46d781c64a4436b923496bb14e42988f669627170c5604a6d94da3b8a4bfc3312c950a1e5f8897f025e2c4a0b9c4f102e5054607991992b5d0456171863f062635ec08a81510c7e190417282e306265964143805502aa02140a18d6b078a06040d886051b9a03dc29c91e10e221e8c10684391b92101c20784091ba2372c389d4bf0716177c1e142878c0a0b8c31f83131abe098c1438d4b24be1b2c38781890cf237343898d6b0a8e3d0c8f081ad2b811c4e92f86cb0e1e06240d891e0850f0b8c31f8313022a596433c828726be362485b8d92875310b4ab8859100720f0a18bc1b1091e0532106c40b2349045631f82e3062604520b5c40f245104566bd80ef07522d7413d8db703c601a408a823d1b4618142fd80751b9a3744207816b0d72578c8ac83c5079e35346e3416b8552023413187290f9209340d681b50b42329c6e784271b9504566bd80ef07522d7413d8db703c6010c17282c70b92098c03d86b90d761b0c39486f10e261e8c10683170302354409481951aea092c0d7914306be1db43a682fb022a05aa6a8c07902cd3536b008dc8862f188c3209265015a371c01286050bf637342da83d5062e56bc6e54b5d875235342188679195a151c5ae4d4d9aa235326a9c41b0f9135461d4863f0c820f1430285fb0b3a15b41ec8d511bc6354c6d6858b1bb60f2cb2a4d5381ce08f48a690d5270135366a686051aa135361318ea2862f529c18b4d4380b6050a6a0c05f0c82354a3fad5af0b421e563cd879107e90ea616e82e3075203bc0738d772266350a1d4c63f0b9218143ca83a9078a17ec2ce87f5050e363c6cc96012c551fd61e286410fea0e846c747f5878a188c13182772ca616d46eb8db91bb20f3c1548dd30fea162ca5f86c51b4e375439481e52a690ea63ca86050c820b741718d411b32375c899827700ca4e341d44d418f2a054432082631a82358c6b98d7d1a9a20540c0818927ba35826b9c277271a190403283a89ac719046bb8d8f1a8a20540c081891ab2355603181429a831e5432082871b1e017c6a08d53870a0ea26a0c795050e363c02f827b1b0a02346bb806902a219e432086251b2e10246a9807d000a01046ac8143032a06046b984db21ca0e840d78d8d216e350437d86db02da0aa425a8d9f27be36726a0c4091a81354e2048d4f8d8635063d193d28f2b181416e82e304c601146bf8795050e36641ea807d22361b0c3ce8d412b5e365a6a0c2871b3209ec0a885c90f4642ac6ce84271a82188ca9f91149a8312bc2688d73035e190403e95a30d7e3564387805b028606048f0479584c60b8c16e86051afe01140a886790cf619043ca8d511a8a0f5413b938d00fa1b0c3d190ab1aa6355421795af1a9e0ff425784d11a82069c0d795a327ba34fa6aad1031aa91e560a8863f04c6358c1e283d5079616742fd8d991bc6376c2b682771b762c1415494bf0f2a377a6b1c0451ac64c446cc4d63808a190403e88150d7606040c486c727ba49346b14d7f808a35dc6bf913307aa350c988d24d2cae1b223cac37b0f29329e33d82e50b9245ec8bf80912621)) (q (ReplayFast.packedGroup 6 0x102c7718f3082d73b8c0b5820d1d2105ae1e2816b21563a5a0b5ce8f0a720f946b98de51d3201140b54d73878a14e47718431085a01dc16383e50b0647146f281071d1e456435f86c30e1e1e8c9e880971b5a48346b981dca7a33b8c749840908651b462168221056e52fc00f940e86cf1234036808f036a103429c8ee304420a7c36886db06ce1e1c0c087c32bb639fa988c04506f210641e4856d076a1e3436186052c4e3a2296ec0ef00f90ede1e7841925ba15b41db52dd879e10648f283b79dc6122c29883b6a3cb15c49f48e84a21b0f1c88651df811a099486450f38206108489e8e911d0201c411091011d06477c744924f2a6a3a3c071917706f20f2415b8e851d32577487951dfa07244040818421227a3a4403882211d1e0de41e491e51d26025c0718e8b231a3a0407a82c71d06056473e81b1091e48dc20c8e9905820af47428e87051e08ec8ef5237a7620eca8f2d13d1d223a3c1e4918d1d0203d404784111d16056473e81b1091e59428efc265139544f68f980252092231e012940f1d12463474080f507163a4c04783831d1e00dc1108e95081214e41e98433118e1e643e481b122653e2e110829b054652fc74443bba19a4d8a110cf8b1bca08841e283bb1d2a032caa383d31d1d3e2e11083bb07b23a5218bd1591d1d08861dd8e9504420c5c988422187763a540d68e8104423a340e481c5039a39f496e8e97091a052c89e86ee84430eec74a8ee30442477c7408f8b1d0a01b40d682ab23ca39f40e5903f1d2d47967c58e8500da0eec74a8ee323be06b4155910f0e320c0c11680150d51477e1dd8e951dc63e2c742808b017639fc0e181c5038e39f47468e97091a446289ec7a3215543ae1c191dea1af4b3c7444ee381ee3a02110c56d062e3a441108de507ca0c5c74880df078108868758f8b1d0a0aac11382211d1a435c77150eb8ada0c5c74880df21d6471474750eb87763a547c58e8500da06b402291592cf21ae411190f70f92022c0078e7f0292070c73e4d5380fa00241da43179aa60c5a820c3c724150c5e1dd8e95062e39f474081cb1d2e14d42a283cd091630d26a9c3bb1d2a0c5c73e81c31cfe022c0d68f8b1d0a01b474080f703923a3415581cb1d2e0f1481f43b7a0820eda18bce8107763a5407b96671f163a1418b90eb2ced1c6e67f8de487773a047c58e850c0a3a2414f80f5077637941f68f8b1d0a44f474b93d123ca022c0078e7f0386071473e8e8d1aa60c0c38d513da27a072c73e513d838e39fc0e68e8d1f163a14181913d0e371c6c91b53d1882e5a1c74852379d1a3e2c74283bb1bca440474195c127a147961dd8de51f163a1403681ad018a418467f8e7d23ca3a5c0e681c71d1a44f473f51e59d023e2c7428d5325ba0714746848d23c9354e0d6923687773e2c742806d035a354c74681c9038a07347408e7d1cfe4b7474b80ef01164f84b448e912d0e18141dd8e891d1e0a7c11f804521e15a1e20d84131d325a1c74956899aa63a340e28e7f0116073474b81c91cfa3e2c74281ad082e12548ff9570a7c30f141f383e11d1e3a4402293e125e5354e6a99570ad0f0e2c87c4d53ad0e39f474080ef038639fc04581cb1d2e3e2c742823f1f163a14155806d035a17e482e8e991aa61d02b43cf8b1d0a5a1c11f9570ad0f3e2c74281ad266203c4ab850d7a1ae0202b3ccf8b1d0a01b40d690f1011639fc0e181c52cf15a1635c8080acf31c74746567786063a32919c0f51d0143ae0d681c9038a073473e92dd24663a5a771c1c9038a3b8c73e4f8b9f1643ac6f24f8bad0a59e474080ef00d2072c74b81c91d1a59dc0d680dd00f61b0488d874921da56fc0f38e871d063e2c9ae8e890836103474c85fd1d295a1606e80432d074a9c74156818b1608cab3cc15f21d7037487695bf03e243ac0e681c7065943aeb3b95bf01ba43b40f880cb004643ac74896791cfa02142478e811d2e14cca298a44acf307240e1832cacef59e473e8cff2ced59e606e82370b16037411b85851d2203748768023019659dc04295bf1d0e02340d68e9908320aa41e296791d0159fe07a9570acef037411b80dd21da079c7418e8b2cee59f62ca8312acef379474582411d120da4b3b8e80acf71efc3c45679891e594407b83ed1d2959de6f280ef1d1a06b406e8069254e56fc11b8e831d0e162c2c282411d223a64744841926ba446caf183cf2ceb181474a5673ab7e023474356718bfa3a22b37c21b276b1f2400393b4acdb123c73e50e385523a6414e8e890b0a438ab35c1c902a559a6adf8e86accf08343d186eeaccb1024b2dc37b07e901460288379081601bc3ce910b2b3e4e141da8e7d091615b474b823903963a1c04681e30d4604240a9503787c63b8481b53018ada0ae4743808d05663a241608e9900d60a6c98087c90f821c242ed80e101ba1a143438e970a5214b474093ab86ba077288cc1bd00d60c0c9d5910f22321c6400a822ca757003c00893aaacaf0afc6b18e84a6d70a6c15982b51d0a3a340f28303045a1c6c9b55655851e099412089caaa4b0a7413282d6a29f054c0909524a1c7041474a965501ca04046f281051d2a3a048718e85019a453c74896570465453e74081011bca06c40468069020a3a5407280cf01960f3c40184952bc63a5c35c86c322361f243d1935d05523a3474c8695229e) (q (ReplayFast.packedGroup 6 0x4db4839458d8b5a16c41da86348a9310f418081b91d1a048c09080371a7e54c42b6858d1d2215241ff8e928a930d24017802904420c0407180e5230a3a1408f8e7f017e1044259cd7f1ac256ea21ec02f0052088418080e301ca06e474691851d0a01b408f8e7f0116048c09080bf021200dc69f86910d2a18d474b81bb09663a4c20980c50dee4db21a4c02f0052088418080e301ca06e474691851d0a01b408f8e7f0116048c09080bf006e34fc1a48e9120be0f141ee83e107ca3a3c74a8de5008a08fc7458e8906d24c0c74081af25ba577435c8e970f921a548814349805e00a4110830101c603940dc8e8d230a3a14036811f1cfe022c05f8109006e0d2474c85711bbe106474494bf020a37947408e95035e3a2c06291250d5a0da437b87c11d264c0c0b78685095e17742cf840486934614742830103723a3409181211a7e15ec1a48e87087a17cc2fd85f90b623a2474a8e93047e37942e78e80887b0484091857b006e00d4348962724850d2601b811f0242048c180802f005208840718d3f230a3a142bd881d01ca06e4746806d1cfe022c05f8249076a18d421e86951d2e06ec36d879706923a4c259c5ad07fd10f611093c4876b1a449e2434986fe4b92182c4271d250c061808ee31d2a59fc74043019a9a101c8c28e8500da047c73f808b017e031489286f70f820c0474c8305084a109c74885711b760862182c11f1cfe022c05f8407230a3a1403680c50dee0c0474c910f22160424749936d1d2e10ac748857106fe35841da430182120c020dcc11f1cfe042421e87470dee06e4180c42f08521bec74b41b9887a048c0908d3f0af600bc014822101c61d1c37b843d0e5e047c73f81b9230a3a140848037103a516c1808e9326ee41bc8284301806e10f4a2d96611d221cbc08f8e7f011602fc0dc91851d0a01b40908123005e00a411080e3103a1b6c3cb91250e621d1c3b286f70676042401a8d3d1a7e0dfc8d996010be63a1c342868f03ca0d2412586350e5605bc18283010a92170425951b380da088469f859f07ee12bcadb86350b5e46caadbc68f0a55516e21e872f023e39fc8c28e85006e00bc014822101c620743a386f702123a5c37d8e7f07fe4dde036859f0b6246cea2d8e86903b207474b84171aa75984748481d84425984748840b1d2a20742088e92903b1124a5385e10a511d1e21e872f023e39fc0dc91851d0a01b40458123024202fc69f80c50e8e102c2048e911d261634ade4747806e0484091843d023e39fc0dc808b017e4614742806d0e5e031401780290442101c071881d1d2e1d1c74a919502063a0474491b31bc9207669f840d082e3a442c6962126ed1cbe014802f0442039477180e308463a5221ec11f1cfe46147428029005e088474c843d01ca3b8c0718e95083e108420e8e911d2e3a4c25a848b25f659ec40e443d9d3210f408f8e7f011602fc0dc91851d0a01b48f386db0f2e44943e080371aa63a5c39785711d2256f41df91a51d260f7474a84b527923a3a397c687017e56dc2cf872e9aa7479c01b91fd1d223a2c8c28e850ae201b408f8e7f011602fc0dc910f2236442c0ac8d511aa637928f3c419082a592a21ece99230a3a14036811f006e00a401782210ada599c32e872f2cee101c20d840f08323a5c74a8e910a5210f48f356778b3e15b474c8e7f03720cec04580bf006e00840149125018a1f0437b85dd0d0e3a5cb3b95e90cfe4c7ab3bc1b902120884295906f895e05ba397c11f1cfe06e419d91851d0a01b409080bf006a580474381e50e5e092c1288e8b04c616840ac8e931bca41bc491823d24ce3a0ab33c11f0676048c09080351a7e18d42ab9601065941be01b840707fd1cbe04580bf02121cbc88386f70da605bc20c8415095e3a448378e92ac034e1c13040bf817e0a6c8c2c03521d91bee9b68e92817f0a6c014802f006a0884742829f054a3a2474380bf0df645ec13046fb9d0a0a9474382ab1d1a0c8405f82ad1d32088437d90739d2e1a54b0084650a551bee74282a51d0e0ab474c85b11d26167c1558e8d064239fc14f8e89044200bc14d80bf297e379474080c3021200dc25a936d0dea1bec88d879707ee00241bf8e9121f20f1496e40bf9d0a0ab474c84291d2610b4748837f085e3a5c01491851d2a0a94743829f1d120aac74680c3017e02ec0848037004200bc95a8321062a39fc25a936d0dea1bec3cb83f72792167c74790731d0607843518043249e37928c2c2ad1d3208842119184ac4f1a442d78634abbb01a42068ee3221e4f4688d91588f2b103c74993d10b420dec3ca55c180720f0cade9661077e101c2158e931d323a5cae08e8503de3a1c2d083e507ba3794747853106f61e5486c55c188563a5c20395c0abb706d481f55c1878a0f941ee8de51d1e14c41bd804521b2506c3cd823d0f223a0c1fa81e90b423a1a9f0c40f0832105474a8e911d26025c40452a19dc634fc8ac8e8f220a01f41e283cf1d22162c1df51e5881e0abc88751879d1a36b60d98e8083ef08fc95040519d220f146d6856d0ae23a140fb8e8300a242aa6d6ce9106f2102c1e283b522161e748554d739d1e3a441bc840b00de025c1e28ee30442109c2fd8e991d0235cc0388101297e45dc8bf82b51d0a3a1c74685710366461c9ae4d738bf63a647488e8f1bca35cc2b691e49ae7) (ReplayFast.packedGroup 6 0x5ac73f81271d2212bc26890251d2510f6213840589a20ff21a2c029005e08840728ee301c6108474a424b806a092c74290ef1d1a092c742843d1d1248cc0dc8e7d037e00d411a930121d9092e0938e91080a3a642b881b91cfa12540b58e7f017e092c04680b31d0e44641908e8c84970d1474485f3049510161a28e89037239f40df81271d22125405f8109056e1cbc3c3831782d639fc01b8316868b06e473e81bf024e3a4424a80bf021248cc7408787011a3a1c0b58e7f024e3a440dc8e7d02120c847468303239a1d8c1a24317811a023c7438e93085216c40be8404849706e473e80bf037e049c748849502121e1a00cd26900320ee20b5c1271d2206e473e80bf01161af4744923302d63a5c0fbc4172a3905ae18b8e99024e3a440b5840b0bf23a520b5c3171d3205ac7468695005e1af4744824b0052088491984b301c606e473e81b7011601ac05f81090da61bcc0b784af216505ae35e8e8902d63a140dc8e7d060607da35ec3171d3205ac74281b91cfa06dc04581271d2202fc0848029005e088415b872f0966038c0828e9508163a2ca8e86a91d2e0c0cb208e8c89670c5c74c81b91cfa06dc04581271d2201ac05f8407085210bc21186db1d263a5c74a878d06fe12541e683b283ef092c919816b1d0a07dc0938e91037239f4014802f0442101c20580e31d2a040c6f287fb1d01092e91983171d3205ac74281b91cfa06dc0938e91017e042401b822101c20b0c15e8e8d1d0e0c0c12581f702de105c20884af1d2e3a4c20285ef0a550c5e0b58e85037239f40db808b024e3a4405f857108321af436c8e89246612cc18b8de506061bbc74646d98d7a049c748816b1d0a15c40dc8e7d05623a1c247936a8d7b049c748816b1d0a15c40dc8e7d021200a401782210d7a039477180e31d2a108420e8e9710323a4a35ec1271d2210640b58e85037239f40db808b00d602fc89290cd0d7a3a246ef84b326fe4ed46f246bd837239f40b58e85062e3a2c1818e8d024e3a4420c81b7017e022c03591250f8215c41108714862f049c18b8e9082d705ac2eec0350469163634a90b282d715b42bf858502d50c5e20c81f7837239f404581b7021202fc354416b824e3a4474c8419037239f40db808b00d602fc0848037006a088421e8e89246643b4adf86d3224a038474386f30f8205bc257830f080a3a4c2d0936d0bba491474b4127837239f42c881b91cfa05ac35e8e851d160c0c746858d1bca0c5c0fb856d00d602fc01b8021005200bc1108d3f0dde1be4744880906d23a541ac8ee30d0a197495a857d0b0618d474c81271cfe022c36c46f98b1a379418b81f70ada02fc01b9233047e1be42169063078a367c8be46f9817e48cc18b81f70ada16346f2823f12463a1c0dc8e7d02d60c0c7468e991b72022c6f146ef856a0aec7448e87246608fc49146bd8b1607da2c6c3e5006e00848724549819e418a18bc1f7062e3a5420785831d310c5e01b840723d10c060dc8e7d005200bc110830083ef00dc0fb83c28603483c0828e8d22ee0c0c74241f7837239f405f8109080e10ac212841f1d2e3a4c74a81bf011e3b8c3c381b91cfa10ac2468e9682d705ac2158e97037239f420381bf083e3a547718109017e1094749808f0d5105ae01b90630b1a418435f816b1bca07dc74283011d120f8474a923322b256947474301806a088418082b30a9107de0b58de50b1a418435f86ed219a0f1405f81f7062e3a2405b830082d7163437787a307c60f7c7408e9502d63a2418086d122050c5e1f083dd062e3a520fbc23f03ee001c114458d837239f42c6859183623a022c6c1b91cfa04240a44301837239f403580bf006e163415982b505623a147468e87037a0234180910f1dc647a474a458d837239f405f8109006e00a401782211a7e038ca5f80e51bca3a040d881490d52418404580030d7e39fc03e8125024e0f1482f4549a7c23a642c88232887b0acc8c243018e3247049b1424b8df21d9c39886f50e320794181824b04520b348de41b9806e0c0474c843d1aa606e41808e99056e3a241608e850a920b0c7469233017e3a2c0ac8de51aa2020435e8e808a9308fc38d443d86023a6409181211a7e15ea180c43d0372047c73f808b0246048405f8d3f06023a2415985490b1a1bec2c38e908df73a1403684190da617ce77196748b1b15240dc83011d120acc742806d023e39fc21e808b017e479c3698cff1bca03bc7404549823e39fc0dc83011d120ac474382b31d0a079421e80e1017e042401b91070de609440b7859f0b4212bc2028e9286030c0474280350242048c69f82350b125752180c1b9019a0084180823f1bbe37944058e90896748cc2b8938b1bae3a0a180c0370602103c20c8e95234a3a42180c06d246610f40dc811f1cfe022c0918121017e00dc8928749219a0c04746905d1d010c0607082bb1d0e07949bf83011d2110f608f8d8c876b0f4477843019a7e0ed20dcc123024200dc69f830103723a441dac58707850d26749856d2b7906e60dc8e99069200bc01482210602038c07291851d0a047c73f80bf0ae2106425941b9844206e4746811f0246048469f843d0a920ed4b248634876b10f41808d3f0442047c090812303723a342a4858d1d260d24017802901c6039473f80bf02120ed41ac835b210a3a2416d87430de6)))) (q (q (ReplayFast.packedGroup 6 0x544203842b084a10b47418e971d263a640f0808f27020ab486685cf043515f6ab88e951dc63a241828077068e01446f2806904423a1c04682a5121e1c6486685810afa038c203842b224a3a5c2e7cd4d26d239f22bece87012e21b42be8e928b033a1c0468ee300a2379403482b7056a3a64746918723c915f62be85830b763a642d0886e82a355c474a8e89060a01dc0288de5044245fc9e784251d1e3a4c0228150860b1814748834700a2379474a8ee3079e102c1828e930f06458a1dbc30322650c161828221012e45dc7428e9100a237942fd8e991d2a0ab42ec823d1d06180469f83b70d060a1410943b780a237941db8e9708163b8c1a395071e623a3a1c7c2b1273d0c167488347071e19f434085810bf6181474c8e95060a173c742430584c6101c0288de5055a176411e8e8304ee3a1c1db81e5060917660288de51dc6372a2e7d5bf21860a5a2c0c3470bf63a640288de50c0a3a541e78ee32a86101c03485811d0a084c7418e8b06d23a0474681b32b7e3a1caf1911b26b916060288de5079e101c1568e8b06d23a0474681b30d5a3a4c2138e9721561a1c8b387a0871f3a4469f85812a8618041c745818c02098c1a3840700a2379469f85fb0c0a3a6474a868304f20a147438e8303c60edc182cf431d2e1684182438f86d63a2a1b3c3cf21a905461ea8150868f59d41a385fb1d320d9c74285711d2215b41c792bd1d26105403b80511bca08847718581056245fc174842b04ee3a5c741823d00860f64298937a8b033b8c2fd8e9906ce3a142b88e910ada0e3c95e8e9300a2379474384b321823a3a259c41509650e3e1b38e850bf63a6415683e107ba3a54747838f044201dc8bf8e870ada56f474a840f1dc601446f28e9309670dec2d083f527a21e4a1a3c3671d0a15b411085fb0c0a0b7c74c8e95055a15c47488077068e0f141ee8e8f071e45fc0718e87012e1e5429c8e80871f10ac2128e971d26023c20243479dc608849f0835b00a23794034838f257a10ac7498e97011e450c746868703820d1c062440587ba3a3c0288de52c5657721c7c07701c600cc1de43678ada4fa218bc103206d0836151910e80a30e3c1068e9900a23a441f288c721f101460288e89231a33fc73e838f1d2a3a047718013881606c41e6848f062e004cb28420d80a23a248c6838f1d2a3b8c7408cff1cfa06c4035840f06ce3a44106848f2a750c5e1e6831686cf0f9425983451d0a0f946ce80511d120e3c74a8cff1cfa0d9c740434587ca162c96983c080a33a04a9a834500a23a621a2c38f1d2a3a0411086d1068a3a442e78e9280a33a04a9a8405249e3a3c1c78e951d020f9474880510b9e3a5c6b98e92880b493c7478cff1cfa1014247848d1d2212ce89e8e96880b0e3c74a83d31d0214e42078ee319fe39f40d88c350a8a44f474885cf06f248dc74984271f150e3eab8838f07da0eee0818ee4871f463491985f91d320fb467f8e7d1d0243cc74b841b03623a448248495004601649d88e8f0b020de474285d907710d1621482b7297d0c5e0d8848f246d0c067488e85053e01bc77184071ac63a64214842f1d263a5c047837f079a58ac887910b09160eca0f7ce99085e3a5c0378ee3080e079c0f78e831d0e0a74b1591de85ab5704b40424b88560f0c1ec8ee300720ddc1c58e93081208e4a798e870fea3a620dcc23f2466446c040416b9cfa06f438e414f854648cc1e893e31d0a377c778412787c24af491c838f0bfe16ca061c383194d02fe3948221057e56fc74385a1017e3a442c593751d064b547448233006257044048e94817f0dfc3bb841525c5019e0da92f680533a046f2802900ce59c2014c0b5044200a415b9194816b0064018801f0066025c74984111d22160c1f0937880cf02dc060822100ea3a143fd823f00ce3a3404091650d7e0d6c38781dd0a5a02d2014ce811bca3a2405f8e85024e3a341ae8de5005202dc06192a71d06161416a82392299049e7408de5080e088401486950a52088493740bf805208843fd8e8d24de02d634a84070a5100a616082c31d0a1fec7464019806e049c748816b1cfe00642038417082200a474b401980323a02014c4051d25006605a80191d320c5c1258e97068a17cc0dc8e7d017e04240d887868033092c74b80b5068a17cc0b58e7f024e3a440dc8e7d017e0424014802f0442006474491a71d2a3a040d888031bca52fc2138e93011e1e1a00cc1271d221774742857104963a5c05a83450be606e473e80bf1bbe164400c40b58be6177474281271d2206e473e80bf096602d435e8e990ae2446474682b505763a247438ddf2cae243c74a871f0f1a4bec2c08e93206a3a3a05ac0e10be61774742824b1d2e049c74881b91cfa042405a8ee324663a547448301056e0ac40a78e991d0e1bb42b883ba8d7b17cc2ee8e85037239f405f810905860af47468e87037a0c0c8c544b38be61774742824b1d2e05ac73f81b91cfa02fc08484d11d26023c25986bd1d320b0c74681bd22dd1af6259816b1cfe092c74b84d11d2612bc2f985dd1d0a049c74881b91cfa02fc2b8911923023a342d082bb1d0d12ce07085f304963a5c0dc8e7d021202d477192331d2a3a2418082b70562053c74c8e870dce1e4425945f3824e3a440dc966c8bbb46142ee82b31d1248cc0dc8e7d057e3a340de93008967) (q (ReplayFast.packedGroup 6 0x6473e8e8d00a2379412096731d0a0c0c427400f801e1f2488786a90d721c64002801522b201f41168e8f079e15b48e28e90801f01cc0828e95003239f407280511bca02340078e8702924f3c8308e8f0d7e456203fc5350a1d01de1ec808080eb127c2528bec80e701cc748807f00ea10acb158e9680eb01cc74880511bca054403a8e85047e01fc00c8e7d037a3a34110807725be3a1c14f9233029e1ae436090e90e92243c16b878f0ada098c74190bf0785053e0a78e9500e63a440288de502a201d4742823f246605ac0408e8f078a475203fc14f1d2a01fc0398e9102a201d4742829f00a2379411f923303723a3c02283d522ba367c0478348837301fc0398e9102a201d4742829f00a2379411f923300d20e0c0dc910f011e3a4c0dd856d1b3e07961e29052837701cc748808f1d2610948e241b980e63a440dc9063037201cc74884251d26023c1df856d037506e60288de502a201d474283c5037105ae02283d521a9053e2fc816b00e63a440f2814f1d263a640398e91083e088403b81ef230e4b7c74385a100ea3a1403f8151053e01446f2823f26b6243a0f7c14f1d26023c0dd80731d2205ac0f2c56d1dd906ee03f815100ea3a1414f80511bca08fc91980692cdd05ae03981ee829f01cc05ac14f1d2101fe03f80b51d2901fe03f8e9702a201d4742829f246601446f2823f003205ac74680731d2201dc20784091d323a4c04b920c816b01cc74880b51d321054749814f87c2414a05ac07f1d2e054403a8e85053e48cc0288de5047e00640b58e8d00e63a4403b80b5241901fe0a880751d0a0a7c91980511bca08fc00c816b1d1a01cc74880770442103420d84131d2a3a6474982c321fd006600c822102a501ce0398e9500fe02fe2fc8e9880ff01446f2815100ea3a1414f823f24660ed2039c3ad02a201d4742829f00a2379411f92330442374418083cf08163a6405f8e87012a0af407180731cfa1644415807e817f01d474280511bca054411f829f081648cc1e7869f0ada374474c83ad0602079405f8e8d0586053c2c88e7d245a024c73f81bb1d2e1a54a9881b90b3e1cb4128414f80ea3a14046840b00a237941e78151053e08fc919807f80d201fa05fc0751d0a023420580511bca0f3c0a8829f047e48cc0348dad00ff1f24b42407582a248cc0288de500d201d414d82c105720afc74c8e871d1a023405f8e95081e053c74883cf00fe3a0c0f38733042a15b42ed85d70d0e168474b8e9325ae365c8868e8e842b01446f28151246601d415c8e87017e3a540a78e91079e01fc9f18e82829f053c05f8e9500ea0ae474382c11d3203840a8923300a23794ad2858b1d1e4af42598e92829f01d41608e9902a202fc74a82b91d0e023414d923300a237941e2807f1d06053c10a822f1d21085610a856d27c508561528214829f054403a829b05723a1c05f8e95011a08bc748821b029d08be0288de50b1610141258e96829f014405f83ad07dd02fe03a82b91d0e0b0474c8151246601446f280bf078a01fc74183e107ce3a447479311029d07be1f08e9080ff010c120807f0d821d24a9240bf817e456c74840bf80ea0ae4743808d057e3a341608e990536054491980511bca01a420c80bf03de3a4c83d8385206a167c1d28db700ca4494741873125a907be03a82b91d0e0b0474c80bf08320afc7468151246601446f2806903de0b64741421b80a237941208e8303df079c96b40bf80a2379474783cb017e01d415c8e8702a20b1c9f196551d0502fe03a82c11d32106415c8151246601446f2856d0afe08bc0f78e9304363a3c0228379079602fc930421b960a41ea0f7ce991d0e0b1c0288de507e216842dd80bf14460f2c74792d71d060a3c13289d8817f01446f282411d064b5c9888e8e80eb01d40a880511bca08840f78e9521fe3a4c10d8e9105aa02fa10dc1ef1d2a01d4110841f01c600cc2c59174817f07bc74a807504420fc405f8e97084256740718e870bf23a642d085f90bfe16dc43740bf80a237941e88411011e07bc74a8151246601446f285f91d320a8c05f86a522ba15b402192ff1d0502fe0288de503823a3405f968483df05440288de504363a440f7856d0b0a3a6415182a5042a0b561209682842b48cc0288de506ce00f400480430ff23a0c3c581e70e92464410a42a5881601446f283cf24661ae436190e70f46140a0f7c21b1d22054416380511bca088497f8e83008609041b386c10e92466411981ef26a5054674483052ae23a540a88e850566086e2c582d482a355c474a8e89060a01dc110838f02a2103c2048e991d260adc04b80e282a33a249678e89068e054474382a52ae23a5477180511bca01a4203808d221e1c649b1838f060a01dc00c822104363a4c04b80e3056a0edc746421b9d120d1c0a88e87054a55c474a8ee300a23794034821b080f0e3c0a88e8703ca3a2c744830500ee0d1c11080c1230e0ad41b480e30bf60ba404b8e9904c63a4c2d08f42871f054474382a500a23794ab88e951dc63a24182834700d2101c2158425085a3a5c7498e992c56086e2d0808d263905460288de502a23a2c11e8e832ae23a547718e89060a01dc034822122fe0e3c9e7842b084a10b41b48e8f1d2e3a4c74c8e811d1a0f5404782ad036640fa0a8d5711d2a3b8c744830500ee0d1c110857d22fe) (ReplayFast.packedGroup 6 0x3a865a7849b16893a6621786069d2f123cacd4e95808203bc03d4e93811a0a748874e91992e170c55f4e8f86722662746c5850b253a2e2f086969d13193427f90a48db31b641b04e87840a549a4c5c63913153a1631b946a9d070c4c0b04e818d02151a73fc42907f939f623982fa91eb23d4a084e739bee057a734c091051d37de01b8025028537d638686e90f29379683b8d549bc7039c8f7418f89ca063c38086fd2112424c80b48fd840a23f2651c5bf1945377ea038c909baf074c09794749ba350bc38042a785560a9c7dc4dcb87da181a6ddc1212cd536e63258645175d36de8488657179d36b666a8d009b3f418c215934d077d367609b813f0075365e7ff908a8f2f06bc3cb4d8d835e568a281c0450a05004e07b80129aff193ca754d73811a574a6b1c40f1bed35862e2944891bb00d446e4d53866e5112463c667118d3546275928a9a9b13a49384d3f882237d23c5c6230f1534f620590409a2309fc8564cff81ce57320d1c2e3034532de0689566994f122cad04c358306565a5fec5c52b15009e019802690bb172442e4bed89de4a6254cc5c51e89288e0448ea092b703fc932446b8cce11aa2fac3550be901c6038956e92470cccaae490f8b7e4c6247ec5bf2a45185631d8614819306c406448dd804232da463c63d250d21be2e193f490db13b482c42cf88320b3a013c01f004d217619a9536905716fc688481d865e47c240cc51f1531202e278895a901323f4a9c48038b6616e421693fa8ff7084c10b81e92aa90f6e1ed91d8841b134410647af80c242ba3cbc0e92c751e560db95e0813b099c04e479380be0e141d2478f838a4b7a3c6c78d07a20f341e48e6a8f1b1e341eb83d31ce51e3680183d91cd11e2e314863106011e0e15f82368dd70e0c37545dd8bba0a623b5c4f12b051d9e2e495f68ecb1d6c18447638a021cca3a3c51d24691d0e2e482e30bba54da399c1d31dcd1cc630d83088e5f13cc396d361240e12020f7c4f5066e4b340f7472b89ea151a38fc63728e51c762a5948a8e371a742fe83708e2b13cc2a047138c824b120ddc33503751bee2a3903902bd1be619995888ddf18e431d8c2a8ddb023488f41f984be07e236fc2bf04651b663b583088da3192ca8a46c18e42091235ec2050ac91ab67df83c91f791a969f7861c8d3f1e9c31e93f10fed17ce025839b2b86027a2b2c63d0f4a19d43e887550ac917c62e182090f9a1d342b2d6150ac9179627b83330355177610982170b92451a2e7d1b723ed16ee0e686950b76173c21781790a5517660d881d88b9f0ccc0d345bb89e213d49ef45918cba14642f886968b13191c85a45818b0228b22c2d23f20c516069ea8a24816f12ac3d687af21ce1c341d980c1016e07622bec4170a66122c1d996170955143e20e83fc8a070f5c259d595223a4b72203c10d0dbd101620992e4876f069c02d81a4876b1abc3098562871f4674a9883248693171ca5140bf866a02fa1a3c11902fd0c1602d9154860348fc1df42d999aa345216ac20504420bfa15ec521057307343af42a58b8e096c198829684a31f343a693490ac9092e2df8c82846318f4818422f96a627ac53c93eb16a908b62ef88dc8457179490442298c2640a2110d3250acd058e030805702c5086e42e8324842b1a041b7420d838e2ff20f7c33706dd06ee171836c83731714aeb85b282d755acb0280e282a309bc8da82f8829f1b840994149861612343f840d9867e33c205fc5c92bcd02d60e6852880ef171c12d85b880e70ccc320924080a319ac31d93ec805303d41064019866e0dc2008c0f72461003e0088e85003239f400780730052430c74190e32cd100a6028800f00e63a2408382a3017d0046007829f055a435a007c00f00a201dc039810700223a4c01480b48023006473e8051082a104c0084077801e00a47488073019e0334110810527c23a542048e990e263a4a014c0191cfa01442058419082e3a54008ce9900523a5a007c00f00223a1403b80191cfa01cc07280cd00a2379411b90c51d06090474481050b163a547408e912cda200a03bc077001e004474280d900e603940288de500d205248784011801e006473e80d90b22004203bc0190b2239f2008c0771d12004400c8e7d00e6039406780511bca01a43e4910f21e247fc35c8719000e020411583c5076215b41e08e9080ef004400780d9003239f40398e810362041474a80e500a2379403487c90d7201da008c00f003239f403980e5019e01446f28069047e3a240828e951d0206c406c87c9221e1ae4885915900223a3c00480050d52088c3fc90eb1d210366046808b1d45004603980e500a237941ec807c801f006473e807301ca033c0288de500d23a340de80111d12041474a814f1d0a0c0c06c800f1d05053e0088e891d1a01446f290c31d06010c03993e9003239f40828e95037a039403482312b7e07c4743858926ba446c950401180a237940088241047e053c74181e71d09004603980e500a2379400c8e7d1d1a06f400893311d0900460288de5002205260218e8303ce01cc00ac0cd21d9004600c8e7d1d1a06f40288de500d201cc07290f11d1a006473e8073019a023400180111d0e005474181e9029e052435c90e902a24a9c7424151860608a20a7c073019a01446f2823f21da3a120a4c07301ca014403d8de4802b))) (q (ReplayFast.packedGroup 6 0x86c58b8b75142e2f6c60e4c2f8b4617e42a24c29840a285a601c7d729152a9640c8aa50cb21bbc10d898716424f5c2ca8b7d143e30dc62882ed2b02195c22782230e9651e43ab8551061249f46294aa58c7e0ccc27a92ea9033308440c8c1b0dde086c6018aa50fd21abc3ff9089130244fc58b4af98d1e1a5a552cc0f183e26ce2f0830f04b64a1434786290d2d206660d8c21003a0ccc9868819185213d458b89b30c4e188467e8cb102d526ce27a8333075642a424d8cab13662a9240cc01d09ea145493a881915f130b64c192849853138c60b4c278b2a307c55086af0f9e30749f585812745164e8298592983f170c5504c0f8b7e307a601c4eb130116b624f8c36861f178428a830f0b5a43843158bfd064256c25edc2050a960bb4a87946296f3170c2df8aac96af192461b4a19803a55ac9379486930b03f40d3468fa43a41c45fe466f8b8a155c54c95e9207a0ff401c8970899b18ac67984cd243d185624d8c148c270cc4857421b8436199c611460984b64c5403b43b5893630fa10dc66904360ed43048613185a1854a108515287e313230ac6690d1e184c5ed833b0c2a313410d86090c7e1dac4c483b5185a2e046eb8b348c2b086c28a94c70435184e3048659076a086c30b866d0c2617842e286f9061e2c5c30a866f18563a1c50c466f892e305230acc290cde19b4625898516f6300cb0786152b0118261da86690c1232ac62d4609876a182461248cf985e333c62a4609843618242d6c4ed0a2a18bc31484d50b5a0c3a304c21b09da14542f085c50d3a2ff4187831528950ed61da92b304350ed610d84ef08ba19a409488cf08fe0e5c50d8b350cde19a430b866d0c120bec3a890890fa20ed46294a1b803a1964277845d262e190479894ad0c6a286c26d4983803a46da467c21b119e23462778430919f260c00e821b262e233c79884ef08ba19fc46884db063616e2468c01d04364c5c4678f3111a1260e4c188ce94370c7c93d4983843613bc32090a891a30fec6ce825f17f9233e3348c5b0f8b313424f8c3a886314542a0430f8a2a1a5a10dc66b0cd2311c2e2830f043631043478bd50cde23443b787c5119e0b1c303843113060cec1ae933921c1260e468876f0cd619a462385c5061e086c620868f17aa0d840e9898300e6309c50d90971879286e3358669188e17140398c270436310450d84a51891286e3358b7906aa19a462385c500e6309c2ca8c43143608dc62283a116ae088c6d448d18cd60c3c30b860d10021d6c3308c49212e165419d8a1b188a42645bc48cf8cd619a462385c5061e086c620868f17aa0d7c1b2833b03a649ec87089830c5a18a4ac288cd841a16ca187c66b0cd21784623421b8cd619a462385e1210e18a4316866b0cd2311c46680dd01c20d5412e830f006e086a466c01d223e19ac4688c0f0d3a146c07180e5210e19741e08669188e18a46228b790c4214b43478bd5119e23342e2955717fa49bc4c182391436088c6d98dab1af236946d78419039e0abc8d54c0f803a447c3358669188e421c3478bd50cb23124468860d06760d5c07184490b8a303c303511f8cd619a462390870c524a1434780cf05d23582843c66b0cd2311c88c90870a32487a88cc3550bde1a62843c01d0cd6421c624868f17aa19a462388d10c2e18342f085c524f6165450d833b06ae31145bc80e30446385c18482c72445421e00e866b0d1e2f543348c4711a218342f085c524f60cec1ab80e3181e385a838c55b2b591a3e00e91190d1e146428d834f1c5e0cbc843468f8cd6447c3348c47223244cc31686290d1e41c410692eca26719ac88f86692502311a88fd119069e38bc197851d0a3e00748435119869e4464954817b003a0d3c34e8e2f065e4a441738370a23319a433590e1188d40be2e38682826b05d409a48c98cd640ba42ac4fb258d0076464801d10a934be11d8d2e9e03392471c823b1cad3be685482729bfb3c046fe823d1df144361d580aea20f0d3c8a5510389da42a2879c4ef25593cae11e8f2aa1db0cec74450e98222435a872c40b0765438e25783fca1af12bc0b6401da19a007273ec2ed1cf90076221801ca1ab196c33250cd89e642da861c25f065506a603181a8a15f171c95192a4a15b11748104ecf864618d2562c4f7090d22b64568ad309362b12757c4a514e93ab602a808494f7546453d4e9d9d3a3aba0c3cead030e061477a4ead801e060c75c4e9d9d5a06240c18e9c9d8f42b476780f91d8d42b607580ed1fb9405633d83749eff3dfc8054f77881e106c20a90148a930e0c1ef8548837b06c40de8f769d5302240478ea8899b13342138cf280cf14d4033508b881e0a8c2ed507b86620c926dcc6491b7141de2048433226e0282839c4f3090d07de04581f6a0df367424150598c6a119623284630075410634c852aa07f126c2528a44a06f103c21c502580ae085a80bd1fd07dd10a603b842925093a5602e82169c2f11243034e07986a558c74a4e059c0e385c0d88e04a007171c2ae82590b690cb6198825b2269086e10d832c91cf10a44734fbf812a4ff27c5c48d0f29019e20480f700ce460a633cc1d18ce0e646494f458a9608142b34f43a86a3422798c55b0aba3672778c32f0649169e33385a6802b00540424ee5aa2e27d4771c203040a2a0209ac13503413a8e63584eb1331) (q (ReplayFast.packedGroup 6 0x13ac59450af932e13ac6344a698cce29a2792c167022e05923b0c35d0ec1235e14f88d696473c9459150a780c2068284cc1cb03921a6a83ecb59094a2cfa838c64b0c8e2efa7a0d4f11a093a7e319954a84ef311413b897e9bdf086426c4b6196c23a7c6f78f4095072a0c6324c5998b23192837d4cf2929416634a90589867191c6194ad195a2322281fccc7094a343a5a0d4d916814046a578b2e9f7f2e2c2738b849de7258c2748b8a98db266c2758c6c9d2b2f742758976993728ac274892e98b313ac4c948d1865e23424e0c6670cd22702629cb8509d6258a626ca2509d624ba621cb3f09362d2a4b0c96114b130e60e990a0986719243258ba898630b8c7df4b7f96fe0a42615cda92a6130a63208c08984f071c6134c2389ca2e2260fc4e518fd30663a5875720f1303e19885c912fe0a4414a8627075646fa5f4c4a1094e32a25ecc05d00c206aa5ebc4f520f929a63348a68943740fc50d4bd589e610bc29f4bd389ca32025e5d4a704312dfe8df829496fb13f46874b7b89e6190409e8ac50a8e0ccc604951303552de62df8c9a96ef13b43414b69866e4042591cf4319d92c860b0816500aa526a585c62f09a92bee2738a2a947354344f54a21819652a23a1c3350e85287e3208634943b10fc22380e2943728dc24f8a3894130e0c87c49f785223a5414a49e3822a436a4e5cef3090126264d387e8930f0734071443189da10c209cc1390075258624f8a46928f0cc4ab9492da91e4fdc8d148d989d22c7a46ac2ed17d123461708daa919b389435b46158c2a304a44fd65d18550ed61da8c30910b16fcaba48578a2a308a42ac4ff1dcd07be99081ef258d16b642a881a8b27164c92e45158b5a42ec28a46ef852a415474a45158b5a1454377864109de302446887df08ba4acc0948a1b1542215c8388b7912c224b444f8b0a90af2f5c50f8b7d130e312c4a38b208ddf16b428a85950436262442b87df0dde221431c8b7912c224b4466889f89d218e410d81d30cea1dd43aa8365113e0b3435e8a70913f27dc4f19509139522164c4851510ae1f7c2d686ef04362f5c5548a1f2132261c6258c5316420b340e985c115f5215e2d685150cb213cc5ab921b11aa221444f88d9189e215a4c4c5ad0a2a1654320821b0b921d9c60483310e26137c51086ef183618e44c488cd97a62f545858a0916d223345ec49898c720cc42e48595043624b44b08edf0f4a0cec84b94211732172c2fd954b2aea0bac59a8b2318b1258650e8b7b189a313c58f492d925a25844a68c4f13111bbe2e286ee9647303c2a58c292a4d260632c85e124f6168c0e685c90bc2486c93d868f05762862466c45517b51f8e2f085c524f643843168629119a0c9a2d6cc210b5a14541978a21069e1d7c5bb8b7f17961f7c4c0821b0c6e1abc40094e70fc62c8a5e5c5ad0a2a2ddc5bf87df13020cbc510863704362aa43579089164250ac5be4b7f869e38bc197864109e61a0c5bf8bcb26812dfe1a7832f0a361a742fb837096ef14542d6834f0c824ef426f832f0ebe288410d86d1164718dc10d912d16fd1f8e10d8b230fc62aaa2d6cc210b5a2f423efc7670fbd2d5e88f912e8b5b16b45108331163b307c60d4a218b7a14543898c1b183e30bc60745ad963a16b431b851516ee30646198b572bd628842748a1c944357ac31b821b18723b7c19d875f144130e610d8aa70fc62dea619c21b0c8e41bc2749514983314545bb87df215d2dde31b864104361d9c60484df0cea1fa43ba87ff29ce42bc5bb849f1872429a5bbcc3316f52d5e10d8b1f21fe2c8a2d6cb1d0b5a312a3efc64109ee1f7a58ec51516ae19042798c0920fe234458e95eb125a30645bb4b1d84362c6c58e894d0c921394a8a4b578a2a19042798c0911a2310c83f898709ca2d5a897ccb102d5447e28d8540a0ff0ccc83f50ffa6663b7a857c94d2bd624b261cd33318713be69a884be8fbf0ccc77c45a58f961f7c2d250998a2a261c27484e5189623446214b7784362ddca8a4b5784362d5ca8a5087986e120260cc4e5182d26064c084e9183142168a88546a05b18f4816507f827a13dc0d585472a262b12838c48108fe04a4550839701ad41be58f95f5154d3a3631786331d19416628d8bcb06e1415eb1986bca03f147434e4bcb85ce2f2a7dfc34f00312f2e61d8da5179520661a78819225d309e267817f05ea41fa592c6492a29145628a8c12954b080c9f582cd16491bbe32c8cb10bc2486c617927b0b460d5c7df45158a2a2a9460d95610dde086c613821b185e303c58b86bd142d3efe29180cf2a861b5a00ec01d1f7d3cc600e905888cb00742324eeb803a41ba3d7c01d0f5d200e00e88028f1f00743c741ef803a07ba2e7c01d0b9d05ae00e816a845700741154e87803a43fa36bc01d0dad375e00e96349b6700747754daf803a57926d5c01d20ad36a600e947e9b4b00749484923803a248a6cec01d252935e600e953c85c300741704cfd803a4a32667c01d2569315600e931e98a3007496f4c49803a4ba2623c01d2571311600e917a987f00749064c3d803a483a61dc01d2109038e00e80e28077007401d4c37803a407a57cc5e104b62be2619c21b0da130be2f0928504b618c4314921d20da083434b4aa58a2a309240cd4650d31145640c8595154a1bbc6178515186e113c2288c32986f) (ReplayFast.packedGroup 6 0xd4c50e8faea147170c63950a1846a56fc0f98bfc9d63286c52e8a4d092e28fa752c15302bd30de61b93da9d2b096c74a48cf9b5a233a36fc63922ad0b067528eb1001d08ce11986df058141963148bfca0b70c142a34d9b8b6a16dc2ad83fc9b2b44f402d82a486cf010c1b34d2d9b2a086c6cd83cf1a59391611585b4963b391458e4b1396263262307c60f19a915d62a58574a037170c55b4fa9a8ba1734abb881e9e4b53bc6504ef189fe1cca680c6670cd6340274ac32b1d2a0d1a74ec32506b23a5619281c506553a1607082329ceb12644cf4e6da9f2511a232d32d08ca135a3b2c0e129550e56315862907291a2e328868b0eca2082722ce91094e37ee63285c3156137e606f94469b7358bc1484dad9b5a330c1cc8c969b5b0e646354da989d231f266ac63929650b6666a82d91b5a13f46754ce79e6e3fa41818fc89993485c2a342b385664dba5b0cb611bcd32ae6fc823b1bf5316e27b83a08e3736a438d4b619d3a08f45b04c5789e64192629ce47079239120fbc29f03ed310e01283be984739b49d98e7486d316d42db80971305098616f836904c23bc25f7c063074d2fa61d0878c85b70a7c16d40c9882a03225d8c3510dad2cf61eb83d11fd50b6e078823f05b6452403d4b3b9956339c664849918b52bfe792836e958b03bc0ee49fb87ae0f4492a82411f5525968fd92ef0b4524d6390824691d731cc24d8c648fc311743f0838509b5200627289908c3324d42728a4e828f0904878401b8036051c5c8461189e64a5a0a3c14700362e3222dd22117090b061608698828f1844400801b028e314c22d84a726362dd20a3c65f028e18643248db90862308c4b34619a2be0e5c95f91628c23006c4008ac50c3219a44fd95150c9218444b2935711d62e5a4fdc6190cd2545432f89fb15fe4d5a562c01b1002186427986690c6e52943ff86610c922c047428129158a121a58dc96b09ca2ec257fc1291d09200600d88011f7e3bcc09e92b3245e2e2a562c39722652af694e8b9a9003006c30c86370cd21abc40086611866165c80d46198b7e2e3200dc01b166a192c30c86610ffe1d3455e8b5b003628c230cc01b158a186432586610ffe1d3457f8b348c3330a430c4b19a6be0a6230cc01b0c312bfe4cb958118d118667d48c8c88eb186423a4ac580362b1432f814718ee126c634439389e205e41c94ac597ea006c3b38c68934b0254048829693134d7c72049618aa21734a45494d8b924caa472cacf09362b7244fccc50936338a2e0d31711c914de29b84a709422cea29bcb1b09362c6203ad35f249e0a6200dc0750036310c32586690b7e457c29b846d2a2914de2df86690a6e43e436845379676128458c931b29ba2cec24f8b3c8037192c33087ff0e9a197c00d932320de04a44fd8c652b02269219ecbe9113d051e09e89fa82570cf40a3830a80eb192c03a86610ffe1d343348637025614dc5f78ac516f625344c445378c96198440387750ffe1d343348aff214625842e090a116b61b4429b8b5895ff19a432585bf0a9a457c814801b0da20e5c53d84e1257e5002095c641189604aa562c12922cd04ae03a865f062604ac32586610ffa408c09e8b7b158a0e5c0b3915f07d62bfa625c4f318112fbe00d90cd162e1284595494da566307a46cc8d912992bfe57f942d19ad2bfe2508c4b153a315a095ca95003651bc0954a95952a3222095c6690b7e1b4203ac12b00ea192c33087ff0e9a2bfc588897d2b022fba57fc5bf0cd23a54368412b95fe01d40954c2989e630a2095c64b0cc21ffc2798637025604a49598487072e457c89a905a8257192c33087ff0e9a19a431b812b264616fc8af894b0fd20e5c27292bf161d416e33494b70fd12bfe03a94c10cd2192c5f285bf2a2901d603a8aff0252192c33087ff0e9a4c8c5864aff8cbe27ee27a8e8325a206940d085410a8e072c97e86a78042054a03acbe300ea192c35394708fc3117482d93ca8d4f403c1cb87cd268a2f9222dcb9b15fe58cc4fd437d8c9619a4a8a412ba6462c4200dc64b0cc21ffc3a693232c3e01343fe875705da56d43f086690c6e16fc2a692b122be07fc8bd8eb30da21fdc09584e506fa1a9c00d845b0f0212841cd517b809a19843ff87e10cd218dc2a692b122be07fc3fb810f06fa471c8e45177840a54128bad3e91196181a8b7d3e9046e232caa048d7847e235a8b3d32316612f365e69647040629ba8b1cc2312c544b6896898ea2870efc1c6847ea06f039c8a14db781f240da306c6491b6d0276073809c84531834114407f881a01fa304c3310c11237601b88dc98af145462b4ea981163aa20a4c64f0291457608995b2a2b319a494450f180d243c23fac4090fe94556333930a88d716fc235436389d20d8a8a7c06b2a7545360e4914e9baf02446eb45f581ba17d28a1c04b243108a63368228a27f03d49c64011836a004203fc1b500fd44f62e396309fff18f4a874dab9ffe36aa89bc94f09ca2cb2746c62b1d1932be2e48712876b0ed425084a7195d44d64be84e517f131261ab83551891320e4cb84e519052bae5758c8ca26718dc35795150f9e183c324864b0ac62e9a57dcafb14493c960b28f252cd5307e60f8992a147428c573496592ca126c4b3512f93da1294a2c50ffa1fe24ba896c4e1132143fe2728a28932b4eec4ca50f9929e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x944173834f066e1f8a301c25105ce4c8432f860326420cdc82c860e8c070d3c301460fa6420cdc9a184490e35180e3af872085cf094488382e70c06183c128480b840608a2307c32f069e1f8c4d3860f2bd657d44ea849f13a1183e30789ed093e27a2307c34f065e1f8c59a875f1866183a390c69d0a32146c61d918706e1183e5728a7288e71c8423991a48c070b9c128834f065e530c3f1875f134e2074307860320dd183e83895212a29180e320834f1c5e0cbc0bd84ef203e0dc2173c2510c060d3c40e939d05be0b9c92885fb0d39180e128865f0b8a178490d834f061e4384a7e868f0a32146c12e8c3b1431094630182510c1e28d464c8ca32bd50ed632088ac84a3202c12881a312f6183c1da82e3277e094c3ef85c926260b8c89487ff0e9a1f34322914b15220cec1a688130b96181c50e8abd0a9a32ea55ed1a10b02158a405c97b04a20ed42e4880b22960cec591881a9553096c89e8b491b2a008401290f313ba18c48c092a493bb01dc21483fc92f70944171897b22521ffc3a686450cce183c9df89dd0c824ef426f8aa904a2183c4bd82e3277e277432093bd09be02fc89487fd2046191433395151e8231fc5c695690676452a4eed1290ffe1d34322866728da2774554d515152316fc518917717212776a3686450cce54547a089dd094a4cd24eec4a5198125ee128931305c617248a5833b1026172c3038e1711d71104170460f8c1e2ce22d6c6410b59180e30182508e3f552c294460f84a22cc43078603166a44a440283350b920b8c44285cd1666165c58f460f83460b8c2e49129100a0cd43018b35110a172c303837105760d3418e8cfc8c070b8c9df45ad8b8e315a1dad14b067616b2114c2290c1e5452128c60304a223ac4ee42518c062a441da82510c06190431b86670c8a44a43ff874d0e421c7c4bd8ae5166a2cbcb16894f066e22b627b90a88e3f180c89487ff0e9a1c84333905714e5180e5168b411579094658983b504a22af456094e30e3d09461da88ad04a244a43ff874d0c0644a43ff874d163a2b1c5fb859715512fde24c8ad4876b0ed45894b69a64a49621dac3b515220ed455ecb63178a469c5794a91958257d459c471fabea2d121dac3b50e3d234e71983cb1f3d1c7e89487ff0f9a1c7c5488abd12f6234c98d94b516512af689487ff0e9a2c72548d1290ffe1d3455c872115791c7e89487ff0e9a2da4548872116b21c7a5b4d1290ffe199c5b48b5917ed2da689487ff0e9a316438f8dfb132650cc5984b59ac6643e2548cac714fa2514ac08a9084a30944589cb1313bb277453295f513e92c4e51688eb939a25ec4f24251a89a094458988eb1dc654445b295f515ed23ae5b18bc5236e2bca128d1290ffe0944475864116b251ec5b48cc5027a3db438f95eb2675331638f95eb28dd2da6320947b065e199c31b8cc5027a2da40d29409268d3316a6187e896b344a43ff874d0cce18dc26f8b410e421fa25a0d1290ffe1d3455c8b1d96622d6c5c648eb84a213cc32f88ea95db40e4573c15b090d2af6af58a728c071c8438f43b589e61904ae3871509f6206c19d832f269e180c1b84251876a51345ac9027157a094453d8ae7094a44bc662897b139d09462b592cb168240fc89487ff12f609442388ac895cf29ec10182051d5d202e0bc880b216613ec313881b0676561250dcaed215523960f985b4915b2b44b1990108e43170c8d2917714e50ed632f83b5263616721daca1b115a2b9c1da90b70cfa110ca2991a30e3e227c4728ea1146a080c2f887211ce614ac217842b0c0e2c741f74e73a16e1a04a2981cb039a39cc1b88b1d80f20b1c12343b58cbe2c741da4e739ce6405a8ccd1991459462e01a817e95cf31646269633226d286e32f84ed11d742dc2ce48ad872e23aca2691a31436409c55e88d3115923ae1d08397216e137c4758ae723be1ffc8948a3511ca3a8446987d30eaa2d6c5d0849b175d2b9e6fd85c309362aca55ecad1157a19843ff874d20fa2b9c5ad871f14c92b9e8c58ae696b337ec33084a50ffe29ec80d874d157a54145ac51df8f9a4e8c2b5871f2a2e2d9255acc7f0b862ad2859c337273141de85993d88fc303b483b47c5a93a1f120bec4ef02fa1f828e6c5f90a8d33a6333866919d12fd65fa9500a38f197c61244cd899a16ca8e2cf1b1c8e38da5b4c4f716d14706b1f95b909ad3a6629492471d311c6e220871a876b1c7c1da47ab825e1eacac051bd865e0d3c3f151b7a60a2d6a58fcb1f095251028dac68105312d2689e805f05492c7e5a484a1163d46ce0e380e2a34f0804b0f51a58b862a1a8ccc5c313993e6eaaf8f9a901306fc4044cc5998e33148cc8a40a34737ec24d90a3156546669f58acea32b15040e586faa323029c0d3518d8bf21e328c5c4a5158d461e33f91858c0e110c2ce506583420c8434c501f987617dc80f4e479e36391c11d8e548b27178432e85970aaf155c2c94a198bc2181c50e859c8b4b16949d646938b921a4c34a8a1895f3096c8328af8a30325fc0bf50178886405c2a245efa0aa490a2f6c5ef0bda038a273c4e7156145fe2f3859729ad45f62e29306a2f71954111957927d5459e2e480cd05ba0aec5bf51579332139464251498406335289ac92909d22752601c54d2aee300a244c489061944cea488cc2a1e318bc2d950cd86a2) (ReplayFast.packedGroup 6 0x298c4938af099fb0734628442988524b6267dc21d07f9202e328830929621fc23d3c2230b9f2d6c166912a88531e9c3a68eb309d6202a0f6c5c5065e096c17181a3065a27dc9f2821d00ba07b483a85cf08524e3a4eec21d13b933c6af683d9079a38da670ce3107a23e5a4c6c33104b62632662cd1d18d5058e1898162997744048dd8606994701bc0478411221d2f365e696471622080454d4c578032006a456c641066622b2625ccfb176e088c52a45df8bbe1672619d54b0a5501de952863100ed308e0bc93990c4e41b23f9c63d0fe5303e8e992d697ef160c9774bdb8812436224ad0f721ce125420b964f25e52f66022807d2c1603bc7b74bd5a9aa41525aecc99171a0cfc5f24b0b96162d745ea823b1c8e123c7054bd59c6e123c7044b5d9e36090411f8f1e96172c2c2478f211e5638325acc9fb16160f247294b4d8bfa36ba591d06b29ed2c7e9b383fc963b040c2a34b1b819a4852589c78d0cc60c02585ce471f2d232e3c188cb212d2b2e8fd92ef0d2d234e4698f9c95833f1420b8fca956f0cec0dd4a959dda0f04977954c88e70b046f683c7030f061c7a581871d563ba2201c2c1079237b21e7c3cf08050f5627f8472879f308c1e783d52009200e2808802952315448ac48038c9e5174ad59442884b10944014a578c7a27ba185c5c3061528e6102947c890b28e4a86820314f106a633f8374828313dc0a081a9090928c62e1820919a9139e2738ab6936f11045ea860693432d747db430b8cce0c2a475c639219d0c2e104830a900313a4270849f13411fae89688011b510c2e31c830a8e87171472246a385120522015c257005516b6a3e8b348ad7025473443a780b20e9a0bac175065515a609d803a86171abc6708cd4843f081459a421d8072513a016c5ad124500661148019186225a200cc22900321d9c4b44019845225a4171802d04a200640fd833b0ad2377c32291291026206c3ff87fd08361f343a68757275a28c459a8b9115220bb4a2894972a2240a42b595b50616087c10e804f0216153c2eb87eb11e21a8a2b4c96905c608a400c8251066e253427a8bd90e86029c4758faf187e4d0a016c229066e25a44a682e30cbe094400c8569005a16744db85e305c126de19b894d1f5e10fc170402d8b92096c016496984260942496c5c3229123562a58ffe8c33096c74e45ad84be36aa2c4c777230512e658d84e90971143e30c84e929f512e6270896888e714044d043638cce19ac52b4229845211cc25c814903f6587c0a481fb0a8616f4afa801b1716258c5b58a87125a1624a7382eb100e096c1b1422988e608a432588d5029108a625c8473029207ec5c58ef328fa2e441148b051532177c1098d111f5e12943a18b85004a519c287422983f62e3c323947d1722129411490b529ce2e148d282eb0ffa02fc8118b8915f24a0c8768b94897312e4239814903f6587c00d85c5029207ec2a191a50b5a24b61168b8e8b5b05240fd94e70ffe1d3419882ff0e262c4a25cc4b908e605240fd85430b7e587c5c844b98292171425c8b051532177c1098d11066a0b8c7d782550e86385c74380250a1e452c2768b770a2e0c84a6544b988e605240fd8543029207ecb0f814903f62e3c8d294e70b5a1ffc58991f888e72b2c239801b029212e42b4c22d042512e65868afd0c96198440387750ffa408c40287250ffe1f3400d814903f62ccc25c854b0b7a2b042b38569088624b44f28b3920320b1c8be4569962e0e645949607189511ce56585690292165c23985368ad312e457e814903f616fc5608b350ad208b45994569a9ce152c2df8b35158216b459487ff100a1f343ed856707322c5c22189e51f5e172c38e44b9829207eca888b3288e7084c19a8cae861f0fc425c414988e62a54239830f183e09445f28b3100362e340a48c72861f11cc59889b71932094400d8b8d18e6126c6328b0b09e6171418785e118fe13343358568961711cc1288b31171a326400d8c73093631942de8e7d02524f6c95985e1099926de128847317ca264c5c68e7d067e04a40978c6518e64acc63f8507136e060c77341f985e607e20a4c149061e32620a4c473183e3164176833f256604a499181490e95133631784cc8293408c3ab814885cf4efc173811522050b9e173913d0c6200944ee451389da3022173c2a5227a4a9494193bf05ce00840e2817f2aca10a428983f91615202e09782ff0ac25342239cb1f08e658cc591825100362d64a37913715fa192c33088070eea202c1878b3890170cfc6788aa914e511ce5918b1f04a2006c239864b0cc21ffc403874d0eea45dc40593bf058e17ec58e835e901729cc560880a88e7094432f831300362bf410295eb08e62aa46ca8b131df52d0616393be96472c7c1288b6b0c962c3498291768b27171458295bf0b252c7e4fc864b04a224bc00d86610ffe1d344f295f52b0227345548a24963b0cec4a34acb95962cba589c963025e2e12572c9e914ee4fac5a64ac18b8629ca55ec54b22f507e62ae81f888cb13c4232480189c22002337c5df0cdd286631e947882d7447c0b549ed80d645724bdc0cb181d1fd62728ef88e4313b42a3471b81ee576a307c37b0fe9180e31e8bda85cf03f46eb425184a20b9c32f86030b920b8c9898d5300320d4c1a88da50dae433432e859c8c07180c17382730c06)) (q (ReplayFast.packedGroup 6 0x38c40508fc901ca040407d8fbb1d7e505c00486cd0d9e1d243d18d631f9a16ec7e0835d222d001e7dd8f691f820dcc4ba4001807e390407d8ebf02023eec0018f690b1238c40508fc901ca032c29c8049030a028c7a88fc7001210243f083230002001c65e8fb8809300fc72080031ed216240508fc923c21c443d185b100920e0c8cd8fc48b6302847e48f69000616248f0870b0d8e00fc72080fb1d7e039404f4589836606c47e080719b763cb2024c0fb1d7e000c3168633018e368c02480471f0e3c0c08d8070807f01e401f816481470624051403f8006032c0908152801b12bc0064009800618c431686331b46099c004400da7923f1a004cecf1f71000e004803f1d7e3da40508fc901fa3eec06585891f8a000c7e682a3002646c4796400381423f242c48fc5081600fc75f80091c823da407e8fbb001a38c406785b125ba000c38d8fc10d2a163439080b48e3701a489f88a48b6302847e485891f8a102c0048e411a9e3da22c4c5891f86033c87545898012390401f8ebf1ed202847e4853901fa3eec0068e3100ce2f6436187a31b6e2f6c7e68fc70716160c8fe403f9ed20024720803f001a38c40508fc90a724b7435d86c30d8e1e8c71880a11f9203940659001013e10cc78184091c19028e6728f028013003471880a11f92039406580fb1d7e3da429c80091f86028c0c08189030a3c0c7a88ce5068e15267e384af081216249e440a381f63afc0508fc900123f0c7b485391c620394a0b843b0d9d002600485491f8900260508fc908163da407d8ebf001a38c48cd879d0f36442c3c886c720023c0c05180090766101624783f582aa3cb2051c0fb1d7e3da48008f0301ca032c04f80a303020e460c284af05070d1c7a840a381ca032c800809f1a7e38ba033c0fb1c823f1471880e5008a01f435c86c322361e8c0508fc91ed203f47dd840b00de38c40728da32b5e10e47e3852d041a3d4404581af227e00a47498fc11f9a0e447dc400d81423f247e585311f9600347e280671d7e3da4044806f01423f24718871b050602847e4840d1c8a39040808fbb05420a747e08fb91aea1e6c3c886c701463f1c1bf84051c65028e07280cd0b62241c7c3927904c60c8472380a286cf38c41b342839f9a0a0c7dd81011c823da471880a11f9242ac3ce8367a23633fa141c08900de02847e48e3105461c6c7b44067801a3f140378fcb1c6202847e480fd1f763da41418fc7011e019c7e682a30e35019e7e3837f1ed203f47dd80fb1c8201bc0508fc91f9638c42e5806706ce3f0a033c40d008a2f6ca0d879d0f36019c120877d0f220a741ce85a52cc90d9e7e3808f1ed203f47dd806f01423f2471883671b2a3ee21b3c05f01fa03ec0508fc907ea0d9c13f93cc86cf390472883671f0d0fd636187a307e90a0e0508fc9081a38c4072828308710fd671880a11f9210341fa42839ed203ec72080a11f9238c4072879d2216004407e8fbb01f639040508fc9019e368c15082a3053a3f047e68fb90b620ffc9ff837726ce0a0c3fc86910ada0e3a006cfcb001a2b447e3838b1cd23afc07e88e69cd33f2c0068ad11f8e0e2c7228e410202239e7dd82a3053a3f344738fb89c8b02847e4840d1c6203949138e449c8f06147a84e459c6233fa568c0a11f9210347188d750f3a1e6c88d87911c8a3eec07e810115a23afa722c0a11f920a84151829d1f823f347dc8e4501863f0a722d3c9096a38ce1908f509aeb38c40508fc907eb0394219400d81423f247e5840d001a3afc07d80fd1f760fd47208f6901423f2471880e5002301a43ce879922360044001807c87eb38c40508d751f9100367b4808901423f247e5840d1c6203347198777002201a4000800d1c8204047dd8e451f8e1f841fa826304d6099c2cf8f8724f23ee2722c0691c82020c8294e339c6202847e480e5230538c60508fc9019e0f141e983cd1f8647547e24e2f9e0638366728fc68af7062486f9256872316c418e83910af64dca050c0a11c1717e47e64e09878a2fda6adc3d707a23f0c0618fc499cb06040c28f5102324e4257dd4131ea12b4667f8e4081432b447e181051f760a8c0818e4100d203fc75f803f01123da407283d725ba1ae40508fcb083606d43e440a1820603fc75f8f6915a23f0c720803f07ae4b740508f51030a40da050c6bb0d8e1ae40828fbb0206390403480ff1d7e00fc0448f6901ca2bec89f8fc10142099c1908fb895f7106420a8fc526ca3f1a568c1051f760a8c0818e4100d203fc75f803f01123da407295cf1f8a10641e892dd0d721f240d88f2d0206032c8d848a58f324f4a273c4e715f622941009010914b40447df84e715a2382c57d82cd19ca51b43398b5b114a1d4419d873b066605e46ad832895a32b4426f946d066e38248e8954e9c131714273826304e651b2273ce0909ce137ca3692b72a9e2b4600c8ad09c133394704954f09ce51b426f801b0c2705e43094e0baa922f8a704c4e728da137c95b4dd798a200748204daf867242a26d4c451025e28625fec6310fc60c745fe47a984a60a5223ac7a908e9365614e871a9aa7199ca024d1d81de472a5f4cbe90a29344632a864d179d2bc64b9812f173d276e24589da94ff010491449db8792329c3c487b10959261e21089868b7741342dd49af895e1482493c9db15e2249c4d78a7e95e3) (q (ReplayFast.packedGroup 6 0x1c41e28f69000a0f7c0aa8fc51e5a123c20581b1235e01fe87390f70766005c0a54005800a0592008c0f719fe1aec36392e6800b045c00287ef1f9500167e48071002206040028f2d02aa39047b483c514365652002c01103023f2403883c5037e12340798e4100fe43dc0a58f69000a12ca079c01103023f240068fc300e20f141ef8fc506ce3da2008c0111ed101fe1e280f3081a14c48c140119f9200347e1807100223cb41e2816507be3f1424a924c80233f242988071078a055472090ab036a03dc3ce879f0022446c3878cff0102578c5628ebf05963e1c8888fba801b3f2403883c502223f2c298840d1ed2003479681551c8200feb0586c30f464362006c1b501ee1034298848d007e01fc28684af001a3d443728f8a801b0464006817f086607143ce914f1f821ba41a1814c801b06040ca800d1d7d00fe07b803e82233da40888fc90a7203dc03883c506e60f6c7a88119038e504c2a4817e87b70dcc1ed8fc90a721e5c75f800124250f6e7e480710a7203dc1e2843b0e210dce0d88fc90302478438586f30d8e505c75f819525c23d421b3c0f70a6a125438485d88507484c75f40a385da3064991407180e230940518fc30002411c14183671f923ab429084af1c82582c35c877727923f1c21394f90a510a0e7e5865f01463f0c0008f690a66276c2ca8fc5077e0f0401280df010a511a051c00100c60a0c7e283731f96122c051437380e230941418fc506ce3f241e68c15080a39b21b3d047248e072c59040a3982a0f44051428380e2018c8a040fdaa8e0592038c07101fa05920eec48d23e63f2a07ec0fd00023ab20b6c00107a60f647e18e4100c60212038c0711f9205b41ec81db82aa39020b6c0711f9203f40b68fc503ba3f2c298813d20a6076a0eed1f5257e41a20edcfc71f962fb462094772b5105b60388fc9079a03f460a848b091e3f2c088cf2d0396481a07ec0711f92076c7e192bf01fa3f141f78405022103f61f28e412c161b0c3d180fd17b640f47e3411183b63f0c1e280711f9211a40888fc507ca39040b6960a8223076c7e183c500e23f242348d3d02221e220edc3c500e23f24000847b07d60f747208fc503b63afc30e921283b733fc36187a30383466c7b4416d8d7e04463d884ab01fb14e47b44071800203f47e1807123b253dc7e58fc50792122c60a407181fa3f0c0388fc706f611a400083c5027a484c75f804b07361de43c090e70d8633fc72083e302aa3f1474b8f2c80e3000420e844b078a03f423492bf07fa33cc81e837708fe3f14088848f00e23cb2088d1d71d7e3f141e28fc307da17e47208fcd19fe106435c90e7270903f61f3800107b63f1423e80631b4653fc58d94f71d0e3f2c7e3848b051a4bf475f80a10147021472040a187a2462467f40719ed215f48338fca80cf123c60a40498bfa3eea004d5cf1f89001e131826b04263e1a001c0ed086a027a000c0071d7e03ec72080fd1f7600047e58f6901423f24718800900063ee2004c069011a3652001c0071d7e03ec720806901fa3eec0008fcb1ed206d40508fc90a6a103400186310c5a18cc0728da31d9e0c747a88fc101160d7486e400780023f2c7b481b501423f2429a840d1c620394219879f0e1e07640048f031ed2001c0658181030a0a0a004c0a11f9200047e58f690a6a103471880e5008e06247a3809e800f00240038f5100923afc0c28f6880930004001800727963d4400481811ed2060c781811b1a85001e0508fc900023f2c2068003063e3f0419181c11f72001c75f80fb01fa39047dd8f691ae614d41ae870f1589001e001831f1f820c8c7dc80011f9607040508fc9081a03940038fbb02023904034836726b9001e001831f1f8200047e581c101423f240728f690a6a001c9d5400980123da201fc7bf0f3e10e2006cf47282d00260008fcb036a02847e4853501ca0764003c0011f9602847e48e31143500060018e3101423f240728f690b1200047e180071c822f6402286b90d761afc37886c70e1e00347a88009282e55fc0ec8ebf0a5a03f48358fbb095e0d740b68fc1022201c2004c0011f8638c405080071c822f6436187a30d7e1c3c0018f690b123f24072803f1d7e03f47dd800920d614b46db81dd1f9a0d742c68fc0801300fc75f8f69001a3d440c18f030006046c0008009257e350a006c0011f8638c405080071c822f6435c87770012000c7e480cb024a05fca09800c807f00047e18e310142001c7208bd90d721ddc0048f6900063f24065818501463d447e3812502fe12bc9e44007801200047b48003019603ec75f8007030a06247a88f03024a05fc02a92bf0285001e0008fc301423f2407d8ebf02023eec0018f690b1238c4a0b86c50d9e1bc43d18d631f9a001c6dd831f0b1a3cb48748f50800f04040048e310106001a004c0011f86000c7b485891c6202847e480e50302002408080fb1f763afca0b86cb0d9e1c3c3d18d631f9a16ec7e0835d0a72076a004c0091ea206040008fc300063da42c48e3101423f240728e4117b2011491586b90d7e55fc75f86f10e1e03f40ec8fbb0a5a0d748358fc1095e36ec0b681111e5900260c080011f86000c7b485890c6218b43198e3101423f240728da3001239040348bd92456446c75f80fd00ce3eec76793651f723f1c2048e92801306040008fc31ed2) (ReplayFast.packedGroup 6 0x14c40588f69036a03dc0ec87110f46004485540af813202bc75f40b1813202c475f409d81323afc04e80b1830202be8b5814e813b02bc2698da30002026475f809d1f9602c40b9916b12b63da472085031f8502c605784cb000a4acc00080991d7e3c0c74380b70162256c8df8fc3029211c44cf80e7866258da05bc0af1b46000404c8ebf013a3f2c20e809702ee3da40da80b707fe053c2cf829b00a6502401d826304aa077c8018fb9049a484408b40b78a6600147818377070a0e2c7e18fc508e20f2424580b6815f368c00080991d7e02747e5841d000a3c0c9b8903d07fa3f0c7e283771ed211c41e4857c813b025c26881c7087a1004ac680250ab6066405785c7250a40ec2f691208133001478180010132011c7b480e9031202740018fcb01ce3d4426881c7206a3a1c7e1847102ca3cb4869852d04190596268841d2b264454199825d24b61a3c9e140e79ed200147818189000604340d7811d0dc247240738fc30e1640d437990d6813b053c0028f0301d206d40c4853300060764084870d1f86442c653809c829f00140b3414d9f0e09ac7dd86050005001e001800700e103b6225809f89e60e82003c0051e06011c0034017870a3cf481e4011879a07947e240039f9203b40028f03008e000c7e183d308e2505c2f986c9002e053a001cfc901da00147818047000205341c180111f8e102404f80030d9e0f141ec87a31c8210dc02c88110a6254b47e54011829a07947e48f69002239041ef9052829b3f240028f03008e3f141e6840b0005052e92b96110dcd039e0028f030306043407391c91c8204247e1411d800a3c0c37a91b8823340f47e24117856e0b0c7dd807d1f8104261c2805907d24892073c0051e0606bc8f08fc901de56542038fcb1f86566481a8fc5095e0f446c640a1895e40d204ecd4b1f8901f607a918e80cf329ca7491c8807f001478181cb038e3cb47b48f5103061762006d60b22a62f6a002c005001a00fc796811700ce3f24ae381551c82039c04e406780fa3f1420f80a120c601f47e28067001a00141c680f3a58637da050c443000900fe03e8fc51b46028401b811b023a00fc7e4841f07c2417a01fc0f31c82028403e8fc500ce3f0c6d1803f081e163c7e640f3814201f47e280f307ca01f47e280050a8a10ac90140f3814200dc03e90331f8902860a2807d1f8a019c00680051b4632e47208055028613cc23f862b0c6648f4ae3409d9a863afa03fc04525b901f60338fc3001a001429683c900fe11a4279847f023a01f4796848f2ba21eb487390f7092a566c3ca8fcb15f63f1a03ec00500fe019c95f8fc307920034296800128ee3da47a881551c820114077807d0d7e1c3c3cb828280ff019c7e183c9001a00049098ebf00fe3f1c04e8f2d02aa390481b8cff01421ae424587771f9634fc7b481cb0721027603f8fc70822000400692131d7e019c7e1804b06f20f24002852d091e482c3c287890ef61ec41ce8229095901fe000800d24263afc1d680050a5a0274796848f00fe2b047b480c12bf63d42060cdf50f2d02760338fc3079200340aa8e4119fe1ae48738ca71f96564c079407f801a019c7e183c9000a14b4247920b0f1241843d88795095a3d440a4811927b9019e006809d1f8a01fc7e4895b1d7e03047e380671c8202842458e6d1f95019e084809d1f8a01fc7e483e902aa019c7964109813a3f1403f8fc907a201c2060c07f1f9202747e290391c820f4403f8fc920723904006895b1d7e02747e2806319fe1ae435f90f70e1e1ec406084690286045c08c8f2d1ea2123c3ca40c1801a001429695d109563cb4245811701823f2a03fc09d1f8a0034000840b079a04243ce87992236484c75f8cff1c8205547968f69091e06c403f4109813a07047e2409d8706027472083df02aa3cb40ee81091f9205b460a4109813a39041c19032813b0274ae78fc8813b027475f810901cf0f6467f86c30f461afc38780e7001a00142968433081a10247e58fc70183504c0608f5082130034000828307060f7408b8f2d02323d440db8109000a14b40ee814b0dd21c3406040fd8c0a3eea04ec001001a484a01fc0050a5a00fa006cda3000a003475f800100b64432038d0391c810036002872b01fa3d447b480711c8200347e180050126039c0c0852d0002573c7e283d119fe1aec35f86c70e1e0764aca81b31f963f04210878f187a3ee404e8fba81fb3da40388e41001a3f0c03180050a5a1e5c386911b19fe1cac1e886eb1f8901c67b480fd1f9200140068fc300e20604296854502223f141e6840b07ea06c42ec848f00fe1c22088c3df23e903f60068fc300020fa40aa80fc801b0034038c0e91ed100360068f2d00e2076c079cf51000a14b41eb8cff0d7e1c3c060c7971ed101c60068f2d030201c47e283c90096001c0ed40719ed2024c0258181000a14b4000809f0d8a1b2c3bb870f03b203040da81b31f963f0421593650f1e30fc7e3933d2cb50036002804b030214b404f86cb0e1e17647b4400799fe039c8f6400581e606040028071078a003475f83ed0c0a39047dd800710290036079800d000903ce0009213000a01c407983ed1c8103ce75f8089000a01c41e2807900d233fc073911b07c23f1430285f91f763f341518419221e06b4a23400d80b64b6c8eb8da3033900160068fc31f92)))) (q (q (ReplayFast.packedGroup 6 0x1a54a9840019ed200240018ebf000200140348988800b001c0048fc90a6a03dc0088fc7082606d404791ab0012000c75f80051f8600040038fc90a6a03dc0088fc7082606d4005800d14123f3415182a91f763ee49dc818110c500360048fc91f8a0f340088fc706fe442c0048fc900924392005c009000e3f2429a80f700223f1c3ce904a800b000400480031d7e001c7e4853500223f1c00689888003001c0048fc90a6a03dc0088fc70826001478183c500023f0c027837b08661e743be958e8003002c7e283c50012000c75f80071f9214d40da80051e0600041ef8e41002e00fa005c3c500223f1c1bf800700123f2429a80f7082610cc3ce804922164392004c0051e0600447e3800700163f0c0298f5125a20022029c10d030612d48e48eb518690126245800680170014005903902b9002e02483c51b4640e40298f51001612bca3b833318b60a32005c049207239040298f5101de01a400580111f8e001c20981b5011e573c7e280710762019c68e91250a021f042fc85db1f9901c681c80531ea2019c0088fc706fe40e472080ef00d2001c20981b5011e328c36986db22161e443e183b907ee14442e68e0a80cf070c04980010536038c2118fcd054603f2029ce4101de00147818069001600447e38007082606d404784b51c0e30d437b86f1018a1c240eb82cb01f901260058007036a0014781853300e200fe02092dd223a5062005c0051e0606040c4895b1d7d001e0088fc71f96001c20884091f8a3f2400595991f85002e0088fc7000e10447e284151f9a38240028f030016390402092dd0d761dec238837b0735002e0088fc7000e10447e284091f9210547e683e317ed00260028160800f3f2c003800901623f22004c0091f9a001c6ad8e41001640e47e1400b80123f3400383c507922fdc7e2400780123f340038fc103663f2c0088fc7011e001478180010016390402080ef25ba02bc35f82a1054e1c3c7dd801d009200fc0e38ebf0a723d4413d8fc90306101ca898fc2801700247e680071f823f2c002800100ce002c02982a7003a072c0b0400b9f960014781806b001601bc7968fc502223f0c238807e80cf03dc07a806680a73f2c0048fcd085e001c7e081b300223f1c04780051e06000489287c90e921c240248ebf0122014c04e8181030602ac7a88263038e038c15b91ad1f7502760d980111f8e023c3e4870900fa4784033cfbb0bfa3f22024c1b3000a3c0c0c4800300fa0122004c0071f8206cc0088fc7011e001478182af00123f0c0338ebf008e03a4001809d00e202be03480b6813b00247e18fcb078a027472083d1015d02760338ebf00060014781818901d200247e180071f820abc0d98fcb00223f1c04795991f8a01bc36986c72202053492f406780123f0c7e580011b46019c1e280b11f921084a89809d12b5019e0038fc1055e06cc0088fc7011e001478180671c8201a402080ef016f431c96e406780123f0c0038fc1055e3f2c0008da302223f1403780671f921084a89895b07d2027619c85c92076112a033c1b300223f1c047800101ee14e48e5801783024992004c0071f820abc0d980111f8e023c0028f0308e20024720801700d6002c7968dff1d7e019c03fc0111f8e0dec0028f03009e0e6c3bc877f0eee1b8c1f98133095e06040c194771ea1005e0088fc7011e001c7e081b3055e002472080051e06005c0338ebf01d258443694067878a4d7a00bc0111f8e023c0038fc103660abc0048e41002e03dc0748fc9239e3afa00bc0111f8e023c0d982af06f600147818471009e443c3be839a801301a41eb80ef218e01fa003c00502ce001478180071f8611c47e5800100123f348268c3f1d7e024c6ff810d1ea100260028f03000e3f0c0278fcb039a0004033842118a23ee41548009187a024c0488f51034229b475f88290e2d00260088fc71f7216840028f030002368c7dd83ed22023e1c0f191131d7e005c225400780ce01c4033800707a20022003c0051e0601047e5806725ba027475f8189000d027635c8729039a00042108c511f7200440489513187e261c131933d0536093a033c0051e063f2429c806714fe3902033c0031d7e3f2429c80f71f96001478180b1013a3f140338fc3022e5642033c3eb0006019a04ec001012230fc7e681cd00223f1c215809d01c6314414d82b51f723eec6db87a10c1e1f047e185d707060f7c90240b1878a0f4c1e68fc3015f47d47e2409d8022000482681cd18a24cf204cd05d227e1d02033d35f1d7d000e0028f030312000a00bd16b07565022008c00501323afc0a780530022019c7e183df002d019e05b80ae8023026475f814f00a6000405680b11f963f14245814f000a3c0c04e8f51021a06040338fc302123f2400883eb182902c60028f0301623f0c213809d1ea2026475f8119004a014c1fe8e41095e0f5c6c68f68823302c47e180991d7e000405680b783023da40028f03013a3d4408691c90dc20472058c0991d7e00046d1924b2a0e56e46d79264813b026475f800101623f2c04e818124a6504a04ec09d1f9202c47e5842709a24dc47e180051e0602dc796810b23921b74873959f023102de0588fcb01323afcac980b72a65045e3be879d233502de04c8ebf00a602c47e584d1023e109c0e380970002502488a8c2d0bda45c2058c09d1f92) (ReplayFast.packedGroup 6 0x4fe45c140718232435482380710b360db48608c1b00d20cdcae281671aaa11f41dc821307b619fc2ff86010b8a08546788e5114f6042452383df900629821edc36d0b3657140b383371aaa11f43384375974e2f145dc8803178101c644e807085ab27f41a38a0080e30cbc1ba82d50b36411c1b690d52182084c0868281065e01c430284df19e22e0c1858a8487730cd4b1b42d585da04642a5839705020bec16a87510fa2158c44e9198875b27440dd8a4a86db0cbc1b6439f98a60f5c1e88fd086fb0df480383d11cdd0df61e483d71ced0dbe1df83c100723a1208cc6650c5601a41be834906de0a0486a90470232098c109839f1792346408482ed0b86362c84e439f8616324a1a4c4df08fe139a08cc06921aa046452d834714910466034836f21aa411c08c88b317522f245df8bbb152608140dd8bc7275a1f2c8118ab70d190466034836f050243541d68205292e1d443e893ad023224845748d0b037707b41a4411986de0eb41028281292e1d443e893ad06fa1994316862b21aa411c1dc849702322bdc6908cc7066a187424192bf1d2904661b783ad040a0a048fc881f0772125c1be806921aa19943468d7f067606ec1098ac9073e04621dcd0d518e90eb603490d519ba340c24e859b18350e7e95f904e86fb01a41b7828121aa0e5c1be859b073e0eb456b849d15550eb61b7837d21aa0a040348397073e166c06b8c1b093a33721cfcbbb1a062ba4176820925750df61be859b07410df619a836d066a58dc23e816686df4354599406986de39b40ed904700d10dbe2a085450c0a4c221b6d24f06e90a06197828106dd0d1e24e859b142d0a0619781290502059a10ac78327d20db2034c4ed042a4c2483b8068866f0cdca958aff05030dd4080806882fb18e452b413f987e0dc208bc17d06fa006c5bd871509e61904197934f027e037408b81c7069a1a8c6cb413f86fa05f400d95c716f61c54210839f09e62bb4ae5813f050219049a79173068e4e74351881c85031904279934f262e4afc0a48213043a0e94140844511a10e7e0be837d00361c54ae3832f253e311c068931722e505f61d6849b18d20ee41be83ad09360e7c0be85bf16490ee61be83ad09360e7c0be8cc1266a2c921d6cc7707720eb40be8c570da22e9a1dcc5bf18e50eb61be866b0cd233a421883ac873f332c218945486fb315c1be849f1a0a19a4324839f02fa54521bec39f18ae05f45d3837d19bd0e7e62b839f18e50ece1008ad4873f127c0ccd4f1191905f60be819907660e7c98d8536873f05f40cc83b30cbe0ee41cf864502fa0ecc26f90b7067a457cb19858087734c6c59d439f876605f41cf8431113e31ec24d8ea12c6629021cfc39f076705f45bd8198873f2a0c1cf927f075b334c24d8cb4873f0e7c23684e32872457a1cfc19902fa317c250931b182506661d6839f0766192433087ff0f9a066464143b3873e0ecc1d689512c6624c21d9c4e518dd0eb660f839f82fa10c41cf8649075a4acc95f8129072e0ecc1dc915f166205240fd9460877305240fd8b35192a19cc2a143b3845232621d6cc5902fa10c43398149215e31b40fd854d28510e7e1148c7282fb0eb41cf84a9093e20040be8c14873f0eb43f583ad09ce4acc95f8129072e05f43e28b2f287a0eca0bec4e7257e0e5c22e92b3262e19041cf8aeb029205f4a6187af0c86457a1d6c4e72ab20eb21d9d51b18350eb627383ad09ce403c8099131072e457c64443ad89c2127caac8c6e856b36940718699056a181a1cecdfd1956090411f8ef68737001c70e823b1c350e462c191f30b450e36065954687171c8c80c437f847638d21bdc5c9019a55b416e85eb0c0e14f42cd94f686f30bb4a1d833f275208ec40543778cea1b7c3aa961486e717241094367867219f46454343a4aa384218cc2ed21f64c8a15bc54b14610abe27387a48553152c8bb8205264d06660cc93ac854f08741df429b840a0bfc16a84750ea50a363e682051bd10a0e8de827284ab072c0af9043090e120c3408e9e849f1894746407d836601f2033c33900cd0936b1e874283df10c44c041478b82139a021c043028d079628d869280eb0fac03a41e389da47020eec4eb0f5504ae32b812a83b7151c2a08e6d07da412459080210fdd076618881ee83af17e45918696838b0bcc4fb41af838a0eac19881af22ce4a0a0e2c25b0c4e556c0d741c39a1a2ef20e0c223036f06ec3c18000835f0cc430c41ada7d64b244b0419d86620b743d4419983f605220cac205059a17c449a41838eae1f2a0b9c74d22ed05b632b8da882cb17344b095ab291d053e34d8dbb0c6905368b891730c0d047e59a85cd16cd04765788b068233554c7d14117869a4e6a088c18707a60b02086c89713be271c1048a0282133b945328af304022d8a07ec95d137e26e44b98c4f127903de4938d88818b189c18c8682816f250453d81d3179902c66088d1503a6270a057c17909e2302493a86270e8e561c8c88c488157366c3b28946813b172c2d2407f84460002038c60123a101a62cd808500420154b35816080cf02a414a40539cc208fc7ef404faaf63982024c4f10c2500fe96587d30eaa0be430b8564802f0f74860401187ae0f647ca85251f3100364f4820314ed002e27a8148801315942d640079c323d3411f8f4e800b191c6884003885e)) (q (ReplayFast.packedGroup 6 0x18fc93b86110116023c1fa87010dfa422484983f7067201cc41e888f120204bc99188a887eb0ce4039808b01120fd441e888f1aa224021fac0730116023c1fa8831107220cc417926b0f6e42248bb884087eb022c04783f507ef49ac25f845511fd0fd63db908907ea222442d88a322ee240a1fac08b0112107a055c33900e6022c04780890156246442283f5120a49ac3de870708110fd61fb80ab124a01cc422833912321394045808f0112244422a84bf0f7a1c1c0c9819b8252021a055c3f711d20fd40cd80ab083a1ef4383833101160224208841f9aa2221a20ec08b011e130446f441191ee18fc81784f311b5066e0558339011e02340cd87e70f7610441fa84e5284e23b2208c08b011e2454260890c833723dc047808d033623c2055c07308221ee43f280ab10864ac442040ab88221eec0554411867201cc208883c815701cc41985c7080a20d419c8825291e096c2e580aa8823022c04784c110750fde1ff84050672022c047808907ee246446281d30fea115448843f78116023c1bd92730dfa424c94d83f591c60ce619c83f511320fd42188b2f066210441fb888887eb1014045808907fe10741fa8331082222e46a8812f1ba10fd61ff841f24ee23dc1fa863f0116023c93981d30e0a1dcc1b0833b28424a5c26384c51e91107e1fa843111d10fd620e83ff06721014462841f07ea249220fd2730e024224991958102524acc482441d8672107419883f5124a1044482849712210fd619888f724ee0fd220ec431115e23dc31f9277083a13bc94b441d9146125c4534411a4ee579a205c497107510266a8889887ef125c445433986f60fdc19c88f707fe49cc37e90230b8e18fc12d8c09045a23bc32684090c624a9494184cb06763bbc2db4409a50a172ca4788a087ff01cc41b43f78672171c47b833111d20fd627691d0833716ac0cd433986f623c447b863f0672144c474433980e60ffc33383f5106e023c04692730e061c1c3f2833887eb16fc476437b880a22da043c4f32b8e41cc9ed895b206a15042678ea880e723dc202840906f6238c44388a1010e49dc03988db0116023c93587b7211221dc5ad885886f70ccc1fb43398b52182c33a419b8b2a23ba043c19b0112023c1bd808d1d8a3aa4190817107ea021c5cc8520810f0dec047808903363b640468ec51d520c84a108ed111f6021c19c8eb686f70fd41bd825b08210dee1fa819b144605c4205837b082353d410c440b863e102c9d38764881718fc88a8b1f065a19648f5437b854a251c9ac89dc8673023c04486871db6108c76b853511d1021e0cd8089011e3aa40468ec506423b440b883f5010e149c76c8c4511f63b2c75b835d117a13fc45f419b8336102c32c8685014e0ce413180b30172021c045808f011a02bc2e4963706f62be49f98f531e9209ec7aa86d706ae1d847ab440b8672022c04785c92b1223ec47488b711c64a6c27f87bb104a5044450419b83364ada204c33324ee5282203d26b0f663542202c06911ed1006045808f24d6407447f43ff89d220da1fbc63f24ee4e621fac4f1256d0fce5fa8229066613dc32090a918ad0fa64cc8beb03a6323a12cc259042d0f8e1c194bc87bf13dc32093bc87bb1bbc14843dba28e0a621bac33f1ef1096601c85c70aba09641ba43b98076333caf743b3a816085a1d6d50316690dd62da8e7f0b710db650a893d03a629721a3ca15127a29ac52e86671dbd0cde7ed8fe706ba3dca188c23d1f590c2e72485391c4100ae015827285fb357c34142d5890e01648434281a122183467541eb83d607a48c0907484e3115430142158a6626820ddc1bb23e507061ee91f2837716648fe41b796d254220d6c1b10af506a63fd8298823308e4a0a878320f5003608c800d1695046610283b280d30c4403440718532015c3fd40698232166c03880691696152c4f48b01044630544469047169e199431490d50352084c53b800d15ca06b42e18abd0f961f4c59a87d50e7e1714a4585cb0b6a092411c8271058e0f24728836d1f1106a619a82e30b9206ec59a85cd180501a603889e50352199c2cd8071023201a419b8b2f036e07042a5849d11b224b453841c1893a306a0dbc501066a0b8c2e4894d03762cd44018fa9183506a62cd8071023243548238b2716122d8c1d88223157a06dc54040718b36046486a904700d206a460d821506ea0a040e080708503299452383df14b108560d48665266e06ec51680718426166c0d48c1b00d201c453d8201093a2b52038c59b0352306c034807102320a0410a82ed04464ebc1eb8f9c842b306c5d3849d177106a6332862b00e201a41a4859b02320a0486a904703524cdc0dd8215040a0b5417e830b27d61f4c3aa949717290bf617e8a85093a2a2a17ec3b915410b5616a93eb151e0ee455342d5840a1f4c3aa9497171508560dd82d505da085440b89d505fa170c5a84215946a167c1858347075906a682383db146a0f6c82390d50cca0a0408c859b00d218ac0388349042a06a4515863d06160f8c19a82e3068e292c2df85cd110a4fe21f1c9d1100627621edd04721aa199414081190b3601a431580710692085410283b928fa2e421dcc20505da088c00093af06de2cf210aca17042a2e0462e8223061606dc5564215840a18f42df93ad0fa61f443aa9497042906a630081a8842b) (q (ReplayFast.packedGroup 6 0x2a0c5cd8b3f196619acb0f86d103f637ec0058daf0291134e0a494e512d91306314862d0981133e2a585511a35131632c8b3689834a0c3489284897b12f432c8c96897b12f432c8a330cb2197464e84bf0982113c63544c18cb231e225fc6030cda0aa225ec659172512ce32c84ad97ea3312255c66b10191286085840a892f441c4b4438b859a0e2c06c41859c3e06146f943d593220f544cd4495960e088c4f9436d86da32740e1822316e2074c4b944859692526223ad48f2822106c19f82ed0eea1d5435a835f06c2541483c80f5036a1042016c33300590646104819082e7152c32a81730eb21f5c84d93a12915022e189808a88e72d846f68de707a2285a236c0451da511a62548c62888b084c0a4443d9aaa057a04cc37921ea1244301407380e6026221dc07323b5010e0398042886f01cc8e5443580e65322014c073005110ce0398ade883f01cc4f6441d80e61a82164c07305911046039938a881701cc9aa440980e64da2203c0730d51101603990fc880301cc3c343ff80e645821fbc0730db50fd603986d286f701cc892435380e61aaa19cc07321910c36217869501690af60639546857314646eb408b8116327213ac765016908be27f8507174906462e18564802306441098595090a004434290bb032250dc86d954302a208bc5a686590c020ad40808cf0845f1a140a883c512c9004685d81910d0a05442ca8275161e29e41098485045e27ac3e982cd0e4e0044123427583221a14242827502a20ae42e192cb0fa61d54109859521760f144b2950916da27fc5d182cd07623e5a15cc6850322274c13a854b02a22a340b98655017a088c3eb83d10aed09d62ca8b5521760644342815117f62b8c104821314a60654166801180f20044670426f8b8654a2125c2b9269908061a9914a83230804342819103361964ab585c902a20f1431f8c0906621654279894d12ca2fa462282688337146c2a24191849606445148af9165a08140cd835706621f4ca1087551a26552a125c24b243622444558861189e245a125c68502a20f142e4859512ca2e6410086590c7e09bc06785e9208e302419882750ece263c15e824b26be49943c642bd82b611f43c6424b878a0af4ae28c0f00ea092a15ec4732042120a13ac3310b922fa427c935f02b632ec832829684df1a140a883c50b2a25941008c450b922e641e2863f18120cc4134878d17d2571423e824a84d34d7c0384251878a0944a7f851b04cd09461e282511646099e2fc85a284a3172432c863f2ad60eac22486050bf2425c2d18c510a7a0944147935f20b602b4353815e84a34f9465d93dd049759ac0af42018d0a17240a883c50c7e17e42d18b23066240ea0cdc24b259632020c9c2ff0ce61d443e894da82a3321c0a885150b3632120c8c2bd269905460a8818d803231fa0a8c151182e006c32f85c50b2e084c18990a10292063424283f31b12555a0c6cbb319ea01fc528415195f2006a073c80729cd02f61118173040a1b0205dc26704d63e4205cc0b904d209ac6da40b99b0a099c6c340b387b64092055c51d0a3e30ea047cd0314b2088c5dc408d993a312c0e184fd01172eb403f8a4c811310848d940878472239411a407381121ffc039948d010e02243ff80b31169021e043807301121ffca73859311dd0226443808b0e6e022404688ed10de21da045c087011601cc19885c711be127c38988e88117236c055808f01161ed493586ff010e022447188871aa2012441b40ab91da1cdc0558089011a21dc4378275109502ae03980ab116d02ce0398645016502ae00c80ab1162192c059c66100e502ae45b87ff015607ec3a68073003222c4a828892815709440394087822e01ce1bd80ab00e621cc03980ab11ee02cc05e80b9017621ec43a859505da211c4779177040a088c32a854b0ea21d2c3e887250fb61d5ca6d8f45048a15dc186866d07961b54249860280e70ffc044808d01ce05440e9886500e61c0c39d886910de212a039c84f07fe022c044807310b63544425407387fe01cc045808909e6150427d884b031a217c04384e5284906369598431025223d4438415181ce0ffc045808902a206440c684e509d604a442f92b310b50546380908901ce213c425950910d1039e07382010406224a073c2cd07fe01cc0458089011a09bc39c873d21121c1493981511aa2039c17f88af114604a4959808682a30ffc1668089011a09bc39e870524e61cec3b88735212601cc045808f165e21fc06c88990862223c1fa926b0326066c44440e785da022404682cd04020542055c073106e02ac47b83f701ce0ce42028401080e244c45e927303a61c0438290890ee622a4991836102520ceca108b9920d60952203c4050672039c200808f080e22fc45d901d0f6e422444d885122ee2302203c0ab09ca101419c80e711ee1004045808f080e242422a84bf0f6e4224457886522ee2472203c4e50116023c93981d30dfa1c1484987731b2212f2200c08b011e02244478881165e222c0e984550fe90fde073833900e61014045808f01120fdc447888110622cbc444845103a61fd21fbc3f701ce0ce420284071202318c45c84010f6649ca203c08b01123544203870111524224ac044078116023c044840687ef039c039883f081620e21fac88f09ca20c2073c8f707ea137c07343f591ee) (ReplayFast.packedGroup 6 0x57f461f40b98172010408a867709f619ec31f8e9906e20c4c24940b9818657f402080890a2e045433b8607018603e404b801d0c4a08ac0f183ee81130104022c0c30cf2011485b8520808b010408a86770c0e0074313867b0d2a0c9a00ec041003a134421381c70186045433b820d029a110c8be9114803b030c022801d0082071c31080890842111c22185f90f1e1a64923408981f20fbc061401d8c82467c05c850b072e011412480c30b2e010408a86410cee0f9c30385cb085e0074044807f2339007608a80c307ce45f402081c7008a19dc303801d0cf2151c51040898c7e299c4158a62808b010406186230b2e189c33d86770b7201140018324808b01040e38093018603e405c8597078a045431f86410cee181c1f3844701120b140f3807f06a2347cb2c8313008a03dc6de800104c6235a0f3c0c3022a19dc3038443248e010205cc64101860b6c22184470082108408a86210cf618fc33b83a900fe45fc11982390046079c148915101722afa1d4c2db0186110c02084210c4e19ec38f42db818619dc2cb917481f3045431f86410cee03e430380810752087428585131d6103e61f080c3808203e421580c30396418c01b815281f303e416d40c381320b6c1eb80410c8210ac06183a10bf212946b68dd91afa03c40d891fb20a6418c8ad856d1baa00e40af8da724c610542088d8e8187045433b86070186584a16dc2db01320104310863f0c8219dcb298d35079234dc2fc91fb22b6155c08b8dac85b7026408a86770c0e34e41e683d31a6e030c69a40f9813219041d083d707a2374a073c4991959010602086790c7e190407385411849039e31f8641088612b2040c42d23b9010633b86790c7e190429f8c250b2e3ac402091750a15010602086410cf214fc31f8115184a165c33b8607043a59846ee4041822a02040208dc101f234c2040c6790a7e045433b86070c7e19046f08cad091630946ed8597085a0f0c6c9821d1b31010633c853f008234ec206879f0e1e10e2020c08107b20104298840d0f3a1e7c88d870f2c16578c9cb80e705b6355c0ab8d6685b706d456240e78c82371c8cf8d88808335c41ec80990b2e373c08a8dc30cee055c6b2917500820b6c6d840818c7e0d6c04083131b9d020633c853f0a622cbc206879d0f3e446c387843907b202642cb83d90c82318c273863f0102578cb05939705fe0a6c3aa8d0701ce345a21cc6410a62318c5978d271a66055c6948d25036a04bc8f0440d8a6210343208439078a0f641e995fe8a2719e42a3449b893632b2285c50b0a2634ac11f8d828a270904697450b822a34c46c3823d1b4102e608a80b91a9235141328d46894b045469883d71b7d102e1ec8098822b181408a86790c7e1904b0d42df8792026208ac11505be165c11b41158816165c33c90b7022a084c163863f0c82364c25296251b0635dc00c853903851296837913285bf0b7c205c1150815124e313867b2a96373a07bc63f042603da205c9e30c7e0c4c32082131b12249c5e6810d00fe47ac084833f1b8907c631d84ff081504ae19f87590eda207c83c812b06be5044a4782ad01ea142c21b4099813216540f8421b8fd219d440f84748133307442b8099094a2f4204cca17162e305460d821b040a02645ba440b88a245521c0c2050c9a12fc11182ed067e0e0487a926d01321b642ea85d30226102a1c0c33f05da19342a5863925e2427c40f8821104e082c0ff874d0fee1d6c3ec87750ae64c8c08792ab06c20e0424981b10875130631c86750eaa1fa440f87590c9a152c815948f26460cfc95594112212354c08785d50ba6124420544a580d207c660d8c2118ae30842e281f10c8218521ffc2a101f20ffa24bc3ab0c4604549df804913b907c660d83f32aae08a203fc1170a2613a4260849708b6149403f8c6317ba267465f81d30c8e49f4947407f892e130429285150cbe13a42898313094a25b44da897d126e088c2e7807f128a1e0c11a81f125051296252812f17724f1c681452589d208a228ac4e9098208a483e45138982165c23485148a230bcc86144e988b613a42f0869724f6073490d8cb10666144427881790e8e038c289917d01fe069a289c4f11309144627484a708b632c426083f309d2116c2f086970cde41c4275d4cf09d5129e0248af888d3129c23444eb8c6e198427587fe8983130422d956b09ea10c427485e124f6171434b8d9b0a360c846eb8e1706662612275cdfb09d61fa43358c6089d7531454185f11561083e2aa8553041e0d4a262c2291f4d13060a482130862116c274927b2ad6486c2f086970a36079434780cd18a112f619990a888b713ac2e284b308b612f4310955704522cc225ec4c508b712f422d84b308621a14253849b02a219ac27184c10a2257d4559451189362b545d390a30da1130626084eb8cb213a459b851109d612cc31083ab0cb213a4218865d193a133c9498a9f08b63ffc3a5958101f9144632c84e90cba327426784b308624a4c54f892709d63ffc281c74b2a0913ae32c8b9309d3125c00d445b896610c432c865d08b6327454f8b43173e330c25f8a3e88b7125c00d84b30c4213a411484f51b5e116c55195f50a6d116e2598497003608a427a86211b5e37ec21886430d0a0f140a886610cd61ffca8a874d298a517c22d44e9892e006c25984310c42))))) (q (q (q (ReplayFast.packedGroup 6 0x19f48da4439841a52f204fc09f0a8d093e22f8559067103ce2d1851912ca0e442c591d5049e03ca1eec3ef2352054c21e401380260f720a7c013029d108600990828823004c589440d80262f52204c0130bdd0c06009830087c3004c2c343df80262dda1ecc01327310ace00982b287ab004c66443c380262f5a1ddc013184d0eae009876a8753004c1d5436b80263cc21b1c0130b090d4e00990a886a3004c2fb433d8026453219cc0132be50c3600995de860f004caf842fd80264ef2178c0132b4d0b6e00995568597004c91d42c580265072145c013252d0a16009836a8467004c85e41f5802607d210dc01305150836009910483db004c82a41e780261a0a0f1c0130c6907663f994850219073e7b38f3f096a3d8a0c6c023004a157a0c4ca8712c630e45c54149a90624a200dd39506a5006600c833d00362e34456803c822b106c21b40b581ea0ce200cc969016a006404c8115031205240fd84a92c3e2ee20c4c099022a0f7c23441158026045427a93bc822b02d400c814903f6587c5c640b580322cc2008c0b500222f8205ac115016a07640e7818d0132062463e41cf822a42e405a418d8b36045209fc25b0b8e41ec74e87650586366a008cb2d18fe04540088c87171204fc33388e1070228a209fc13f022903ae333863d01d506262518c6082a3187431984f706664b1c8938c32829b0bb419f874e822b004c05a814d190e321427484f7022a12f400d414d802604540a680b5190a006c5fc8bb3067e1714aab8ced123e33420a6c013190a045400d85c5016a555c1f94115831a3212061c01303da4ef205cc74b20463894a0840b5818602e405a818919f229445a9863d176616541768cf50446195408a8c8702a21e9c5708cd103de0ec4a908cf70aa215dc3eb87dd0fee1ad42444115818602d40c48cf91766165467a865514a2088c5a982ed0c7a26ac05c8115029a0cfc05184f30db2062c4664189965a02e408a80b50312295400889ff0b2a321c1b18a5321fe13020c4c115016a06240e78c9d05522eda0e7c189040a18e405a8bb722ee422405a8bb7022a073c2d386af190e164c94941cf816a455a0c4c639017204540088595190e199c0c48bb5135a2f4c10d41898022321c33381150552458c35e4115956a02d46428013018602e42de929709e619b408a8a290b2a05345c488e119020e04596414d96a626ac5d98cb319ea04bc11180a2827f16546404115990e004463f40f987320262073c0131811030e06180e716a600445818c8701722cbc4a98763168d03de251809881cf31fc0618011190e199c31e80b901ee1d443a587550e9a1f4481187570eda03e433a84b90a1e0bb4a08907907aa088c073859519dd03e607b874d0eda1d2c3ab9023018600446438667017216fc2e18b8905da0cfc3289411291e4aac83c836106be56d420d81bf055a03d402283390702175a07bcb890186004464380b922ee24cc5278a430e6503ae260821a81cf0044643948313fe1654a6d8bb4817302e45f040c3816a321205cc0b500d2321205acb2d029207ecb0f8b888113080caa240838af215dc3438730807b08a45f2803d00fe111400d8149185e17842e38431195e0a1413e89b71b3500f601e8229029207ecb0f8b62807b00f419f801b0c961984409881b0ffa201c3ab877506be0a8c20d833f0b3e4cfc0da80f50bae01163b487c107ee10240368306807b0cfc00d865f0ada00f402282c70b8a204c2e59184808b0cfc32586b2807b08a432586610ffe201c3a68775007a520c2698956807b192c33088070eea1ff43ab88050fb60cfc40985d31036246c4d8933f06be073c01486e914b2088ca4083070c360bc49798576803b03d40da833880270074009808301120074022815b0172026408a904902b24d7c01e80b51b0e3514b118d691ab235dc075852d01ce062486940b58cf6022400e815b022a19dc9af8679035602e414c863f0292249a044c099003a02246e680b51b920f2481c8dc6816b007404483bb1b99022604c83cd07a637240448dc68107045433b8dca808b004c08a86770c0d004e009801d02b2020c05a83e51ade0fb433c8541008a18fc6c0966319b5020e00e801302b6020c05ac01d022a19ec33b80b9163202d205cd619003902d600e935f003a004c0ad8099008a19e433d863f0c8206ac05a80b9018635dc6a281891cea32b2061c0450c7e249a05cc1151ab23574135800e816b026431f8641159a126456d4083803a020c0098159022a19ec31f8e832c5204fa022c6790c82011404c91cd08d1011602284fb0c8201fc2e5801d0cf24be41f685471bbd011600e80b507da01143208d810936318a05ac0450c82471a022c6790a81004e02280b5003a0fac6e383e51b920fb46e681151b7a19e433d863f0c8219dc6bd90150a72318c23882fd02aa35ac7588013091e0b2c5f940b58bf202d45fb8dc8816b373404c9653078e371a044c01d0c82580a022c5f90a2501061e98098803b189c00e867b064e01040618045088632dc2238421003a045433c86230c4219ec31f86410cee18940e680b517623144291824d00fe136ca698039062627dc07b4045803a010433c86250112136c0224089822a030c05c86770c0e010404b842f0112147c2f580e301f2041c6a083ee8173025c08a86770c0e030c02080b9061a) (ReplayFast.packedGroup 6 0x70c222800b02d6004474482be801711a419a82e30b922dfc12485a5073e002a1ffd313087e111c615914a876b28e40bb439f88d21534296839f002202fc256439f8a5a0ed41cf866908d218e41a1916d06f90d961ad807f293e11a42df87df068319a41dd87e9103e203c3e386750eea0afc16783e905ae0c3c1a18d7f0d1a14041b285d1068212741ff853a84370814162400b8016086a234c00b192d05ae005816a829f002c0a7445d8016133a1b6c00b06d9111600584948117002c045411d80160472046c00b01190a060058280868f002c1a343e980160fa20e1c00b0385047e005811e81fb002c07e40b1801602c2210c00b193910660058926882b002c8ab44118016233a201c00b153d0fce0058d0085b3002c16c43ef80163a8a1f3c00b1d210a1e005828687cb002c43e43dd80162b621ecc00b1a450f4e00592928793002c4aa43c580162f0a1ddc00b29c10ed600594de873f002ca774391801623e21bfc00b18d50df60058b9286f7002c55f436380162cda1a1c00b18f10c3e0058bea85af002c64742cf801623ca165c00b13310b160058a6a8587002c60842bf8016329215cc00b19d50ad60058d1484cb002c5e7425d8016333212cc00b16cd08a600589c282ef002c51941178016285208ac00b1e4901fe0058ca080cf05dc008403d88ba004200cc0f505460452005c03d022e0ccc00583b500fd002e033803d0666006408b82290016197c2e282c512d20c4c12c823900024e0c04787fd100e408c24f826504462e9a12cc2b500ce09644b4865f022e00f4189821300160ccc2e282c5003241c4114825d0c6618b431882f10b6a39441f5842126fa13c4275425d86660c9474e832b0eca0b0c0bc8d9a84b3019c4b48117007a009c03390db23d6096412e9543297e084cb26865f001608a41898b5d1f35096603390db23d6045c01e83330b8a0c94318953e80cf00f4199811704b6019c16e82e31d3a18c42fd928480cf096c2e393bf00ce012412c42b58032197c2ce403d822e111401e80c3a626030a01ec00b007a11145d384c517360cc424f8caf177102ce9af91bb016506260c48b6a84d72c2c67140198016165c00c4229945a002e0058c5707e6125c114426789aa0042005c2290426099c00583f284cf045c199835284cb2efc5af8c0508ea346210dd61d12b907be49f895e83d30a5419081a083cb126404c419b88aa35fc344881f02d21ed41878076830b19ac22a8ea70ca642320b5c181029f3a3c2e483d882470ccc2e282db0fc503ce2e282da812311ec5f74081843638d203dca8113ea2c2458a8aa516c900be32c802f00f600dc1c38389010240e404884f509e614f46aa814f02bd024603d80330cb22d5a040c07b006e00bc0cd81530e56571c6aa815f07d6027a03dc02f0b36027c2fc859b005e0e8401794bd005e13cc2d1851b0e5e1bea017c59b01e600bc2fc9096805f00bc32c8595159500be017826701e500be04c80f30c0a020401780910cb214f40b58099005e03cc30280810122048c03d82bf06fe2732091c02f0686020432c818501fe122c2a0812303ca07a40f7826504370f447d541ef87a23f620f4c3d703cb07940dd82650792393a0f2ce3504ca39320c2c343030a079471a826b1be107960dd826b079237ca0ddc3c91c6d06161eb83d101773eac1358ed281230d0c0188095012243bc1bf88491bd60f441eb80bb1da503ce017819b0a8a1cac14781bb17ee00dc0798ea4805f411c034807b0cb201e401783e501324d7c0ad8bf71596425c2c8839106c6009418f90490e5604440f2402f8cb200bc8248103003e17e484b85a31962261a017c5470d0213d42a28185086207bc017851900f6502484a90470336196415a815b020207a470b8695077507be03d89410102046c23441e9880611a20c2c59b030907964a18993125e25dc0ca894e830b151c823819b2aca13d403d9409010202640ad84031282046e08d8fad07923ec208dc3cd07a63eaa040c21300f7046c040807b0122122c10d407b83de0ae42d19097039a046c9f28153043a06ec21880810c0a43140f2868520a20b2c2cd8099068601ec030815e80f74bd404c839f06fa0ab49f282630a5a085c0ef81e9075205fc0c2823f05ae1d1488d871900f6378c9bf846c830b4bd41568e131c0a0b3c1e2837b086e1f048b48184878b105420c8e70859f388c71482cf1c4d0b2e1f39178857317e4040c2b9023608740dd80810b450ae60f2811b051e11a41e28c0e851f1e341f7809883cb046c218865900ae44042a384f3081a085a090c1211fa60f247ea4121879a0f4c7e8411b82360b9408d86590c0a066c2ca859b2ad63114b1c8acb0132007c042878c8237196408d828f087a04842a081238862146c15c4121823610f458e8449020e046e244867d0d020a442b5848b0336046c24985190a89046e2b584890916066c33e8681052213d42188659019a079484b811b28ee054c01a8121024658042d781e2823715ac24484f509e645ac2ca848b014a046c0af41e583ca151208dc545208e066c8b586591a8637dc08d91fd07ba026416584108927038c628951e891713d48b5865901fe0c1429e869b0b46448c0af4489875215ac21886590a82146c28c8489066217d2244c0e301fe151a1bfc39f238a2d644fd83c906fd11a62cd8098887b)) (q (ReplayFast.packedGroup 6 0x474a05fc5cb00ba166c210807f293e117408a9158816305fc8108125016102ee198894c816342040f140ab83da0eca04ad18d0c0d01763af834f00ba1654004875e80bb012404a81472436017204ec0bb1fc102562cb967d0b2a084c04e84191f26179c7d2949f08d20f9c3af833b269a15b40248685015601e49af8ebb016245f43038fa100fe19f433f840f02ee422c9d687690fa61c9c122890b1b163d7c0d88f23012a4d7c0aa81aa81632c6c8c940ab8b2a1064109809d0ebe179c04c865d02ee39442bf858b0672234c1c38091067a057204ec59704964d3404e80b10156147462285950b260f9ca4f875f0676012403f866907560252058c601269a02640248595293e02c4af4811505ae128c008866b0ebe0cec32e824b00920dfc3ef8819012902c604e8595293e01241e2875f002219ac163833b0496311461d83e702e902762ca839080bb165403f846907ca51f2024c431002200bc1a1845500ba0dec1b18469009201fc2a6866b155e0df202ec02f08d2012403f854d0862004433583a906c60b2c1a18c2906fe05b41be4049936617842e28431002200bc23480490e260d8c1a1837b08aa0df4104805d2ad649ec18a8d9a80bb10c4008866b005e197421088d50a05012622d8e8b086200bc20180110cd611a41f3836306860dec1be82092232195c176866f11d61082004c33b0006036c024800900fe19a423486390b7e039c3b384df00b9002606d8049185e000c981827500121f7c8df8aa88013036c0248c2f00061d9400483310b9206741528e9d0c620c7c8fb93cb19f5012600480db00060274582842108d230bc024866d061e0b3c15f836302ee0e041be4049813a11a406d833b0006012433380b104360962024c0db0006002402483310b920a44163943109ce0cec0ba409d813a000c19885c90012012414882dd01b602fc74e82750c660c7c10c84dc817f027403f84690a9a19a408a800306621724004804905220b7406d833b1d3a100ca1884e705d602fc13282812056096204ec3310b920024024829105ca0a5c4d280db0006039c1ab84b31b4a0c4c62286970e8e53d421584f902d60d9c054819f02a641b40ae924f1b39012600480db0676000c0248357096630bc03f81150cd2047c19880030b9205ac6118153081a058c10b40498012036c19d809d000607ec0588b0508420cc4234854b05ae0afc1bf83630c9a045c024801103e20bac09f4117861e0fa421482ca8163199c30b83f304b20b0c3a7804901610276001833b01b60f6408a811f00120cc42e48c23022e0c7c04e4175a0620c3a08bc0030676036c1ec8115023e002483681170152429a0b5c2f502e9047ea1884e700b9045e1798216817f004416c83dd0502455204ec011022a0f6406d84e700120cc4195816905b20f7425d902d06c50026004827b0642027412d8331034e000c19d807f09be0454163866903460d8a04ec25b022a527c03f866901b60cec00180948013096c03f866901b60cec001949f022a002404ac3bb00b9002604e801100120c8419884f1012a069a04ec25b01b612bc1e2846900fe0ed41b1409584b60c7412b83210576025406d8331072602bc27888dd014e02a43ef8def07720dac1d081cd1b66109c215839480bb0c3c1f491088013095c19885c90012017413f821700c207a202ec00904b6095c19080db0662172414c80a700ba1f7c27385c906620a640548469017e01fa02ec35700b900262cb82390842096ca4f84690576025412480db06620cec00185c9077600240738357143a181c04e8da503f6002c08b400980fe16fc334834700122a44102811e822f01fc23485bf293e19a419d831301fa000472881c31dbe045a06dc3310b920b6c1ef8469082a00440b5825b01b505ae0b581c90b920cc40738291038a4f9443641c5866207120e4c16b0b920cc41ef8469195e0b6c06f835712f6092412d831d0392110c208807f082a262a0e4c07f08d2181c2e5838f1056165c208416b800605ac0e481cd062607ac2a242318b920cc41ef82db222a0ff410e82e683d7110c590416b83d6172419882db22ce172419883df00220b6c20a8469000605ac06dc3630cd6036a0f5c33106ae07ac4a68c4483d755ac657845a834708c418740db81b608140bb416b8b920cc41ef82db131a4f9417340db822a0022061c607085a0a3a05fc0bf09f6119416c409d80fe1724234809d0c0d02fe2e4859708423ea412c8a39058901c62e485dc80bb4ca42e483550ece12cc36b4003a296000c0388411017e0ea42e4833507be0b8c06180db03460a5402e821727ca07aa06dc2e30b92181c2e5800308d2092441585df00fd030e05f93130882112417040bf80e2000c6124071866a32bc05f800305c617248a580710c0e16742f3858305fa4f7c19a8269069a026416c816b079d01c68a58003066a0b8c2e482fd069a09a403880ff10ba0f6c9f292631d4901c61718003066a172405f87672296030c17e826900fe036c1a5834d2626112c8ec8b7f0846167412b816b00e218ac317897082d711f4ae28ea480e33bac1ca824e8007000c061807e801703ec038400380063ebc223843f26260b848a5400385c6167c2cb8003273a52e2001c59f0b2e0ffc8a580030a8a0b8c19d84690b960cd42e484212aee1f5c4428823262630ac2f480050aea) (q (ReplayFast.packedGroup 6 0x31e002837a817b0ccc05f803d028213dc19980bf017a144409c81a480cf05b423887f2804f02fc00580b100ce025c06380d101a60354013811f078636ca033c2db0162002c002827300ce045c08f811b085e43c2033c0b1000a09cc05e83330a220edc4918ccf00760cac0338a2119f902f605e80fd023504560ae866908aa0df432b902a800b002c1d4800480a3231c1be400588d2014403f854d000a02c405f86390666045400483270ece18cc273811b07e2524a028c005017e0ccc0b4400586660014028816984b60024194405182ba0afc234811500060d8c18780eb06f900160b482bf05ae13fc00281150fbe01441bf400589fe00241168609128e10841f885cb000a522494d411f817e02c408f417981be033c06a842482ef383c09a8f348103152c04082b682eb0964097822882e7087487140c5815e031408d4171815e099a0b6c63906ed05ae01e80af0901058e1e482b509fa0ae20aec4e105ad05561b1837b057e199c0c84151826a3c6a04cc3af0131053e1e38098827f0f3404c413b8796026209ac3d1013104ae1eb8098824b0ec404c4123893a0262090c4af0a55004626b8010823f1364008411b89b6004208bc3f9002104460bd801081fb0fec00840f189960042071c4c9002102fe0bc8010817b118c00840b189e20042057c4ef002102a62768010814f03a42bd409daab20542048c387012102561c181c0811b01ac21d404381e2010a045c00b057d01761b1837d05da017420a83ef0776137c959812905f61d2c811808b01720c3a045c32f0e2a13ec3f8833b07aa0dc2044c33f0eda04ac1b040818ce6503202ec3bb082a10c415f401f801640e41f690490046007c012805500d20174839900f090e3bac34094ff0c6642b4960405da07201742ca83170c0a0fb48809049004601a411a935f013201e4040808b011a026424c808917b90236034809509322f74166808c812b0ec4a8588971f2d02365448ac7017a29d2045c09901160ec424c89cf0b020272045c49914790206513805d0b2a181481c83ed220201a40408bdd011602265648cbf04060b346338f94810301742ca8605062e0fb48248023010201a411a808919262b5404c9039174e088c35682cd17c90226296805d0b2a18141f69049004601a411a8099073231d4824805507da4d7c81c8079011a46949d187d30e4e2f7c0448a8a811b01e411180bd00024f9c7de8f051d82056453782d31e5e06b47b5408180d20fb404c808118ea2f7c04584a319ae2e945528ad2811732a45618aa5172d02061f68099146e128c522405d8c0a0fb4880935f087a039a005c00b00921f7c045859b0132020419980af04a202540058081011601242cd87df0742017405480a70119025600580490fbe022c2cd809901020ccc0578251185e196402e8135012a009409d818d034205c42338b99063e078a04ac00b0666022c04080490fbe166c1d0805d00e20b94046c08512ca0a3a040c08b0cb232c4005833300ba232c040835b0092084c13985c50bc2486c0918e8b17fa07e437c84cd03c61a3c2ad8321011a45f48a281350ad20682046c08b0cb2166c02481d68117002c0c0804906661f7c22d808b0b92053c00484a708d20f4c34c807f022a172c2fd888528620aba045c05d084211a42a5809506c50206040830f0016012400182828103002c0408c310102002c3b3859b013201245ee84a317c50206109859b01321964005805d00920ccc14182730fbe32c43f18bfd2aa22f3474583a112ca0202005c0b1011a022c005805d17ca2cc46498ab90f4e2e32058c0b1011a022c005805d0b3a02ec07180bf17ce05cc5b540e3957605cc54340bf811a0174005808b017602c404c80490be206543b6818907ae06da05dcb0d16662bf45528a728163002c045805d0092166c1f3821308420eec23484190626152c6c58cd4811b02344f2409586f609bc1be408d811a002c4fc8a2d0a9609bc4e6408d80ba28ba040c0812326046a040c08107ae06ea045c00b009246f41a7881d253e4e742fd8601050a1a6434e84c70c5a071c8c582608017002c0248c2e8017172402e8049001618b425986590012108403f800308d2527c22e833101ce4e1c83d95e709be05a411c801101160c4c07e800103861114046836d227606140c787b705ee1f3c9d6400b996202ec07383310b92012405884f90e8e025434c869b0bf217ec28f84c701c64e1c005810705ea02940a9814302bd02560738049016213e43a38cb101760cc42e4805d06ae00240718c450b36002c04c8965074202543a380bb06ae311465880e301ce0cc42e4805d0bf203fc34b96430532130c18e821d081102c619885c90092579c0588201103102c602485c90662579c05f859b03ae026402e8965002219ac658823701ce137c08b82c70bf60b9434c833b06ae02c408f828f22d6021402a8121022204fc092813f125e258c1118b78827f25b449b82231369049631c903112ed047eae2847d2a8e3a9208bc0490b920cc4af380bf0b36075c04c805d12ca039c1348607022e032c5cc918d01b6047c18e89f6823f11dc106855f143d045e02485c90662579c2cd81d70c0e17a40738269013201744b28cb10176038c84c918d08fa057a05fc5c90662579c07384df00ba0124004859d0d321a6c2fd80bf20d609245bf40db8b36) (ReplayFast.packedGroup 6 0x3fb20aac07b12bd051e667825720f5050609a8fda8237016c860914280f7007c0058b3880bf01a40058b6301ce01ea00fc055003e2cac0918b2e803f000c03b80550d0a1c548fd84f300be571c961801f007a572405f80ad0c0a037405982370142039c10940a182aa050202fc4f30a8e000c03b868500aa474c11a871523f613ec279811b003e051c27280a1017e072c8ca94bd24c60e2430285ff0bf2050402f85b3075a1adc0aac33f15f9051e279805503b605aca5e94cd0712000c01e85ff0cc603140f1414180d22f7c58589e0805f317c017814118c500be001802f028e29040018069005e051c5d08c5f17ba2d142ca8c65198e0aa425f8aa50b7a115456780a90515051e5948c5f170a051c51d806917ba0de40a7c507015238920a3cb8518be28940348bdd06f245dc28380a9017105160918c6282830154091413b827e471209bc0f90535047e00f8002823b0b046f6813b1bcd046e326864f18e9045627e85071921044628384ff134501a6034800281e7402425a8f5881bf08dc11a80dd006a054a063ce0f1cba013cb2f40b381660b7c0958e648167398c09a8ff8815f396409a812b1fce43047f2409783ca291203ac0030b2a0f0202fc6390c7a05f45858b4a80bb3d747ad8f3f1e323d840fb8f6680b7000c2cd80030d0219f404b805d0cca18ac010805b074a11f410e807502cd017600180f3012e13dc331805d00b6303c02f405d80061654279863308f20c04057805d01bd02be0018477015e13cc00584f709be1a0433e8069003e02cc13482c702462f7c0638b4f16023bc44a840c78006002c4d78069018e03247bf81110236074c7c2814f1f05044631e85610c661134335903109560ceca3440f389e62cbc06980ae81bf4d840af40d3800601a40058595017a037c0698bb914b23d0c1bc8d0881a719ac069845518e1037e0048d0f14b60de45dd40d39716180c51540bd8cd62f7c5ff8a0d16de09c46004097812e000c05e80af09e6002c4d784f700d219f42ca8a950426031c08b80c980063ecc09a813f1c76007c7db40c789fe54ba05ec003015e13cc00589af0cfa16548b7808f042629ec7a18f8e812f002c27980970b86406c0918ab2812f000c27b8069015e19ac27984df0b2a045c049c5650176279203bc5950005017e0018595001619f402d805f24ca256c242405f8006008402d85950cfa1a046dc8239015e13cc00589af08fa137c1cb80690532198c2cd80750c0a005c1d28385041a0c741918473023e01dc04989b080b711fc241937d0042017c02d4065926e283c52c8a0314ca500c4f7405f860a1a0433e86050351016e001847f09064df402d80650b36000c332865b0c5a02bc823806900be12dc0659303026e57649c340658006016c24186630619016e001805508fe1a0433e802100b6196c331805f208a09a202fc28f1bf20f0202dc00300aa120c332815b051e016c1f0830080b7000c02a848308fe19940ad828f17ee414c010937d02ae1a0433e8db9015e04a4961834905d618c42d9831d2b7e0c8c30382c705de000c034828f17ee425c02d866b01e6000c034828f20a62fdc84b80c709fe034c20580c880b72cbc04b80bd165d01562cd80028043000c2cd800313960094010848300aa016c2ca83be8043272c02f8065087a18140104093842a073a010c0651396017c21e80590042009426f84f309ee02bc23e867d0d020a5c15883970126057a063c12318f5025e27e84ff169d024e001800b135e01a40a293c102a64b4406f80c721c6047c03b894f137625f487a896c80b7018c030805b051e181421e405d88ee53fc14740118126025a001c0110006002c02e815508d103f601e817081e3037485840adac1202fa052d3a303065202002c2230d15000e0058003000901fe09a8f8080a338ac09f8e26801331d42838b7c800b01440528469001201fc2df8639000a0d02052c0a901cd0146234800900fe16fc1ec800500ba0d8c05680a50a9a16fc31c86750d5e051c3aa941f00a102b61b18469001201fc2a685bf066232bc08a836517bd029602e811d050e03ac0a0400980120014198825b0c12251c19485e3015a02940b98110814b251c2f18e4b04563114052832c815b178c12d833105260a94172835101e202b401290e2814b096c83d82f506620ca430480cb014a576407e8cce828f5214132414182ea097209cc2ed0ca21b62090d4bd08fd047e00581ef023e04844b689b106ea25f2090c205125d047e597894b06ea252208dc9bb12da4ea44be4077931601dc4cb4117979a29ec084810d016e2152079c1992139032609590091fa63d648068ed51efa032479d40d381a62f944c98b31171a515c64440d381a62cbc51588fd1919034e05e82fb0ea21c94069892f141628d4a0189f881a7081412340d188163972063cde70816061a05ec94f161a2ce43998afc8117035c57a40278bf62dfa008c011011611a40638363000a09cc00587df0b8a0a0401383dd02c60df433585c30c720bb446483f115324cbc210408b8116139a04bc0970235022e002827302ba051c05e4011811603cc00840bf81a21502008c4f5000a0ccc06980bf023e18cc008811b294e009408b411f817e13d419989790046045e84281a681a70d8c06384690cce170c10480d306fe138c03340d3800a41fa068d1270241)))) (q (q (ReplayFast.packedGroup 6 0x100404c808c8123017407d8101020602447618ecd1d360c0c1ae81ad01ee0602048c05d0206003c048809383ca0512048c05d0202040c0d9814b1c023ccc07b835d035901ce0398ffd05be3fea039c041027e3fe2038c15b03d5017602e825f004600c401a8983013e033c01c8077077a17148fb807f0bf20a3c3c9810680bb01c404f80cf007201dc1de80e50196033401a80310046030c0a3800b012e1f7c5e582130a5203f4aec8237074a02cc0a98e130122045c04a805d019228d4284807280e3033c01c8077077a002c1d1828f0bf217fc03f81e300e101fe01a80310046260c12f85b480e30e8c067803900ee0ef4059828f0016025c0388333006a008c0a183310426033407f84e7013e269c03f8237023a25044e08095012624da03fc07700e20cc410980cd063601fc11b938880ff01c41998035019e00e403b83bd07460cc40058097017a008c0a1809f046605b41098c91165e318c53d807f012a0cfc0c74071819e00e403b83bd07460a3c2ff80ff012e027c06580350046079c03880c31b56315412f82732bb202f407181f48187002c0f140bd8196071ca23409f819e00e403b83bd020a474c14740978892027c1474095a38a04d416f8e348123024416f812b1ca9024672981351fc101462058050811f01ec0d140618276018203fca0112d604bc1ce4063826a3ec2030d1c5026a3c02025c07f1c55009e0ae804b00aa056c013872b0a8a571c6fb8de523e60a3a013c02700960184031808f02ba01540e3809107420e945978385041a034c062408f812e00bc02a804b01aa05740e3804b00aa056c23d830d011e38e47b28215026a47d47d8408f809611ec02a812302e205740e3808f02b602f40618135048202547f1858b06dd030e7158e5704760d7472483071ccd02f6025847b00aa048c0b8813d02ba071c047815702b60b1c15980951c2a38ac18581d312ce2544991830323c5025609a823d1ede3f5429980951fad0186030808e812f015407b40618016009c030408f8096057402a815b011e025c6fb80c31bca0a3c6cf80bc818742540134097811e015439580c3012e318a061c055011e03dc0918a36811f002c02a815d0096056c061804b027a016c2a3806501e60e5c06b808f0b7a03bc84482ff26460a2c08640ef946a016c2a3876f051627544e381490305023e02580f300b6151c09e8065072e035c51a86670c7a023c0f392af0d5e0cc489a408f80b6151c013c0770096023c07780f3004e058a079c13d00f624aa077c08f009616f4079813d193603ba079c08f0b7a139c077c00b0b92171453481d8811f012c02a867f01de023c0ae815b06e603cc1d083e30c0217243ef91c502ca02dc09a8e38811f01540ae804b02b619fc1cb828f023603bc047802e81df08e43c194150649023e07c812b1c9203dc04740bd82ba012c02a815b051e02f439595c70a8a37dc8f940bd80aa0574025815b051e055c03b811b22ea160495e8e6b1efa3cec7e980bd01de37dc8e183bd03e23fea030c0550096018406ac15d02b6030e14780770235018602a815d0096056c14780770782057403b917502b60a3c06a842b085a07c406181e900c203cc0958e2b1cce39ec73c86870a66324205ec33303ce02c40cb89af017903ce73583111fa501861988061043a4f9414493dd0772065c0f340bd81e6402a034c0690179024e034809280cb01a4032411780d2045a06dc06917c902ee03480ba8007036c00140b780d202da0d7c069035d07de03491ea83e301a43b241efa56e000a0f6c069179907ae823800283d301a4aa141e380d24c0a0ebc0692581073e03493c0839b01a48b241c980d2220a0e3c6630005071632d8002838701a460341c180d2283a0ddc06910a506b60348bdc835701a446141a980d225da0d3c069161906960348be6834701a44a541a180d20d620cfc06913c106760348b10833301a4509419180d20ba20c7c069141906360348a1083131994001418780d229ba0c2c0691535060e03489c8830301a45b7417f80d22dca0bdc069181505d60348c0c81833e349f48f988097000c2cd800e805b338c27f8cd6801f0574016804b1e2604d4701935f2086056477a800f0196033c76e848f02ea016c0b584812b8e179423092492bb23c547748533018105d61d0802c802b01641d18014809700b403b90c0805b000c788812b05be380c78983451e1200b478685950236160411d8eff00ae0874788812b1c06021406782df20c63c4a016c0031e2205740958e0326be003c02582df1e260d14784806d281e05642fd8ef5004a3b7478b81b101d20ab42ca8069001e4af41de952d1eee550c13186b0805700b401540278006009c2cd942282e701a413a417180d22f7a0b6c0f7005d05967b78e2b047e3dc2013cb2f00061654599816d02e22bf40348e810e561a144f282231662059405d8b350b9245d47e793030eca096c11880270b6d05c657e833f02db01a402a802f03ca2f7a090c05b007a04840b541698d4a000a00fc01f1255059e054853e82bb000c2cd815c82c7002c51a415d800616540b1816702ba397a0b3c16300ea0efc0678ee082c73fcc09a8e5f26be000c03481351cbe0b7c7f6924f1fba411c76395c52086033406580cf1eea027c98182370a52054c7f48ff71e6e339c1508417091a10120aec12b2182) (q (ReplayFast.packedGroup 6 0x4c0cc40438442541200ec01d255601a402b876d0fee124402c4029889e05c200ac051000f17342e58007002a070c2e2826305da15b402a821303da070417c82230ea21c941228243058e181c03f8127046a054200ac33f000e0bb431e85d30baa1934333801500da15bc1128043255601bc84487ed2a0a4c8c103802927520d7c3b686ff092206fc089841f2a72100404686f50dce114c22c816f21a204cc404809b1a9900a6003864d0baa174c00a806f21125414103806d0ade089402192ab0cce0bb431e87ed02264c8c16880291dce06fc2488400805306c420f802880df19342ea85d3000e01b42b7822500864aac19f82ed0c7a199c3b7882106c20d7ca0881b505a201bc357826d05f21d2c30f849102261002037c1b505da18f4297806f26461d2c30f8491096210ca037c18b086d010e19f82ed0c7a199c3ac86b50eb61d343fb88270ede5414991810f28220d841af8207036a0b4413682c9083a1fa43df845708b214bc2864015867e0bb45f8863d0cce0c6483c813910161d643ad81b50e9a1dbca82835f05a209b43f4818b0a5e219c21b400785da17342e985d50ada1a142e58015044601bc19f83792902028c09c87590eb604a40da874d0ede54141af81fb03fa0b1c1698043000e172c08c83310b92181c148811f04a6057c0e78e42800f0b1c57788790b8a0fd437686070de6047c8dc807f046a390c71f8321000d01be34281ab03860614009c5c5128e4a14198825b00d607c431786310c5209dc009406ba77e251c942825b03ee18c44bf401583820054523405786c2015c1af4015867e0bb431e85d30baa19343338867003a41e4955856f00d2140428384910fee022450c812902d60052034cee700ae4ea202cc5d302e201442ea80530446289a02bc1b10169007635a875b104e1dbc8528361003a0d7a029c54b05da0cfc32681390612202c0da87590eba1d6c3a687db0ede45dc2bb835f00de02d2028c54b04dd00060ac8000809f056c000404b838e0002024c13f1f2d001e00382410735011e1d0828e80830144025403b8a960cfc1768651041608240ff863d03f6250401d93a92822202c84791551dce207c11381b101ea1d34991841f274900ee416854b067e1944020835f06c200ec0da80f50b7e173486580eb121e104c297829d086d010617686510c7a199c3b6876f0fee1d6c9558491126100ee5a0893a803306a44a782ed125e00640a6943b2a0a43d484f926d03a2075429785050e9601ac15183f70b4e1d5c3b494ed2902175a01ac94f125e08144c94019829a50ec87a909f24da06d403580188063000402d83eb15cd00ae02d8481090e4b44856838d02bd008e07c8c98802f04444d44015825e00ba006c0b103dd000602a8001001a005a000c60500010036006800100ee3bb408f8441089200540768540801b000429e81da800301dc0ae8055006200ac011803b0082003400081eb021a07b419f95c70b020e847f281f1027e0f047f5400d80aa0574018800d0057005cafc802a801b057402a8023006200ec0208001021a07b4006803529760de405d8a7c807712dc10890bf24ce015c001803a808304fc0208f9f21823e7201ac4fb0a0e059a011c05500ee00d408f815d008e0404afc813f0082008a023c049008e005a024c4b700ae000c10b4047823e4d7c21e8546806b01dc018815d1dda005430285c90bf2005c70b844101da039a000c055000200d4302815c806b01dc0008041027e00c408095f9004702146218fea800300040e28188800301540f5800116ca05d451a8d190312005c3168bc9189e348401182cd035e2bda011c055031218a40f580011a3228d45b28bc9189e34846b0807522ee1d4439282050282091a000c1eb146a000401a80e1019a015403a823523a6008c0428014806b08dc0f58a3500030004111803500f207ac51a8055023e005c5d78b09178a05fc0928195152e17243038bf70a8a073419b4035806a01542fc803102b900d60f58a351ca200d402a82a6806b0004029804f0ae24e4a00bc1eb006a047c0ae802b2086288402c81890c560e848e995c5002e016c6bc8266805704fc02081eb1fd601d40f8802a802f07ac4d78035023e057409f80772086005c1d081e302d23fd419b808f0a6201a201ac1eb00ee0624018862b02ba17e42ff8eed002a45bc58d83a129fe474cae280010342016c4e5924702a6085c6bc80af04ce05dc0638e51060604d451a822f1fe900c6018813f002e0342018c0410816396a015c13f1fd610b42158fef1fe214c46484015802a39740958fea802b0b7c09a8e5a801f003c205813f1cc9003e73381351ff9000e01c80350062008c06680cb019e0174081810101f6002c03b83bd03c608dc015815b02b2000c1d38073199e01240078015008d000e02e802b02b6016c001848680570624315802b00b6474c23f402b806a032c0a98161006a032c02e81030072008c0188ccf0092050c03881e300550056020813f0a720052024c0490a8e1a04ab281d6802b0cec01a802301262cbc631802b0286024404c807d002a3c3a015c0390062008c015409998c6024403e8f0b1e0e0d74181818080fb06cc053812f2c1a3b2489c807c81230e8c79c4047808204fc1d08f7a801f017407d810301ca077c00780911e3a3dbc75c8f81012606f408582ab008e) (ReplayFast.packedGroup 5 0x39c10980770236002c0b58487005626bc08b80c9022a057c39680df01964edc2398016803b016c073800b013a084c03b811b012e571c38a86050bf2007c09080ad017e037412a81cb046e04a4a5e80b3004a007451a8109012900761098007003a04340109322804b02840aa401fab8e17e402d86050e2a002c04e80e700ee012c01c8033006e009422f8c37046a1fbc9618129072e533421c81b905d6269c00f805f00f62564079808f12ae02944a4401f80b6039c005821300ee046c17d87510fa2007c01480070042043400e402984d628d2010c213000e02e40f6801c8007016c02782d5090e000caa3401fa68a4e8c045401d9c7a04d47da4015840a005484f400780ee001c0008c92800f00045178001034a001c0008b33002b0cfc00082ed22ee08141bc874b029a49b420d8757036a0a8c07a804511fa175a009c9f1031a275c2e182092a1203ac0a6943b09be14bc05c8a5a802301dc5df4007800201dc5c7400180aa17340038b910ada001c00080110096172c2e280870026016c1a989f9002a084c055827d2401005602d83530b8a01e40a88605051e0054ae2810d04f216d41b4862f0041004e00389f90d0a172c00985cb0ada000400885c5010e01e40a88605008d004e109930f002500562058062802315b402a85cd000e0042000c0550ada1734003800100232e442e2801c8003004400081fb000e173434285cb003e281a008c001000e173400a8010803f01ac0864015800207ec0038685021a172c035400180021734003868517224c3c10985cb0025000600385cd0ba6175402a8015009e00049af811f003e3bf47b08f271d7a042c07481b1080d007e2b68571024a04fc06080271eca128479440158ada005471b8239046a08dc09281f300ba03741268baa803b0f043c58178802b38b42b88e368023087c5e0400780aa004400385cd166a172c0ce81c90d0a067c00a8013030d005655e812502e1004602a80070022193400a89ef13d2170c00e9411103e1f349d1839701f2279c807801e803b05f419f84fb0a02141c59780a9258e233400f8c4c802b1934a5d80d9154a088c3b78b4b0eb61f6409280828023001c2e685cb00221a1459a8895002629f2008c0070b9a172c0088685166a213400989c48023152c11180070b9a193434285cb0022015409285770fb6208ca088a9d029e2cba008c88d166a004c53b40078ba6175432686670c7a0bb4003854b002a004419f805300da088c00e4011800e004425f80150b9a1a142e58199030606ec0094011800e0bb42e685cb089a00a40d6805b02e2120423f845502520e5c008934b0a961a147a2856703da))) (q (ReplayFast.packedGroup 4 0x2c64c401d804a007c00d802102c6280c43381c10002098ca47909f103e1d34ac09323126e0134096800d041e114400e4025804a058c00f801b00162bcc0bd87a71789009600f8a2d004a007c5c640258002007c00d82ed044655f406d400585da0cfc0024021800628ec00fc003005e006c012812f003e258c005801f172a000c0008667004a006c0108205003e009c2738b8b007e51f48d28b91001a066c5c3402785b616f42378066804b006c010802500aa04da012c205032500864fc801f80aa152c00d80f9036e079400f8001004205c44e8801d213e1144007800d025e00ea010c28d0fae1c7200fc0f90a96002c51a82050085007600088c7232d006e4f28b3100162ce400381a700ee2bf4a4788210fb21c745994017800600ba007c33f2646028c3a5874d20461d5c3b6948f28224aac1af83610002106c15181bf01ea10d4022846b0bad00260f0801a8007016c0048031009e000c15e84868013015402d804b001601dc073811b042600743ef80170252002401e847f003e05ccb228a2101e201040078027032202dc0248d2d06ba00841788060804304a403280f3030602040c6401fa99a03f2004c21300ee002c4d78117019204540048171005a007c27f822f148a0e2c569401f82e228d45d78aa515b9005e00e87df00b6) (q (ReplayFast.packedGroup 3 0xc00d801d01f2001400a8001171d0016333801b0002281443582ed001e194466c948f213e55f40098131025a0a7c40f800d0012138c228854f0d3d000e00d801d00020014005801700ee000c013812f026e007a013c001003624e44b780151379000e0018994804b000c5ce4023800632fa010c003147900660018cc6800b000c017801d0036001400580112b0200643a580232046001ca4740118002004200cc00100360774227807718e900164b68005006a006200fc003000200bc00d8a3512722814097800e803b000403b81a48003000400f80da800b002c4dd40018036007400f8021000200145c64021803e) (ReplayFast.packedGroup 1 0x5500ee006c00e80010006008c00580190042005401240038016000464f801b003a0004003800314be00441768cd9213e08ecabe4003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35718 : (runProg 6 (evenMask 217) (s35718,get4 s35718 0) p35718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h44 h64 h76 h80 h84 h90 h91 h93 h102 h107 h114 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,Z7797,(R u1 Z3 1)⟩,⟨Z875,(R (R Z5095 u84 84) u91 91),Z875,Z875⟩,⟨(R Z1921 u102 102),Z5633,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6741,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R Z166 u12 12),(R Z4263 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1109,(R Z5207 u90 90),Z1109,Z1109⟩,⟨(R Z2185 u108 108),(R (R Z5727 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),(R Z6886 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4559,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1352,Z1352⟩,⟨Z2407,Z5837,Z2407,Z2407⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨Z652,(R (R Z4991 u38 38) u102 102),Z652,Z652⟩,⟨(R u1 Z1674 1),(R Z5450 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2644 116),(R Z6338 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3641,(R Z7469 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,(R Z5133 u84 84),Z924,Z924⟩,⟨(R u71 Z2012 71),(R (R Z5661 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2949 121),(R Z6780 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R Z4327 u38 38) u91 91) u102 102),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1137 7),(R (R Z5247 u38 38) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2250 44),(R (R Z5748 u38 38) u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),Z4656,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1487 93),(R (R Z5357 u90 90) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2448 u107 107),Z5865,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3509,Z7204,Z3509,Z3509⟩⟩,⟨⟨(R Z699 u80 80),(R Z5021 u107 107),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z5472 u91 91),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2735,Z6406,Z2735,Z2735⟩,⟨Z3694,(R Z7526 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4099 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5156 u84 84),Z982,Z982⟩,⟨(R u120 Z2064 120),Z5680,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4447 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R Z5267 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2321,(R Z5775 u114 114),Z2321,Z2321⟩,⟨Z3357,Z6963,Z3357,Z3357⟩⟩,⟨⟨Z484,(R Z4921 u90 90),Z484,Z484⟩,⟨Z1563,(R Z5377 u90 90),Z1563,Z1563⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6038,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3545,(R Z7294 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),Z5053,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),(R (R Z5495 u91 91) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2781 62),Z6514,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3756,(R Z7588 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4160 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1072,(R (R Z5179 u84 84) u114 114),Z1072,Z1072⟩,⟨(R u121 Z2119 121),(R (R Z5709 u38 38) u102 102),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6847 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4521 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,(R Z5286 u114 114),Z1222,Z1222⟩,⟨(R u62 Z2351 62),(R (R Z5805 u107 107) u114 114),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3415,Z7055,Z3415,Z3415⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),(R Z4954 u91 91),(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5406 u90 90) u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2579,Z6138,Z2579,Z2579⟩,⟨Z3606,(R Z7404 u80 80),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5075 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1850 116),(R (R Z5600 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 Z2853 120),Z6678,(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3803,Z7705,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,Z7803,(R u1 Z7 1)⟩,⟨Z882,(R Z5115 u84 84),Z882,Z882⟩,⟨(R u7 Z1981 7),(R Z5641 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2934 57),Z6750,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5212 u91 91),Z1115,Z1115⟩,⟨(R u44 Z2193 44),(R (R (R Z5732 u38 38) u102 102) u114 114),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3232 u64 64),Z6890,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z387,(R Z4595 u107 107),Z387,Z387⟩,⟨(R Z1363 u28 28),(R (R Z5326 u90 90) u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,(R Z5842 u114 114),Z2415,Z2415⟩,⟨Z3469,Z7102,Z3469,Z3469⟩⟩,⟨⟨Z663,Z4998,Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R (R Z5456 u38 38) u91 91) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2648 116),(R Z6362 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3647,Z7493,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z5140 u38 38) u84 84) u102 102),Z938,Z938⟩,⟨(R u71 Z2019 71),Z5665,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6787 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4339 u91 91),Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z5252 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2259 44),(R (R Z5755 u107 107) u114 114),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3324,Z6926,Z3324,Z3324⟩⟩,⟨⟨Z440,(R Z4904 u84 84),Z440,Z440⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5363 u38 38) u90 90) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2452 u107 107),(R Z5970 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3517,Z7210,Z3517,Z3517⟩⟩,⟨⟨Z703,(R Z5028 u107 107),Z703,Z703⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5476 u91 91) u107 107),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2744,Z6419,Z2744,Z2744⟩,⟨Z3713,Z7536,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5160 u84 84) u107 107),Z1023,Z1023⟩,⟨(R u120 Z2076 120),Z5685,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4470 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1184,Z5272,Z1184,Z1184⟩,⟨Z2328,Z5784,Z2328,Z2328⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4937 u90 90) u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1579 u29 29),(R (R Z5383 u90 90) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2507,Z6058,Z2507,Z2507⟩,⟨Z3550,(R Z7301 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R Z5060 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1820 44),(R Z5502 u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6542 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3763,(R Z7592 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4167 u84 84) u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5189 u84 84),Z1082,Z1082⟩,⟨Z2136,(R (R Z5713 u38 38) u102 102),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6856,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4527 u38 38) u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5293,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2364 62),(R Z5813 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7063,Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z4958 u91 91),Z599,Z599⟩,⟨Z1637,(R Z5431 u91 91),Z1637,Z1637⟩,⟨Z2585,Z6178,Z2585,Z2585⟩,⟨Z3613,(R (R Z7413 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,(R (R Z5604 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u120 Z2859 120),(R Z6716 u80 80),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3818,(R Z7736 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,Z7824,(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5122 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5652,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6756,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R (R Z5216 u91 91) u114 114),Z1124,Z1124⟩,⟨Z2202,(R (R Z5737 u38 38) u102 102),Z2202,Z2202⟩,⟨Z3255,Z6894,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z398 1),(R Z4619 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R (R Z5346 u90 90) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2427,Z5848,Z2427,Z2427⟩,⟨Z3475,Z7147,Z3475,Z3475⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5005 u38 38) u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R (R (R Z5460 u38 38) u91 91) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6371,Z2658,Z2658⟩,⟨Z3663,Z7505,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4059 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R (R Z5144 u38 38) u84 84) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨(R u121 Z2962 121),Z6795,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4347 u91 91) u114 114),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z5258 u38 38) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2296,Z5761,Z2296,Z2296⟩,⟨Z3328,(R (R Z6936 u28 28) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z460,(R (R Z4912 u84 84) u107 107),Z460,Z460⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u44 Z2459 44),Z5986,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3524,Z7222,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R Z5036 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z5481 u91 91),Z1773,Z1773⟩,⟨Z2761,Z6438,Z2761,Z2761⟩,⟨Z3729,Z7547,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4139 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u29 29),(R (R Z5166 u84 84) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2089 57),(R Z5693 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),(R Z6829 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4484,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1196,(R Z5277 u107 107),Z1196,Z1196⟩,⟨Z2336,(R (R Z5790 u107 107) u114 114),Z2336,Z2336⟩,⟨Z3382,Z7003,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4943 u90 90) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1588,(R Z5390 u90 90),Z1588,Z1588⟩,⟨(R u57 Z2518 57),Z6082,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z7322 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z768,(R (R Z5064 u84 84) u107 107),Z768,Z768⟩,⟨(R u44 Z1827 44),(R (R Z5587 u38 38) u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2839,(R Z6566 u28 28),Z2839,Z2839⟩,⟨Z3780,Z7605,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5196 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u44 Z2151 44),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 Z3189 62),Z6863,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4539 u38 38) u102 102),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),(R Z5301 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 Z2384 126),Z5819,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,(R Z7074 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z628 93),(R Z4962 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5441 u91 91),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2632,Z6222,Z2632,Z2632⟩,⟨Z3617,(R Z7439 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5083 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2868,Z6723,Z2868,Z2868⟩,⟨Z3825,(R Z7747 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z5128 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u7 Z1996 7),(R (R Z5656 u38 38) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),Z6765,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,(R Z4311 u90 90),Z247,Z247⟩,⟨Z1128,(R Z5238 u107 107),Z1128,Z1128⟩,⟨(R u44 Z2244 44),(R (R (R Z5742 u38 38) u102 102) u114 114),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6900,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z4647,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1479 93),(R Z5353 u90 90),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2435,(R Z5856 u114 114),Z2435,Z2435⟩,⟨Z3501,(R Z7188 u80 80),Z3501,Z3501⟩⟩,⟨⟨Z686,(R (R Z5010 u38 38) u102 102),Z686,Z686⟩,⟨Z1726,(R Z5466 u91 91),Z1726,Z1726⟩,⟨(R u116 Z2700 116),Z6382,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3689,Z7517,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4083,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u91 91),(R Z5150 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2055 u56 56),(R Z5675 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6801,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4431,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5262 u38 38) u102 102) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2316,(R Z5768 u114 114),Z2316,Z2316⟩,⟨Z3351,(R Z6941 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z473,(R Z4916 u84 84),Z473,Z473⟩,⟨(R u126 Z1546 126),(R (R (R Z5372 u38 38) u90 90) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u44 Z2472 44),Z6010,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3530,Z7265,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z719 7),(R Z5045 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R Z5488 u91 91) u114 114),Z1791,Z1791⟩,⟨(R Z2770 u125 125),Z6462,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3738,(R Z7568 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R (R Z5172 u84 84) u114 114),Z1056,Z1056⟩,⟨(R u57 Z2100 57),Z5698,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),(R Z6839 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4500,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R Z5281 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2345 u125 125),(R Z5798 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3388,Z7024,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z580 76),(R Z4947 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1604 u91 91),(R (R Z5397 u90 90) u114 114),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2547 121),Z6114,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7372,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u12 12),(R Z5069 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u44 Z1836 44),Z5593,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2849 u56 56),Z6626,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3787,Z7660,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,(R Z4229 u114 114),Z141,Z141⟩,⟨Z1104,(R Z5200 u90 90),Z1104,Z1104⟩,⟨Z2169,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2169,Z2169⟩,⟨(R u126 Z3205 126),Z6875,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4548 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5308,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2396 u102 102),(R Z5826 u114 114),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3447,Z7084,Z3447,Z3447⟩⟩,⟨⟨(R u93 Z635 93),(R Z4982 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1663 1),(R Z5446 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),(R Z6299 u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3632,(R Z7458 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z859,(R (R (R (R Z5091 u38 38) u84 84) u91 91) u102 102),Z859,Z859⟩,⟨Z1911,(R Z5626 u114 114),Z1911,Z1911⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6734,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3837,Z7769,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,Z7798,(R u1 Z4 1)⟩,⟨Z877,(R (R (R Z5096 u84 84) u91 91) u114 114),Z877,Z877⟩,⟨(R Z1922 u102 102),Z5634,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 Z2920 120),Z6743,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4264 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1110,(R Z5209 u91 91),Z1110,Z1110⟩,⟨(R Z2186 u108 108),(R (R Z5728 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6887,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4567 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R (R Z5319 u90 90) u91 91),Z1358,Z1358⟩,⟨Z2408,(R Z5838 u114 114),Z2408,Z2408⟩,⟨Z3455,(R Z7097 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z653,Z4994,Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5453 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),Z6350,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3642,(R Z7471 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5134 u84 84),Z926,Z926⟩,⟨(R u71 Z2013 71),(R (R Z5662 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),(R Z6781 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4331 u91 91),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2253 44),(R (R Z5749 u38 38) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3321,(R Z6922 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1490 93),(R Z5358 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2449 u107 107),Z5871,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3510,(R Z7205 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R Z700 u80 80),(R Z5022 u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1760 u102 102),(R (R Z5473 u91 91) u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2740,(R Z6410 u28 28),Z2740,Z2740⟩,⟨Z3696,(R Z7528 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5157 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 Z2073 120),(R Z5681 u114 114),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z316 7),(R Z4448 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5268 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2322,(R Z5777 u114 114),Z2322,Z2322⟩,⟨Z3359,Z6966,Z3359,Z3359⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4926 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1571,(R Z5380 u90 90),Z1571,Z1571⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6042 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3546,(R (R Z7297 u28 28) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),Z5056,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1817 u107 107),(R (R Z5497 u91 91) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 Z2790 62),Z6522,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3757,(R Z7589 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4162 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5181 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R (R Z5710 u38 38) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3106 116),Z6848,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4523 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),Z5287,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2354 62),(R (R Z5806 u107 107) u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3417,(R Z7058 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R (R Z4955 u38 38) u91 91) u102 102),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5407 u90 90) u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2581 u52 52),Z6150,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3609,(R Z7405 u80 80),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5076 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1851,(R (R Z5601 u38 38) u102 102),Z1851,Z1851⟩,⟨(R u120 Z2854 120),Z6686,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z3805,Z7713,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,Z7809,(R u1 Z9 1)⟩,⟨Z884,(R (R (R Z5116 u38 38) u84 84) u102 102),Z884,Z884⟩,⟨(R u7 Z1984 7),(R Z5642 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z6751,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1119,(R (R Z5213 u91 91) u107 107),Z1119,Z1119⟩,⟨(R u44 Z2194 44),(R (R Z5733 u38 38) u102 102),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R Z3233 u64 64),(R Z6891 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5340 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2418,Z5843,Z2418,Z2418⟩,⟨Z3470,Z7121,Z3470,Z3470⟩⟩,⟨⟨Z665,(R (R Z5002 u38 38) u102 102),Z665,Z665⟩,⟨(R u65 Z1698 65),(R (R (R Z5457 u38 38) u91 91) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2649 116),(R Z6363 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3649,Z7494,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R (R Z5141 u38 38) u84 84) u102 102),Z940,Z940⟩,⟨(R u71 Z2021 71),(R Z5666 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6788 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z294,(R Z4340 u91 91),Z294,Z294⟩,⟨(R u7 Z1146 7),Z5253,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5757 u107 107),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3325,Z6927,Z3325,Z3325⟩⟩,⟨⟨Z446,(R (R Z4905 u84 84) u90 90),Z446,Z446⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2453 u107 107),Z5974,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3519,Z7216,Z3519,Z3519⟩⟩,⟨⟨(R Z704 u80 80),(R Z5030 u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1764 u102 102) u114 114),(R (R Z5477 u91 91) u107 107),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2745,Z6423,Z2745,Z2745⟩,⟨Z3715,Z7539,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4127 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R (R Z5161 u84 84) u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2078 u102 102),(R Z5687 u114 114),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3022 57),Z6818,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4478 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1187,Z5273,Z1187,Z1187⟩,⟨Z2330,Z5785,Z2330,Z2330⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩,⟨⟨(R Z515 u12 12),(R Z4939 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1581 93),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u57 Z2509 57),(R Z6062 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,(R Z7302 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R Z5061 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R Z5504 u91 91),Z1822,Z1822⟩,⟨Z2825,(R Z6546 u28 28),Z2825,Z2825⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4169 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5192 u84 84),Z1088,Z1088⟩,⟨Z2141,(R (R Z5715 u38 38) u102 102),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6858,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4528 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨(R u62 Z2367 62),(R Z5816 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3427,(R Z7068 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z620 u29 29),(R Z4959 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1643,(R (R (R Z5432 u38 38) u91 91) u102 102),Z1643,Z1643⟩,⟨(R Z2586 u52 52),(R Z6194 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,(R Z7415 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5080 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1860 116),(R (R Z5606 u38 38) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 Z2860 120),Z6717,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3821,(R Z7741 u28 28),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,Z7831,(R u1 Z14 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5123 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1992 7),(R (R Z5653 u38 38) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z6757,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4291 u90 90) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,(R Z5217 u91 91),Z1125,Z1125⟩,⟨Z2204,(R (R (R Z5738 u38 38) u102 102) u114 114),Z2204,Z2204⟩,⟨Z3256,Z6895,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z402 1),Z4623,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5350 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2429,Z5849,Z2429,Z2429⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5006 u38 38) u102 102) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),(R (R (R Z5462 u38 38) u91 91) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3665,(R Z7512 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4063 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u38 38),(R Z5672 u107 107),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2963 121),(R Z6796 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4352 u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,(R Z5762 u114 114),Z2304,Z2304⟩,⟨Z3333,(R Z6938 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),(R Z4913 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5368 u38 38) u90 90) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u44 Z2461 44),(R Z5990 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3525,Z7243,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z713 7),Z5040,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z5482 u91 91) u114 114),Z1787,Z1787⟩,⟨(R Z2766 u125 125),Z6447,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3733,Z7549,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4140 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1051 93),(R Z5167 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2091 57),(R Z5694 u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3032 57),Z6831,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,(R Z5278 u107 107),Z1199,Z1199⟩,⟨Z2339,(R Z5792 u107 107),Z2339,Z2339⟩,⟨Z3384,Z7009,Z3384,Z3384⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4944 u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1589,(R (R Z5391 u90 90) u114 114),Z1589,Z1589⟩,⟨(R u57 Z2521 57),Z6090,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,Z7337,Z3569,Z3569⟩⟩,⟨⟨Z774,(R Z5065 u84 84),Z774,Z774⟩,⟨(R u44 Z1829 44),(R Z5589 u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2842,Z6602,Z2842,Z2842⟩,⟨Z3783,Z7607,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5197 u38 38) u90 90) u102 102),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2154,(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),Z2154,Z2154⟩,⟨(R u62 Z3191 62),Z6864,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4545 u38 38) u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5302 u114 114),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2386 126),Z5821,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7075 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z629,(R Z4964 u91 91),Z629,Z629⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5442 u91 91),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R Z2634 u52 52),Z6238,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3618,(R (R Z7446 u28 28) u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5086 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),(R Z5618 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2877,Z6724,Z2877,Z2877⟩,⟨Z3830,(R Z7749 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5130 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1997 7),(R (R (R Z5657 u38 38) u102 102) u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z6766,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z261,(R Z4319 u91 91),Z261,Z261⟩,⟨Z1129,(R Z5241 u114 114),Z1129,Z1129⟩,⟨(R u44 Z2245 44),(R (R Z5743 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6912,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4649 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1481 93),(R (R Z5354 u90 90) u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2437,(R Z5858 u114 114),Z2437,Z2437⟩,⟨Z3503,(R Z7189 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z687,(R (R Z5011 u38 38) u102 102),Z687,Z687⟩,⟨(R Z1734 u38 38),(R (R Z5467 u91 91) u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6383,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3690,(R Z7522 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R Z5151 u84 84) u114 114),Z971,Z971⟩,⟨(R (R Z2056 u38 38) u56 56),(R Z5676 u107 107),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6803,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4435 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5263 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2318,Z5770,Z2318,Z2318⟩,⟨Z3352,(R Z6949 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z477 76),(R Z4917 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,(R (R Z5373 u90 90) u107 107),Z1553,Z1553⟩,⟨(R Z2478 u64 64),Z6018,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z7267,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z720 7),(R Z5046 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z5489 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2771 u125 125),Z6474,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3739,(R Z7578 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4151 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1058 93),(R Z5173 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2105,Z5703,Z2105,Z2105⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4515 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R Z5283 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2346 u125 125),(R Z5800 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3390,Z7026,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z586 76),(R Z4948 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R Z5398 u90 90),Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z6115,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7398 u80 80),Z3575,Z3575⟩⟩,⟨⟨Z782,(R Z5071 u84 84),Z782,Z782⟩,⟨Z1845,Z5594,Z1845,Z1845⟩,⟨(R Z2850 u56 56),Z6634,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3789,(R Z7690 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4231 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,(R Z5201 u90 90),Z1105,Z1105⟩,⟨Z2171,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z6877,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4551 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5309,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z5830,Z2401,Z2401⟩,⟨Z3449,(R Z7085 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u93 Z641 93),Z4984,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),(R Z5447 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),(R (R Z6310 u28 28) u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3633,(R Z7461 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z864,(R (R Z5092 u84 84) u91 91),Z864,Z864⟩,⟨Z1914,Z5627,Z1914,Z1914⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6735,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3854,Z7771,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,Z7800,(R u1 Z5 1)⟩,⟨Z879,(R (R Z5097 u84 84) u91 91),Z879,Z879⟩,⟨Z1923,(R Z5638 u114 114),Z1923,Z1923⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6748,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4268 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1113,(R Z5210 u91 91),Z1113,Z1113⟩,⟨Z2187,(R (R Z5730 u38 38) u102 102),Z2187,Z2187⟩,⟨Z3211,Z6888,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z370 71),Z4587,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1359,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1359,Z1359⟩,⟨Z2409,(R Z5839 u114 114),Z2409,Z2409⟩,⟨Z3456,Z7099,Z3456,Z3456⟩⟩,⟨⟨Z654,Z4995,Z654,Z654⟩,⟨(R u65 Z1692 65),(R (R (R Z5454 u38 38) u91 91) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),Z6354,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3644,(R Z7480 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R (R (R Z5138 u38 38) u84 84) u102 102),Z932,Z932⟩,⟨(R u71 Z2016 71),(R Z5663 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z6785 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z285,(R (R Z4334 u91 91) u107 107),Z285,Z285⟩,⟨(R u7 Z1141 7),(R Z5249 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2254 44),(R (R Z5752 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),Z4671,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5359 u90 90),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2450 u107 107),Z5958,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3512,Z7206,Z3512,Z3512⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5023 u107 107) u114 114),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z5474 u91 91) u107 107),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2741,Z6415,Z2741,Z2741⟩,⟨Z3703,(R Z7530 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5158 u84 84) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2074,Z5682,Z2074,Z2074⟩,⟨(R u57 Z3019 57),Z6810,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4467,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,Z5270,Z1177,Z1177⟩,⟨Z2323,(R Z5778 u114 114),Z2323,Z2323⟩,⟨Z3372,Z6976,Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4931 u114 114),Z493,Z493⟩,⟨(R Z1574 u29 29),(R Z5381 u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6046,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3547,(R Z7299 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5057 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1818,(R (R Z5498 u91 91) u114 114),Z1818,Z1818⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6534 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,⟨Z3760,(R Z7590 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4163 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5182 u84 84) u114 114),Z1077,Z1077⟩,⟨(R u121 Z2128 121),(R (R (R Z5711 u38 38) u102 102) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6849,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4524 u38 38) u102 102),Z334,Z334⟩,⟨(R u120 Z1224 120),Z5290,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2358 62),(R Z5807 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z7060,Z3422,Z3422⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z4956 u91 91),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5411 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),Z6158,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3610,(R Z7406 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1854 116),(R (R (R Z5602 u38 38) u102 102) u114 114),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2855 120),Z6713,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3806,(R Z7733 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,Z7811,(R u1 Z11 1)⟩,⟨Z885,(R Z5120 u84 84),Z885,Z885⟩,⟨(R u7 Z1986 7),Z5646,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6753,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4280 u90 90) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5214 u91 91),Z1121,Z1121⟩,⟨(R u44 Z2196 44),(R (R Z5734 u38 38) u102 102),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3234 u64 64),Z6892,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4607 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5341 u38 38) u90 90) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2423,Z5845,Z2423,Z2423⟩,⟨Z3471,Z7123,Z3471,Z3471⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5458 u38 38) u91 91) u102 102) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6366,Z2651,Z2651⟩,⟨Z3651,Z7496,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4049 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),Z943,Z943⟩,⟨(R u71 Z2022 71),Z5668,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6793,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4342 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1148 7),Z5254,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z5759 u107 107),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3326,(R Z6932 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z450,(R Z4909 u84 84),Z450,Z450⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5365 u38 38) u90 90) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,Z5975,Z2454,Z2454⟩,⟨Z3521,(R Z7217 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z705,Z5031,Z705,Z705⟩,⟨Z1765,(R (R Z5479 u91 91) u107 107),Z1765,Z1765⟩,⟨Z2757,Z6430,Z2757,Z2757⟩,⟨Z3725,Z7541,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4128 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R (R Z5163 u84 84) u107 107),Z1046,Z1046⟩,⟨Z2083,Z5689,Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z6821,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4481,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨Z2332,Z5788,Z2332,Z2332⟩,⟨Z3378,Z6987,Z3378,Z3378⟩⟩,⟨⟨(R Z518 u12 12),(R Z4940 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1582 93),(R (R Z5385 u90 90) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2512 57),Z6070,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z7307,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1823 44),(R Z5505 u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2836,(R Z6550 u28 28),Z2836,Z2836⟩,⟨Z3776,(R Z7596 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1089,(R (R Z5193 u90 90) u91 91),Z1089,Z1089⟩,⟨(R u44 Z2147 44),(R (R Z5716 u38 38) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u62 Z3181 62),Z6860,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4531 u38 38) u102 102) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),(R Z5817 u114 114),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7069 u80 80),Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4960 u91 91) u114 114),Z621,Z621⟩,⟨(R Z1654 u128 128),(R Z5435 u91 91),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,Z6202,Z2613,Z2613⟩,⟨Z3615,(R Z7416 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5081 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1863 116),(R Z5608 u107 107),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2865,Z6719,Z2865,Z2865⟩,⟨Z3823,(R Z7743 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,Z7834,(R u1 Z15 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5125 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u7 Z1993 7),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z6759,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4292 u90 90) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,(R Z5220 u91 91),Z1126,Z1126⟩,⟨Z2207,(R (R (R Z5739 u38 38) u102 102) u114 114),Z2207,Z2207⟩,⟨Z3257,Z6896,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z404 1),Z4635,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u93 Z1475 93),(R Z5351 u90 90),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨Z3495,Z7164,Z3495,Z3495⟩⟩,⟨⟨Z683,(R (R Z5007 u38 38) u102 102),Z683,Z683⟩,⟨Z1706,(R (R (R Z5463 u38 38) u91 91) u102 102),Z1706,Z1706⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6375,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3668,Z7514,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5147 u38 38) u84 84) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5673 u107 107),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6798,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4367 u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R Z5260 u38 38) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,Z5764,Z2310,Z2310⟩,⟨Z3339,(R Z6939 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),(R Z4914 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R (R (R Z5369 u38 38) u90 90) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2463,Z5998,Z2463,Z2463⟩,⟨Z3527,(R Z7250 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R Z5042 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5483 u91 91),Z1788,Z1788⟩,⟨(R Z2767 u125 125),Z6450,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3735,Z7551,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4142 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1053,(R Z5170 u84 84),Z1053,Z1053⟩,⟨(R u57 Z2095 57),(R Z5696 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z6832,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4492 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,(R (R Z5279 u107 107) u114 114),Z1203,Z1203⟩,⟨(R Z2342 u125 125),(R Z5794 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z574 76),(R Z4945 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1594 93),(R Z5392 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2522 57),Z6098,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,Z7347,Z3570,Z3570⟩⟩,⟨⟨Z778,(R Z5066 u84 84),Z778,Z778⟩,⟨Z1831,Z5590,Z1831,Z1831⟩,⟨Z2843,Z6606,Z2843,Z2843⟩,⟨Z3784,Z7613,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4195 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R Z5198 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2161,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6866,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4546 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5303,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2390 126),(R Z5823 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7077 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u93 Z631 93),Z4979,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R (R Z5443 u38 38) u91 91) u102 102),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R Z2635 u52 52),(R Z6254 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3619,(R (R Z7448 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5087 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),(R (R Z5619 u107 107) u114 114),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6732,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3833,(R Z7751 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,(R Z5131 u84 84),Z919,Z919⟩,⟨(R u71 Z2007 71),(R (R Z5658 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z6768,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z268,(R Z4322 u91 91),Z268,Z268⟩,⟨(R u7 Z1132 7),Z5242,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2247 44),(R (R Z5745 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6918,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4651 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1484 93),(R Z5355 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2441,(R Z5859 u114 114),Z2441,Z2441⟩,⟨Z3505,(R Z7197 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z695,(R Z5015 u114 114),Z695,Z695⟩,⟨(R Z1735 u38 38),(R Z5468 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),Z6390,(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,⟨Z3691,(R Z7523 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z35,Z4091,Z35,Z35⟩,⟨Z973,(R Z5152 u84 84),Z973,Z973⟩,⟨Z2061,(R Z5678 u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6805,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),Z4439,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R (R Z5264 u38 38) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2319,Z5772,Z2319,Z2319⟩,⟨Z3353,Z6952,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z479 76),(R Z4919 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1559,(R Z5375 u90 90),Z1559,Z1559⟩,⟨Z2482,Z6029,Z2482,Z2482⟩,⟨Z3533,Z7273,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z722 7),Z5050,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R Z5492 u91 91),Z1814,Z1814⟩,⟨Z2772,(R Z6494 u28 28),Z2772,Z2772⟩,⟨Z3741,Z7580,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4154 u84 84) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1064 93),(R Z5176 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2115 121),Z5704,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z6841 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R Z5284 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2347 u125 125),(R (R Z5802 u107 107) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3412,Z7048,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4950 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1614,(R Z5401 u90 90),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z6126,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3577,(R Z7400 u80 80),Z3577,Z3577⟩⟩,⟨⟨(R Z783 u12 12),(R Z5072 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 Z1847 116),(R (R Z5598 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2851,Z6642,Z2851,Z2851⟩,⟨Z3792,(R Z7692 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4248,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1107,(R (R Z5202 u90 90) u114 114),Z1107,Z1107⟩,⟨Z2180,(R (R Z5725 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6884,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4554 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R (R (R Z5316 u38 38) u90 90) u91 91) u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2402,Z5833,Z2402,Z2402⟩,⟨Z3451,Z7088,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z644 93),(R Z4985 u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1668 1),(R (R Z5448 u91 91) u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2642 116),(R Z6318 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3635,(R Z7463 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z866,(R (R (R Z5093 u84 84) u91 91) u107 107),Z866,Z866⟩,⟨(R Z1919 u102 102),Z5628,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2914 120),Z6737,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3858,Z7777,Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,Z7802,(R u1 Z6 1)⟩,⟨Z881,(R (R Z5098 u84 84) u91 91),Z881,Z881⟩,⟨Z1977,(R Z5639 u114 114),Z1977,Z1977⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6749 u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z194,(R (R (R Z4271 u38 38) u90 90) u102 102),Z194,Z194⟩,⟨Z1114,(R (R (R Z5211 u38 38) u91 91) u102 102),Z1114,Z1114⟩,⟨(R Z2188 u108 108),(R (R Z5731 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3231,Z6889,Z3231,Z3231⟩⟩,⟨⟨(R Z386 u80 80),(R Z4594 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1362 u28 28),(R (R Z5325 u90 90) u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2413,(R Z5841 u114 114),Z2413,Z2413⟩,⟨Z3458,Z7100,Z3458,Z3458⟩⟩,⟨⟨Z657,(R Z4996 u114 114),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5455 u38 38) u91 91) u102 102) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),Z6358,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3645,(R Z7491 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z935,Z935⟩,⟨(R u71 Z2018 71),Z5664,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2953 121),(R Z6786 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R (R Z4335 u91 91) u107 107),Z287,Z287⟩,⟨(R u7 Z1143 7),Z5251,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2256 44),(R Z5754 u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3323,Z6925,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z431 65),(R Z4688 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5362 u90 90),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2451,Z5962,Z2451,Z2451⟩,⟨Z3515,Z7208,Z3515,Z3515⟩⟩,⟨⟨(R Z702 u80 80),(R Z5025 u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1762 u114 114),(R (R (R Z5475 u91 91) u107 107) u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2743,Z6418,Z2743,Z2743⟩,⟨Z3708,Z7532,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5159 u84 84) u107 107) u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u120 Z2075 120),Z5683,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4469 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R Z5271 u114 114),Z1182,Z1182⟩,⟨Z2325,Z5782,Z2325,Z2325⟩,⟨Z3373,(R Z6982 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z512,Z4933,Z512,Z512⟩,⟨(R Z1577 u29 29),(R (R Z5382 u90 90) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6054,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3548,(R Z7300 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5058 u84 84) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1819,(R Z5499 u91 91),Z1819,Z1819⟩,⟨(R u126 Z2807 126),(R Z6538 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3762,(R Z7591 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4165 u84 84) u114 114),Z88,Z88⟩,⟨Z1079,(R Z5188 u84 84),Z1079,Z1079⟩,⟨(R Z2131 u107 107),(R (R Z5712 u38 38) u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6851,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4526 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R Z5292 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2360 62),(R Z5812 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7061,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z4957 u91 91) u107 107),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨Z1633,(R Z5417 u90 90),Z1633,Z1633⟩,⟨(R Z2584 u52 52),(R Z6174 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3611,(R Z7408 u80 80),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5078 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 Z1856 116),(R (R Z5603 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2856 120),Z6715,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3808,(R Z7734 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,Z7816,(R u1 Z12 1)⟩,⟨Z887,(R (R Z5121 u84 84) u114 114),Z887,Z887⟩,⟨(R u7 Z1987 7),Z5648,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,(R Z5215 u91 91),Z1123,Z1123⟩,⟨(R u44 Z2198 44),(R (R Z5736 u38 38) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3254,Z6893,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z396 1),(R Z4614 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1366 u28 28),(R Z5344 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2426,Z5846,Z2426,Z2426⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z5004 u38 38) u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),(R (R (R Z5459 u38 38) u91 91) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z6370,Z2656,Z2656⟩,⟨Z3661,Z7498,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4051 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z956,(R (R (R Z5143 u38 38) u84 84) u102 102),Z956,Z956⟩,⟨(R u71 Z2023 71),Z5670,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6794,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4343 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1149 7),Z5256,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2295,(R Z5760 u107 107),Z2295,Z2295⟩,⟨Z3327,(R Z6933 u80 80),Z3327,Z3327⟩⟩,⟨⟨Z459,(R (R (R Z4910 u38 38) u84 84) u102 102),Z459,Z459⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R (R Z5366 u38 38) u90 90) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2458,Z5978,Z2458,Z2458⟩,⟨Z3522,Z7219,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),Z5034,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1766,(R (R Z5480 u91 91) u107 107),Z1766,Z1766⟩,⟨Z2758,Z6431,Z2758,Z2758⟩,⟨Z3727,Z7543,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4131 u84 84) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u29 29),(R Z5165 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2086 57),Z5691,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z6822,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4483,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1194,Z5276,Z1194,Z1194⟩,⟨Z2334,(R Z5789 u107 107),Z2334,Z2334⟩,⟨Z3380,(R Z6996 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z519,(R (R (R Z4941 u38 38) u90 90) u102 102),Z519,Z519⟩,⟨(R u93 Z1583 93),(R (R Z5389 u90 90) u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u57 Z2515 57),Z6078,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,Z7309,Z3566,Z3566⟩⟩,⟨⟨Z761,(R Z5063 u84 84),Z761,Z761⟩,⟨Z1825,(R Z5508 u91 91),Z1825,Z1825⟩,⟨Z2838,(R Z6558 u28 28),Z2838,Z2838⟩,⟨Z3778,Z7600,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4176 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5195 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u44 Z2149 44),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u62 Z3182 62),Z6862,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4535 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5299 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2380 126),Z5818,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R (R Z7072 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R Z625 u29 29),(R Z4961 u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5436 u91 91),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2626,Z6206,Z2626,Z2626⟩,⟨Z3616,(R Z7418 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),(R Z5611 u114 114),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2866,Z6720,Z2866,Z2866⟩,⟨Z3824,(R Z7745 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,Z7847,(R u1 Z16 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5127 u38 38) u84 84) u102 102),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u7 Z1995 7),(R (R Z5655 u38 38) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2944 57),(R Z6764 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,(R Z5221 u91 91),Z1127,Z1127⟩,⟨(R u44 Z2243 44),(R (R (R Z5741 u38 38) u102 102) u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6898,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1476 93),(R (R (R Z5352 u38 38) u90 90) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2431,(R Z5855 u114 114),Z2431,Z2431⟩,⟨Z3498,Z7166,Z3498,Z3498⟩⟩,⟨⟨Z685,(R (R Z5008 u38 38) u102 102),Z685,Z685⟩,⟨Z1712,(R (R Z5464 u91 91) u107 107),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6378,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3670,Z7515,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4079 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5148 u84 84) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5674 u107 107) u114 114),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6799,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4427 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5261 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2313,Z5766,Z2313,Z2313⟩,⟨Z3341,(R Z6940 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4915 u84 84) u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R (R (R Z5371 u38 38) u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2467 44),Z6002,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3528,(R Z7252 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z5043 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5486 u91 91),Z1790,Z1790⟩,⟨(R Z2769 u125 125),(R Z6454 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3737,Z7558,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4144 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1054 93),(R Z5171 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2097 57),(R Z5697 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),Z6834,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4494,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R Z5280 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2344 u125 125),(R (R Z5796 u107 107) u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3386,Z7022,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4946 u90 90) u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1595 93),(R Z5395 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2544 121),(R Z6110 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7364,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R Z5068 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u44 Z1833 44),(R Z5592 u114 114),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2848 u56 56),Z6610,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3786,Z7624,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4211 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5199 u90 90) u107 107),Z1103,Z1103⟩,⟨Z2167,(R (R (R Z5721 u38 38) u102 102) u107 107),Z2167,Z2167⟩,⟨(R u126 Z3204 126),Z6868,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4547 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1296,Z5306,Z1296,Z1296⟩,⟨(R u126 Z2393 126),(R Z5824 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7082,Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R Z4980 u38 38) u102 102),Z632,Z632⟩,⟨Z1659,(R (R Z5445 u91 91) u107 107),Z1659,Z1659⟩,⟨(R Z2637 u52 52),(R Z6294 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3620,(R Z7456 u80 80),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5090 u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z5621 u107 107),Z1897,Z1897⟩,⟨(R u120 Z2908 120),(R Z6733 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3835,(R Z7760 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R (R Z5132 u84 84) u114 114),Z922,Z922⟩,⟨(R u71 Z2010 71),(R (R Z5659 u38 38) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2948 57),Z6772,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4324 u91 91),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2248 44),(R (R Z5746 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3318,Z6919,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),Z4654,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1485 93),(R Z5356 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2443,Z5864,Z2443,Z2443⟩,⟨Z3506,Z7202,Z3506,Z3506⟩⟩,⟨⟨Z696,Z5019,Z696,Z696⟩,⟨Z1740,(R Z5471 u91 91),Z1740,Z1740⟩,⟨Z2719,Z6398,Z2719,Z2719⟩,⟨Z3692,(R Z7524 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨(R u120 Z2062 120),(R Z5679 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6806,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4443,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R (R Z5266 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2320,(R Z5774 u114 114),Z2320,Z2320⟩,⟨Z3355,(R Z6961 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z481 76),(R Z4920 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1560,(R (R Z5376 u90 90) u114 114),Z1560,Z1560⟩,⟨(R (R Z2501 u108 108) u128 128),Z6030,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3534,(R Z7293 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),Z5052,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),(R (R Z5494 u91 91) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2777 62),Z6502,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3754,Z7581,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1067 93),(R (R Z5178 u84 84) u114 114),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2117 121),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),Z5285,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2348,(R (R Z5803 u107 107) u114 114),Z2348,Z2348⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4951 u90 90),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5403 u90 90) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u114 114),(R Z6130 u28 28),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3579,(R (R Z7401 u28 28) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z811,(R (R (R Z5073 u84 84) u90 90) u91 91),Z811,Z811⟩,⟨Z1848,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1848,Z1848⟩,⟨(R u120 Z2852 120),Z6654,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3801,(R Z7696 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4255 u90 90) u91 91),Z164,Z164⟩,⟨Z1108,(R Z5206 u90 90),Z1108,Z1108⟩,⟨(R Z2183 u108 108),(R (R (R Z5726 u38 38) u102 102) u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),Z6885,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4555 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5317 u90 90) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2404,Z5834,Z2404,Z2404⟩,⟨Z3452,Z7090,Z3452,Z3452⟩⟩,⟨⟨Z647,Z4989,Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z5449 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),(R Z6330 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3637,(R Z7465 u80 80),Z3637,Z3637⟩⟩,⟨⟨Z873,(R (R Z5094 u84 84) u91 91),Z873,Z873⟩,⟨(R Z1920 u102 102),(R Z5632 u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6740,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,⟨Z3859,Z7788,Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35718 ok35718)
